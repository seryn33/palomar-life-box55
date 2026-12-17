/-
Copyright 2026 Samuel De Queiroz (Prompt ID)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

/-!
# Bit-parallel certificate checker

This computation only needs Lean's initial library. The specifications and
correctness proofs live in LifeCircuit, LifeColumns, LifePacked, LifePanel and
LifeKey. The kernel can replay all the closed calculations without Mathlib.
-/

@[expose] public section

namespace FC3LifeBox

/-- B3/S23 applied independently at every bit, with no bound on the number of bits.
The neighbour count is the low bit plus twice the sum of four carries. It belongs to
{2, 3} exactly when one carry is set. The low bit then distinguishes birth from survival. -/
def gate (a b c d e f g h i : Nat) : Nat :=
  let ab := a ^^^ b
  let left := ab ^^^ c
  let c₁ := (a &&& b) ||| (ab &&& c)
  let gh := g ^^^ h
  let right := gh ^^^ i
  let c₂ := (g &&& h) ||| (gh &&& i)
  let mid := d ^^^ f
  let c₃ := d &&& f
  let lr := left ^^^ right
  let low := lr ^^^ mid
  let c₄ := (left &&& right) ||| (lr &&& mid)
  let odd := (c₁ ^^^ c₂) ^^^ (c₃ ^^^ c₄)
  let pair := (c₁ &&& c₂) ||| (c₃ &&& c₄)
  let candidate := odd &&& (low ||| e)
  candidate ^^^ (candidate &&& pair)

/-- The low `w` bits, constructed with one shift even for multi-million-bit widths. -/
def mask (w : Nat) : Nat := (1 <<< w) - 1

/-- In a variable column, start with a run of zeros followed by a run of ones,
then double the word at every higher level. -/
def lowColumn : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, i =>
    if i = k then mask (2 ^ k) <<< (2 ^ k)
    else
      let x := lowColumn k i
      x ||| (x <<< (2 ^ k))

/-- Column `i` of batch `b` with `2 ^ k` rows. -/
def column (k b i : Nat) : Nat :=
  if i < k then lowColumn k i
  else if b.testBit (i - k) then mask (2 ^ k) else 0

/-- Concatenate `n` words, cutting off any excess high bits of each word. -/
def pack (w : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => (f 0 &&& mask w) ||| (pack w n (fun i => f (i+1)) <<< w)

/-- Leave room at the low end for travelling `s` words to the left. -/
def pad (s w n : Nat) (f : Nat → Nat) := pack w n f <<< (s*w)

/-- Pack `n × m` words, leaving a margin of `s` positions on each side. Zero words at
the high end are implicit. -/
def grid (s w n m : Nat) (f : Nat → Nat → Nat) :=
  pad s ((m+2*s)*w) n (fun x => pad s w m (f x))

def readBit (w d j p x y : Nat) := p.testBit (x*d+(y*w+j))

def pulse (w d p : Nat) : Nat :=
  gate p (p >>> w) (p >>> (2*w))
    (p >>> d) (p >>> (d+w)) (p >>> (d+2*w))
    (p >>> (2*d)) (p >>> (2*d+w)) (p >>> (2*d+2*w))

def simulate (w d p : Nat) : Nat → Nat
  | 0 => p
  | t+1 => pulse w d (simulate w d p t)

abbrev Halo := List (List Nat)

/-- Words at time zero. Only the margin depends on the certificate. -/
def fill (n m k b : Nat) (pos : Nat → Nat → Nat) (halo : Halo) (x y : Nat) : Nat :=
  if 2 ≤ x ∧ x < n+2 ∧ 2 ≤ y ∧ y < m+2 then
    column k b (pos (x-2) (y-2))
  else
    ((halo[x]?).getD [])[y]?.getD 0

def check (n m t k b : Nat) (pos : Nat → Nat → Nat) (halo : Halo) : Bool :=
  let w := 2 ^ k
  let d := (m+4+2*(2*t))*w
  simulate w d (grid (2*t) w (n+4) (m+4) (fill n m k b pos halo)) t == 0

/-- At each site in lexicographic order, the bit position in a batch index.
Positions 17 to 24 carry the eight bits of the orbit key. -/
def order55 : Array Nat :=
  #[0,17,1,18,2, 19,3,4,5,20, 6,7,8,9,10, 21,11,12,13,22, 14,23,15,24,16]

def pos55 (x y : Nat) : Nat := order55[x*5+y]?.getD 0

/-- The least keys in their orbits. LifeOrbits verifies coverage. -/
def reps55 : List Nat :=
  [0, 1, 3, 5, 6, 7, 12, 13, 15, 18, 19, 23, 24, 25, 26, 27, 28, 29, 30, 31, 49, 51,
   53, 54, 55, 60, 61, 63, 77, 78, 79, 90, 91, 95, 102, 103, 109, 111, 123, 125, 126,
   127, 255]

/-- For a closed batch the only information supplied by search is the halo. -/
def Certified (n m t k b : Nat) (pos : Nat → Nat → Nat) : Prop :=
  ∃ halo : Halo, check n m t k b pos halo = true

end FC3LifeBox
