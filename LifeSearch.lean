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
# Deterministic search for exterior cells

This module supplies candidate margins to the elaborator. Its code does not
occur in the proof. A failed search stops elaboration, and a bad candidate fails
the independent full-plane test in LifePanel.

Use two machine words for an 11 by 11 board. The algorithm rejects any trial
leaving the central nine by nine cells before the final tick. The certificate
checker verifies this restriction independently on all lanes.
-/

namespace FC3LifeBox.Search

private def rectangle (n m s : Nat) : Nat := Id.run do
  let mut mask := 0
  for x in [s:s+n] do
    mask := mask ||| (((1 <<< m) - 1) <<< (11*x + s))
  return mask

private def valid := rectangle 9 9 1
private def lo (a : Nat) := a.toUInt64
private def hi (a : Nat) := (a >>> 64).toUInt64

@[inline] private def east (a b : UInt64) := (a >>> 1) ||| (b <<< 63)
@[inline] private def west (a b : UInt64) := (b <<< 1) ||| (a >>> 63)
@[inline] private def north (a b : UInt64) := (a >>> 11) ||| (b <<< 53)
@[inline] private def south (a b : UInt64) := (b <<< 11) ||| (a >>> 53)

/-- Split a horizontal triple into its low bit and its carry. -/
@[inline] private def carry (l m r : UInt64) : UInt64 :=
  (l &&& r) ||| ((l ^^^ r) &&& m)

/-- Add two whole rows and the central pair, excluding the centre itself. -/
@[inline] private def next (l m r u v p q : UInt64) : UInt64 :=
  let odd := u ^^^ v ^^^ l ^^^ r
  let a := carry u (l ^^^ r) v
  let b := l &&& r
  let hit := (p ^^^ q ^^^ a ^^^ b) &&& (odd ||| m)
  hit &&& ~~~((p &&& q) ||| (a &&& b))

private def dies (x y : UInt64) : Nat → Bool
  | 0 => x ||| y == 0
  | t+1 =>
    if (x &&& ~~~(lo valid)) ||| (y &&& ~~~(hi valid)) != 0 then false
    else
      let l := x <<< 1
      let r := east x y
      let L := west x y
      let R := y >>> 1
      let i := l ^^^ x ^^^ r
      let j := L ^^^ y ^^^ R
      let h := carry l x r
      let k := carry L y R
      dies (next l x r (i <<< 11) (north i j) (h <<< 11) (north h k))
        (next L y R (south i j) (j >>> 11) (south h k) (k >>> 11)) t

@[inline] private def random (a : UInt64) : UInt64 :=
  let b := a ^^^ (a <<< 13)
  let c := b ^^^ (b >>> 7)
  c ^^^ (c <<< 17)

/-- A common set of near-ring trials. A lane can record a successful trial
with just 14 bits, regardless of the perimeter of the box. -/
public def width : Nat := 14

/-- Two parities give density about 1/4. The elaborator uses the same formula
on bit columns, with ordinary Nat operations as the only proof data. -/
public def decode {α : Type} (xor both : α → α → α) (get : Nat → α) (site : Nat) : α :=
  let mix := fun i : Nat =>
    let s := random ((i.toUInt64 + 1) * 0x9E3779B97F4A7C15)
    xor (get (s.toNat % width))
      (xor (get ((s >>> 20).toNat % width)) (get ((s >>> 40).toNat % width)))
  both (mix (2*site)) (mix (2*site+1))

/-- Build the table only once. Mask each trial to the actual ring when reading it. -/
private def trials : Array (UInt64 × UInt64) := Id.run do
  let mut result := #[]
  for i in [:1 <<< width] do
    let mut p := 0
    for bit in [:121] do
      if decode Bool.xor Bool.and (i.testBit ·) bit then
        p := p ||| (1 <<< bit)
    result := result.push (lo p, hi p)
  return result

private def tryRing (a b left right : UInt64) (ticks : Nat) : Option Nat := Id.run do
  for i in [:trials.size] do
    -- An odd stride permutes the codes and samples high bits early.
    let id := (i * 10127) % trials.size
    let (u,v) := trials[id]!
    if dies (a ||| (u &&& left)) (b ||| (v &&& right)) ticks then
      return some id
  return none

private def budget : Nat := 5000000

/-- Fallback for fillings missed by the common trials.
Occasional two-cell samples extend the search for the harder cases. -/
private def find (a b left right outerL outerR : UInt64) (ticks : Nat)
    (seed : UInt64) : Nat → Option (UInt64 × UInt64)
  | 0 => none
  | i+1 =>
    let u := random seed
    let v := random u
    let w := random v
    let z := random w
    let far := i < budget - 2048 && (z &&& 7 == 0)
    let x := (if far then outerL else left) &&& u &&& v
    let y := (if far then outerR else right) &&& w &&& z
    if dies (a ||| x) (b ||| y) ticks then some (x, y)
    else find a b left right outerL outerR ticks z i

/-- Transpose the answers into one number per cell, combining equal-size chunks. -/
private def word (data : Array UInt64) (bit : UInt64) (start : Nat) : Nat → Nat
  | 0 => Id.run do
    let mut v : UInt64 := 0
    for j in [:64] do
      v := v ||| (((data[start+j]! >>> bit) &&& 1) <<< j.toUInt64)
    return v.toNat
  | k+1 => let len := 64 <<< k
           word data bit start k ||| (word data bit (start + len) k <<< len)

/-- Each column of the code holds one bit of the trial number for every lane.
If the common trials fail, use code zero (the empty ring) and record a sparse
correction for the lanes found by the general two-cell search. -/
public def panel (n m ticks k b : Nat) (order : Array Nat) :
    Except String (Array Nat × List (List Nat)) := do
  let inner := rectangle n m 3
  let ring := rectangle (n+2) (m+2) 2 ^^^ inner
  let margin := rectangle (n+4) (m+4) 1 ^^^ inner
  let mut codes := Array.emptyWithCapacity (1 <<< k)
  let mut extra := #[]
  for j in [0:1 <<< k] do
    let index := (b <<< k) + j
    let mut pat := 0
    for x in [:n] do
      for y in [:m] do
        if index.testBit order[x*m+y]! then
          pat := pat ||| (1 <<< (11*(x+3)+y+3))
    if let some id := tryRing (lo pat) (hi pat) (lo ring) (hi ring) ticks then
      codes := codes.push id.toUInt64
    else
      let some (a,c) := find (lo pat) (hi pat) (lo ring) (hi ring)
          (lo margin) (hi margin) ticks 1234567 budget
        | throw s!"No halo at index {index} for {n} x {m}"
      codes := codes.push 0
      extra := extra.push (j, a.toNat ||| (c.toNat <<< 64))
  let cols := (Array.range width).map fun i => word codes i.toUInt64 0 (k-6)
  let more := (List.range (n+4)).map fun x => (List.range (m+4)).map fun y =>
    let bit := 11*(x+1)+y+1
    extra.foldl (fun w e => if e.2.testBit bit then w ||| (1 <<< e.1) else w) (0 : Nat)
  return (cols, more)

end FC3LifeBox.Search
