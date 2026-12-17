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

This module only supplies candidate numerals to the elaborator. Its code does not
occur in the proof. A failed search stops elaboration, and a bad candidate fails
the independent full-plane test in LifePanel.

Use two machine words for an 11 by 11 board. The algorithm rejects any trial
leaving the central nine by nine cells before the final tick. This restriction
only affects the search. It is absent from the certificate checker.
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

private def budget : Nat := 5000000

/-- After trying the empty exterior, sample the near ring at density one quarter.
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

/-- The entry at (x,y) of the supplied order is the index of the assignment bit
for this site. LifeCalc and the generator use the same order. -/
public def panel (n m ticks k b : Nat) (order : Array Nat) :
    Except String (List (List Nat)) := do
  let inner := rectangle n m 3
  let ring := rectangle (n+2) (m+2) 2 ^^^ inner
  let margin := rectangle (n+4) (m+4) 1 ^^^ inner
  let mut low := Array.emptyWithCapacity (1 <<< k)
  let mut high := Array.emptyWithCapacity (1 <<< k)
  for j in [0:1 <<< k] do
    let index := (b <<< k) + j
    let mut pat := 0
    for x in [:n] do
      for y in [:m] do
        if index.testBit order[x*m+y]! then
          pat := pat ||| (1 <<< (11*(x+3)+y+3))
    let some (a,c) :=
        if dies (lo pat) (hi pat) ticks then some (0,0)
        else find (lo pat) (hi pat) (lo ring) (hi ring) (lo margin) (hi margin) ticks 1234567 budget
      | throw s!"No halo at index {index} for {n} x {m}"
    low := low.push a
    high := high.push c
  return (List.range (n+4)).map fun x => (List.range (m+4)).map fun y =>
    let bit := 11*(x+1)+y+1
    if !margin.testBit bit then 0
    else word (if bit < 64 then low else high) (bit%64).toUInt64 0 (k-6)

end FC3LifeBox.Search
