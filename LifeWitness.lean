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

public meta import Lean
public meta import LifeSearch
public meta import LifeCalc

/-!
# Syntax for deterministic halo witnesses

The term elaborates to an ordinary list of lists of natural numbers.
The generator is never invoked by the kernel or needed to replay the proof.
-/

namespace FC3LifeBox

open Lean

/-- The kernel reduces the shifts and ORs that assemble each witness from
small natural literals. Splitting at 4096 bits also keeps decimal conversion
in the proof exporter and the independent checkers inexpensive. -/
private meta def joinWords (bits : Nat) (lo hi : Expr) : Expr :=
  if hi == mkRawNatLit 0 then lo
  else mkApp2 (mkConst ``Nat.lor) lo
    (mkApp2 (mkConst ``Nat.shiftLeft) hi (mkRawNatLit bits))

/-- The two halves of block `b` are blocks `2*b` and `2*b+1` at half width.
Check for cancellation and resource limits between calls to the search oracle. -/
private meta def witnesses (n m ticks base : Nat) (order : Array Nat) :
    Nat → Nat → CoreM (List (List Expr))
  | 0, b => do
    match Search.panel n m ticks base b order with
    | .error msg => throwError msg
    | .ok h =>
      Core.checkSystem "LifeSearch"
      return h.map (·.map mkRawNatLit)
  | d+1, b => do
    let lo ← witnesses n m ticks base order d (2*b)
    let hi ← witnesses n m ticks base order d (2*b+1)
    return List.zipWith (List.zipWith (joinWords (1 <<< (base+d)))) lo hi

elab "halo% " n:num m:num t:num k:num b:num : term => do
  let rows := n.getNat
  let cols := m.getNat
  let order := if rows == 5 then order55 else (Array.range (rows*cols))
  let base := min 12 k.getNat
  let h ← witnesses rows cols t.getNat base order (k.getNat - base) b.getNat
  let nat := mkConst ``Nat
  let lines ← h.mapM fun row => Meta.mkListLit nat row
  Meta.mkListLit (mkApp (mkConst ``List [.zero]) nat) lines

end FC3LifeBox
