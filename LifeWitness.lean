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

/-- A correction usually has only a few set bits. Share their powers of two
across cells and fall back to a single literal for denser words. -/
private meta def correction (w : Nat) : Expr :=
  let rec sparse (v : Nat) : Nat → Option Expr
    | 0 => none
    | k+1 => do
      let z := v &&& (v-1)
      let bit := mkApp2 (mkConst ``Nat.shiftLeft) (mkRawNatLit 1) (mkRawNatLit (v-z).log2)
      if z == 0 then return bit
      return mkApp2 (mkConst ``Nat.lor) bit (← sparse z k)
  if w == 0 then mkRawNatLit 0 else (sparse w 10).getD (mkRawNatLit w)

private meta def joinWords (bits : Nat) (lo hi : Expr) : Expr :=
  if hi == mkRawNatLit 0 then lo
  else mkApp2 (mkConst ``Nat.lor) lo
    (mkApp2 (mkConst ``Nat.shiftLeft) hi (mkRawNatLit bits))

/-- Search in pieces of at most 4,096 lanes to bound decimal conversion
and check resource limits. Assemble the shared codes before decoding. -/
private meta def witnesses (n m ticks base : Nat) (order : Array Nat) :
    Nat → Nat → CoreM (Array Expr × List (List Expr))
  | 0, b => do
    match Search.panel n m ticks base b order with
    | .error msg => throwError msg
    | .ok (cols, extra) =>
      Core.checkSystem "LifeSearch"
      return (cols.map mkRawNatLit, extra.map (·.map correction))
  | d+1, b => do
    let (a, lo) ← witnesses n m ticks base order d (2*b)
    let (c, hi) ← witnesses n m ticks base order d (2*b+1)
    let join := joinWords (1 <<< (base+d))
    return (Array.zipWith join a c, List.zipWith (List.zipWith join) lo hi)

elab "halo% " n:num m:num t:num k:num b:num : term => do
  let rows := n.getNat
  let cols := m.getNat
  let order := if rows == 5 then order55 else (Array.range (rows*cols))
  let base := min 12 k.getNat
  let (codes, extra) ← witnesses rows cols t.getNat base order (k.getNat - base) b.getNat
  let nat := mkConst ``Nat
  let lines ← extra.zipIdx.mapM fun (row,x) => do
    let values := row.zipIdx.map fun (v,y) =>
      if 1 ≤ x ∧ x < rows+3 ∧ 1 ≤ y ∧ y < cols+3 ∧
          (x = 1 ∨ y = 1 ∨ x = rows+2 ∨ y = cols+2) then
        let bits := Search.decode (mkApp2 (mkConst ``Nat.xor)) (mkApp2 (mkConst ``Nat.land))
          (fun i => codes[i]!) (11*(x+1)+y+1)
        if v == mkRawNatLit 0 then bits else mkApp2 (mkConst ``Nat.lor) bits v
      else v
    Meta.mkListLit nat values
  Meta.mkListLit (mkApp (mkConst ``List [.zero]) nat) lines

/-- Emit one kernel-checked theorem per panel, then join the proofs pairwise. -/
private meta def panelProof (id : Ident) (n m t k : NumLit) (pos : Term) :
    Nat → Nat → MacroM (Array (TSyntax `command) × Term)
  | 0, q => do
    let j := Syntax.mkNumLit (toString q)
    let name := mkIdent (id.getId.appendAfter s!"_panel{q}")
    let cmd ← `(command| private theorem $name : Checked $n $m $t $k $j $pos :=
      Checked.leaf ⟨halo% $n $m $t $k $j, by decide +kernel⟩)
    return (#[cmd], ← `($name))
  | d+1, q => do
    let (lo, h₁) ← panelProof id n m t k pos d (2*q)
    let (hi, h₂) ← panelProof id n m t k pos d (2*q+1)
    let j := Syntax.mkNumLit (toString q)
    return (lo ++ hi, ← `(Checked.join (b := $j) $h₁ $h₂))

macro "certify " id:ident n:num m:num t:num k:num b:num " using " bits:num pos:term : command => do
  let (cmds, proof) ← panelProof id n m t bits pos (k.getNat - bits.getNat) b.getNat
  let cmd ← `(command| public theorem $id : Checked $n $m $t $k $b $pos := $proof)
  return ⟨mkNullNode ((cmds.push cmd).map TSyntax.raw)⟩

end FC3LifeBox
