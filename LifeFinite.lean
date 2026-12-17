/-
Copyright 2026 The Formal Conjectures Authors.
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

public import LifeDefs

/-!
The finite evolution agrees with the full lattice. Proofs from
FormalConjectures/Mathoverflow/132687.lean at e7cc25ef7907e85531f9d50f775cf9f341359c46.
The repository-specific classification attributes are omitted.
-/

public section

namespace Mathoverflow132687

/-- The finite calculation gives the same board at every lattice point. -/
theorem step_boardOf (s : Finset Cell) : step (boardOf s) = boardOf (finiteStep s) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  change step (boardOf s) p = true ↔ decide (p ∈ finiteStep s) = true
  rw [decide_eq_true_eq, finiteStep, Finset.mem_filter]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  have hn := of_decide_eq_true h
  change (offsets.filter fun d ↦ boardOf s (p - d)).card = 3 ∨
    (offsets.filter fun d ↦ boardOf s (p - d)).card = 2 ∧ _ at hn
  have hpos : 0 < (offsets.filter fun d ↦ boardOf s (p - d)).card := by omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp hpos
  obtain ⟨hd, hs⟩ := Finset.mem_filter.mp hd
  exact Finset.mem_biUnion.mpr ⟨p - d, of_decide_eq_true hs,
    Finset.mem_image.mpr ⟨d, hd, sub_add_cancel p d⟩⟩

/-- Finite evaluation remains exact at every generation. -/
theorem iterate_boardOf (t : ℕ) (s : Finset Cell) :
    step^[t] (boardOf s) = boardOf (finiteStep^[t] s) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, step_boardOf]

/-- The all-dead board is fixed. -/
theorem step_empty : step (boardOf ∅) = boardOf ∅ := by
  rw [step_boardOf]
  rfl

/-- The all-dead board stays empty for every number of generations. -/
theorem iterate_empty (t : ℕ) : step^[t] (boardOf ∅) = boardOf ∅ :=
  Function.IsFixedPt.iterate step_empty t

end Mathoverflow132687
