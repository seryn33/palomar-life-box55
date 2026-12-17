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

public import Life_reduction

/-!
# Propagation on the full lattice

At most one new column and one new row on each side can be occupied in a single tick.
This bounds the region to check when proving extinction of a finite initial board.
-/

public section

open Mathoverflow132687

namespace FC3LifeBox

/-- A live cell has a live predecessor at Chebyshev distance at most one. -/
theorem neighbour {b : Board} {p : Cell} (hp : step b p = true) :
    ∃ q : Cell, b q = true ∧ p.1 - 1 ≤ q.1 ∧ q.1 ≤ p.1 + 1 ∧
      p.2 - 1 ≤ q.2 ∧ q.2 ≤ p.2 + 1 := by
  have hc := FC3Life.cause hp
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 3) hc)
  obtain ⟨hd, hq⟩ := Finset.mem_filter.mp hd
  have hbox : ∀ d ∈ FC3Life.box, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by
    decide
  specialize hbox d hd
  refine ⟨p - d, hq, ?_⟩
  simp only [Prod.fst_sub, Prod.snd_sub]
  omega

/-- A board initially confined to the rectangle with a two-cell margin remains
inside the same rectangle with a margin of `2 + t` after `t` ticks. -/
theorem spread {b : Board} {v : Cell} {n m : ℕ}
    (h : ∀ p : Cell, b p = true → v.1 - 2 ≤ p.1 ∧ p.1 < v.1 + (n : ℤ) + 2 ∧
      v.2 - 2 ≤ p.2 ∧ p.2 < v.2 + (m : ℤ) + 2)
    (t : ℕ) (p : Cell) (hp : step^[t] b p = true) :
    v.1 - 2 - (t : ℤ) ≤ p.1 ∧ p.1 < v.1 + (n : ℤ) + 2 + t ∧
    v.2 - 2 - (t : ℤ) ≤ p.2 ∧ p.2 < v.2 + (m : ℤ) + 2 + t := by
  induction t generalizing p with
  | zero => simpa using h p hp
  | succ t ih =>
    rw [Function.iterate_succ_apply'] at hp
    obtain ⟨q, hq, hd⟩ := neighbour hp
    specialize ih q hq
    omega

end FC3LifeBox
