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

public import LifePanel

/-!
# Symmetries of a five by five square

The two generators act on the whole board, so the five updates and the support
bound transport along with the prescribed cells.
-/

@[expose] public section

open Mathoverflow132687

namespace FC3LifeBox

/-- Every translate of the filling has a short-lived extension in the enlarged box. -/
def Goal55 (f : ℕ → ℕ → Bool) : Prop :=
  ∀ v : Cell, ∃ c : Board,
    (∀ x y : ℕ, x < 5 → y < 5 → c (((x : ℤ), (y : ℤ)) + v) = f x y) ∧
    (∀ p : Cell, c p = true → inside 5 5 v p) ∧ step^[5] c = boardOf ∅

/-- Reflect either axis, then optionally exchange the coordinates. -/
def orient (s a b : Bool) (f : ℕ → ℕ → Bool) (x y : ℕ) : Bool :=
  let u := if a then 4 - x else x
  let w := if b then 4 - y else y
  if s then f w u else f u w

private theorem pull_extinct (T : Cell → Cell)
    (comm : ∀ c : Board, step (c ∘ T) = step c ∘ T)
    {c : Board} (hd : step^[5] c = boardOf ∅) : step^[5] (c ∘ T) = boardOf ∅ := by
  have h : Function.Semiconj (fun b => b ∘ T) step step := fun b => (comm b).symm
  have e : step^[5] c ∘ T = step^[5] (c ∘ T) := h.iterate_right 5 c
  rw [← e, hd]
  funext p
  simp [boardOf]

private theorem step_swap (c : Board) :
    step (c ∘ Prod.swap) = step c ∘ Prod.swap := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, Prod.swap_prod_mk, FC3Life.step_cell, FC3Life.read,
    FC3Life.mid, FC3Life.cell, FC3Life.weight]
  ac_rfl

private def mirror (v p : Cell) : Cell := (2 * v.1 + 4 - p.1, p.2)

private theorem step_mirror (v : Cell) (c : Board) :
    step (c ∘ mirror v) = step c ∘ mirror v := by
  funext ⟨x, y⟩
  simp only [Function.comp_apply, mirror, FC3Life.step_cell, FC3Life.read,
    FC3Life.mid, FC3Life.cell, FC3Life.weight,
    show 2 * v.1 + 4 - (x - 1) = 2 * v.1 + 4 - x + 1 by omega,
    show 2 * v.1 + 4 - (x + 1) = 2 * v.1 + 4 - x - 1 by omega]
  ac_rfl

private theorem Goal55.swap {f : ℕ → ℕ → Bool} (h : Goal55 (fun x y => f y x)) :
    Goal55 f := by
  intro v
  obtain ⟨c, hc, hs, hd⟩ := h v.swap
  refine ⟨c ∘ Prod.swap, fun x y hx hy => hc y x hy hx, ?_, pull_extinct _ step_swap hd⟩
  intro p hp
  have := hs p.swap hp
  simp only [inside, Prod.fst_swap, Prod.snd_swap] at *
  tauto

private theorem Goal55.flipX {f : ℕ → ℕ → Bool} (h : Goal55 (fun x y => f (4-x) y)) :
    Goal55 f := by
  intro v
  obtain ⟨c, hc, hs, hd⟩ := h v
  refine ⟨c ∘ mirror v, ?_, ?_, pull_extinct _ (step_mirror v) hd⟩
  · intro x y hx hy
    specialize hc (4-x) y (by omega) hy
    simp only [show 4 - (4 - x) = x by omega] at hc
    rw [Function.comp_apply, ← hc]
    congr 1
    apply Prod.ext <;> simp only [mirror, Prod.fst_add, Prod.snd_add]
    omega
  · intro p hp
    have := hs (mirror v p) hp
    simp only [inside, mirror] at *
    omega

private theorem Goal55.flipY {f : ℕ → ℕ → Bool} (h : Goal55 (fun x y => f x (4-y))) :
    Goal55 f :=
  Goal55.swap (Goal55.flipX (Goal55.swap h))

theorem Goal55.of_orient {f : ℕ → ℕ → Bool} (s a b : Bool)
    (h : Goal55 (orient s a b f)) : Goal55 f := by
  cases s <;> cases a <;> cases b
  · exact h
  · exact Goal55.flipY h
  · exact Goal55.flipX h
  · exact Goal55.flipX (Goal55.flipY h)
  · exact Goal55.swap h
  · exact Goal55.swap (Goal55.flipY h)
  · exact Goal55.swap (Goal55.flipX h)
  · exact Goal55.swap (Goal55.flipX (Goal55.flipY h))

end FC3LifeBox
