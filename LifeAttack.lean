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

public import LifeBox

/-!
# Finite witnesses that never return

An extinguishing extension could still reproduce the pattern a few times.
Starting at its last occurrence gives a finite counterexample to return at
*every* positive time. This also gives an explicit bound on the new support.
-/

public section

open Mathoverflow132687

namespace FC3LifeBox

theorem last_occurrence {W L S : Finset Cell} {t : ℕ} (hne : L.Nonempty)
    (hm : W ∩ S = L) (hd : finiteStep^[t] S = ∅) :
    ∃ k < t, W ∩ finiteStep^[k] S = L ∧ finiteStep^[t] (finiteStep^[k] S) = ∅ ∧
      ∀ u : ℕ, 0 < u → W ∩ finiteStep^[u] (finiteStep^[k] S) ≠ L := by
  have empty (u : ℕ) (hu : t ≤ u) : finiteStep^[u] S = ∅ := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [add_comm, Function.iterate_add_apply, hd]
    exact Function.IsFixedPt.iterate (show finiteStep ∅ = ∅ by rfl) r
  have bound (u : ℕ) (hu : W ∩ finiteStep^[u] S = L) : u < t := by
    by_contra! h
    rw [empty u h, Finset.inter_empty] at hu
    exact hne.ne_empty hu.symm
  let times := (Finset.range t).filter fun u => W ∩ finiteStep^[u] S = L
  have h0 : times.Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound 0 hm), hm⟩⟩
  let k := times.max' h0
  have hk : W ∩ finiteStep^[k] S = L := (Finset.mem_filter.mp (times.max'_mem h0)).2
  refine ⟨k, bound k hk, hk, ?_, ?_⟩
  · rw [← Function.iterate_add_apply, empty _ (by omega)]
  · intro u hu hr
    rw [← Function.iterate_add_apply] at hr
    have mem : u + k ∈ times :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (bound _ hr), hr⟩
    have : u + k ≤ k := times.le_max' _ mem
    omega

/-- A nonempty prescription on any subwindow has a finite extension that never
returns and dies within five ticks. Its support is within six cells of the box. -/
theorem finite_attack_box55 (v : Cell) (W L : Finset Cell)
    (hW : W ⊆ (box 5 5).image (· + v)) (hL : L ⊆ W) (hne : L.Nonempty) :
    ∃ S : Finset Cell, S ⊆ (box 17 17).image (· + (v - (6,6))) ∧
      W ∩ S = L ∧ finiteStep^[5] S = ∅ ∧
      ∀ u : ℕ, 0 < u → W ∩ finiteStep^[u] S ≠ L := by
  obtain ⟨S, hS, hB, hd⟩ := extinction_box55 v L (hL.trans hW)
  have hm : W ∩ S = L := by
    calc
      W ∩ S = W ∩ ((box 5 5).image (· + v) ∩ S) := by
        rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hW]
      _ = L := by rw [hB, Finset.inter_eq_right.mpr hL]
  obtain ⟨k, hk, last⟩ := last_occurrence hne hm hd
  refine ⟨finiteStep^[k] S, ?_, last⟩
  intro p hp
  have bound (q : Cell) (hq : boardOf S q = true) : inside 5 5 v q :=
    (mem_margin 5 5 v q).mp (hS (of_decide_eq_true hq))
  have alive : step^[k] (boardOf S) p = true := by simp [iterate_boardOf, boardOf, hp]
  have sp := spread (v := v) (n := 5) (m := 5) bound k p alive
  apply Finset.mem_image.mpr
  refine ⟨p - (v - (6,6)), ?_, sub_add_cancel _ _⟩
  simp only [box, Finset.mem_product, Finset.mem_Icc, Prod.fst_sub, Prod.snd_sub]
  omega

end FC3LifeBox
