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
# From a complete table to short-lived extensions and exclusion of superstability

A single full-box filling works for all windows in that box with the same live set.
The crucial dynamical fact is `FC3Life.always_something`. Even a return before extinction
would force further returns, since the universal return property applies afresh.
-/

public section

open Mathoverflow132687

namespace FC3LifeBox

theorem box_mono {n m n' m' : ℕ} (hn : n ≤ n') (hm : m ≤ m') (v : Cell) :
    (box n m).image (· + v) ⊆ (box n' m').image (· + v) := by
  apply Finset.image_mono
  intro p hp
  obtain ⟨x, y, hx, hy, rfl⟩ := mem_box.mp hp
  exact mem_box.mpr ⟨x, y, hx.trans_le hn, hy.trans_le hm, rfl⟩

theorem mem_margin (n m : ℕ) (v p : Cell) :
    p ∈ (box (n+4) (m+4)).image (· + (v - (2,2))) ↔ inside n m v p := by
  simp only [Finset.mem_image, box, Finset.mem_product, Finset.mem_Icc, inside]
  constructor
  · rintro ⟨q, h, rfl⟩
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
    omega
  · intro h
    refine ⟨p - (v - (2,2)), ?_, sub_add_cancel _ _⟩
    simp only [Prod.fst_sub, Prod.snd_sub]
    omega

/-- All the specified live cells are preserved at time zero. We even set the other
cells of the whole box to zero, regardless of which subwindow will be used. -/
theorem Covers.extinction {n m t : ℕ} (h : Covers n m t 0 (2 ^ (n*m)))
    (v : Cell) (L : Finset Cell) (hL : L ⊆ (box n m).image (· + v)) :
    ∃ S : Finset Cell, S ⊆ (box (n+4) (m+4)).image (· + (v - (2,2))) ∧
      (box n m).image (· + v) ∩ S = L ∧ finiteStep^[t] S = ∅ := by
  obtain ⟨a, ha, he⟩ := encode n m v L
  obtain ⟨c, hc, hs, hd⟩ := h a (Nat.zero_le a) (by rwa [Nat.zero_add]) v
  let B := (box (n+4) (m+4)).image (· + (v - (2,2)))
  let S := B.filter (fun p => c p)
  have hcS : c = boardOf S := by
    funext p
    have hm : c p = true → p ∈ B := fun hp => (mem_margin n m v p).mpr (hs p hp)
    apply Bool.eq_iff_iff.mpr
    simpa [boardOf, S] using hm
  refine ⟨S, Finset.filter_subset _ _, ?_, ?_⟩
  · ext p
    by_cases hp : p ∈ (box n m).image (· + v)
    · rw [Finset.mem_inter, and_iff_right hp]
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨x,y,hx,hy,rfl⟩ := mem_box.mp hq
      have e := (hc x y hx hy).trans (he x y hx hy)
      rw [hcS] at e
      simpa [boardOf] using (Bool.eq_iff_iff.mp e)
    · simp only [Finset.mem_inter, hp, mt (@hL p) hp, false_and]
  · rw [hcS, iterate_boardOf] at hd
    ext p
    simpa [boardOf] using (Bool.eq_iff_iff.mp (congrFun hd p))

theorem Covers.excludes {n m t : ℕ} (h : Covers n m t 0 (2 ^ (n*m)))
    (v : Cell) (W L : Finset Cell) (hW : W ⊆ (box n m).image (· + v)) :
    ¬ IsSuperstable W L := by
  intro hs
  obtain ⟨S, _, hS, hdead⟩ := h.extinction v L (hs.2.1.trans hW)
  have hm : Matches W L (boardOf S) := by
    rw [FC3Life.finite_match]
    calc
      W ∩ S = W ∩ ((box n m).image (· + v) ∩ S) := by
        rw [← Finset.inter_assoc, Finset.inter_eq_left.mpr hW]
      _ = L := by rw [hS, Finset.inter_eq_right.mpr hs.2.1]
  obtain ⟨p, hp⟩ := FC3Life.always_something hs hm t
  simp [iterate_boardOf, hdead, boardOf] at hp

end FC3LifeBox
