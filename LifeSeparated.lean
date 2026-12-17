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
# Simultaneous extinction in separated squares

Each five by five square can be extended in its own two-cell margin to die in
five ticks. A five-tick causal cone has diameter ten in each coordinate, so at
separation nineteen it can meet at most one of the enlarged squares.
-/

public section

open Mathoverflow132687

namespace FC3LifeBox

private theorem cone_bounds {p q : Cell} {t : ℕ} (hq : q ∈ FC3Life.cone {p} t) :
    p.1 - t ≤ q.1 ∧ q.1 ≤ p.1 + t ∧ p.2 - t ≤ q.2 ∧ q.2 ≤ p.2 + t := by
  induction t generalizing q with
  | zero =>
    have : q = p := Finset.mem_singleton.mp hq
    simp [this]
  | succ t ih =>
    unfold FC3Life.cone at hq
    rw [Function.iterate_succ_apply', FC3Life.grow] at hq
    rcases Finset.mem_union.mp hq with h | h
    · have := ih h
      omega
    · obtain ⟨r, hr, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp h
      have hb : ∀ d ∈ offsets, -1 ≤ d.1 ∧ d.1 ≤ 1 ∧ -1 ≤ d.2 ∧ d.2 ≤ 1 := by decide
      specialize hb d hd
      specialize ih hr
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega

/-- If a subconfiguration dies while the larger one is alive at `p`, the cone of
`p` contains an additional initial live cell. -/
private theorem extra_cell {S U : Finset Cell} {t : ℕ} {p : Cell} (h : S ⊆ U)
    (hd : step^[t] (boardOf S) = boardOf ∅) (hp : step^[t] (boardOf U) p = true) :
    ∃ q ∈ U, q ∉ S ∧ p.1 - t ≤ q.1 ∧ q.1 ≤ p.1 + t ∧ p.2 - t ≤ q.2 ∧ q.2 ≤ p.2 + t := by
  by_contra hn
  have he : ∀ q ∈ FC3Life.cone {p} t, boardOf U q = boardOf S q := by
    intro q hq
    have e : q ∈ U ↔ q ∈ S := by
      refine ⟨fun hU => ?_, fun hS => h hS⟩
      by_contra hS
      exact hn ⟨q, hU, hS, cone_bounds hq⟩
    simp [boardOf, e]
  rw [FC3Life.local_iterate he p (Finset.mem_singleton_self _), hd] at hp
  simp [boardOf] at hp

/-- All live cells lie in the designated squares. Other prescribed dead cells can
lie anywhere outside the two-cell margins. There is no bound on the number of squares. -/
theorem no_superstable_separated (V W L : Finset Cell)
    (live : ∀ p ∈ L, ∃ v ∈ V, p ∈ (box 5 5).image (· + v))
    (free : ∀ v ∈ V, ∀ p ∈ W, p ∈ (box 9 9).image (· + (v - (2,2))) →
      p ∈ (box 5 5).image (· + v))
    (sep : ∀ v ∈ V, ∀ w ∈ V, v ≠ w → 19 ≤ |v.1 - w.1| ∨ 19 ≤ |v.2 - w.2|) :
    ¬ IsSuperstable W L := by
  intro hs
  choose S bound fill dies using fun v : Cell =>
    extinction_box55 v ((box 5 5).image (· + v) ∩ L) Finset.inter_subset_left
  let U := V.biUnion S
  have hm : Matches W L (boardOf U) := by
    rw [FC3Life.finite_match]
    ext p
    rw [Finset.mem_inter]
    constructor
    · rintro ⟨hp, hU⟩
      obtain ⟨v, hv, hq⟩ := Finset.mem_biUnion.mp hU
      have h := Finset.mem_inter.mpr ⟨free v hv p hp (bound v hq), hq⟩
      rw [fill v] at h
      exact (Finset.mem_inter.mp h).2
    · intro hp
      obtain ⟨v, hv, hq⟩ := live p hp
      have h := Finset.mem_inter.mpr ⟨hq, hp⟩
      rw [← fill v] at h
      exact ⟨hs.2.1 hp, Finset.mem_biUnion.mpr ⟨v, hv, (Finset.mem_inter.mp h).2⟩⟩
  obtain ⟨p, hp⟩ := FC3Life.always_something hs hm 5
  obtain ⟨q, hU, -, hq⟩ := extra_cell (Finset.empty_subset U) (iterate_empty 5) hp
  obtain ⟨v, hv, hqv⟩ := Finset.mem_biUnion.mp hU
  have hsub : S v ⊆ U := fun _ h => Finset.mem_biUnion.mpr ⟨v, hv, h⟩
  have hd : step^[5] (boardOf (S v)) = boardOf ∅ := by rw [iterate_boardOf, dies v]
  obtain ⟨r, hU', hrv, hr⟩ := extra_cell hsub hd hp
  obtain ⟨w, hw, hrw⟩ := Finset.mem_biUnion.mp hU'
  have far := sep v hv w hw (fun e => hrv (e.symm ▸ hrw))
  have h₁ := (mem_margin 5 5 v q).mp (bound v hqv)
  have h₂ := (mem_margin 5 5 w r).mp (bound w hrw)
  unfold inside at h₁ h₂
  clear * - h₁ h₂ hq hr far
  simp only [le_abs] at far
  omega

end FC3LifeBox
