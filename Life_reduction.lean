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

public import LifeFinite

/-!
# Local evolution and recurrence

Excerpts from the finite reduction for MathOverflow 132687. We use locality,
the three-column form of the Life rule and the consequences of repeated return.
-/

@[expose] public section

open Mathoverflow132687

namespace FC3Life

/-- All input cells read in one tick at a cell of the given set. -/
def grow (w : Finset Cell) : Finset Cell :=
  w ∪ w.biUnion (fun p ↦ offsets.image (p - ·))

/-- Initial cells that can affect the window within the first `n` ticks. -/
def cone (w : Finset Cell) (n : ℕ) : Finset Cell := grow^[n] w

theorem cone_mono (w : Finset Cell) : Monotone (cone w) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold cone
  rw [Function.iterate_succ_apply']
  exact Finset.subset_union_left

theorem local_step {b c : Board} {w : Finset Cell} (h : ∀ p ∈ grow w, b p = c p) :
    ∀ p ∈ w, step b p = step c p := by
  intro p hp
  have he : offsets.filter (fun d ↦ b (p - d)) = offsets.filter (fun d ↦ c (p - d)) := by
    refine Finset.filter_congr fun d hd ↦ ?_
    rw [h _ (Finset.mem_union.mpr (.inr (Finset.mem_biUnion.mpr
      ⟨p, hp, Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)))]
  unfold step
  rw [he, h p (Finset.mem_union.mpr (.inl hp))]

theorem local_iterate {b c : Board} {w : Finset Cell} {t : ℕ}
    (h : ∀ p ∈ cone w t, b p = c p) :
    ∀ p ∈ w, step^[t] b p = step^[t] c p := by
  induction t generalizing b c with
  | zero => exact h
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    apply ih
    apply local_step
    unfold cone at *
    rw [Function.iterate_succ_apply'] at h
    exact h

theorem finite_match (w l s : Finset Cell) :
    Matches w l (boardOf s) ↔ w ∩ s = l := by
  unfold Matches
  have h : w.filter (fun p ↦ boardOf s p) = w ∩ s := by ext; simp [boardOf]
  rw [h]

abbrev Strip := Bool × Bool × Bool × Bool × Bool
abbrev Triple := Bool × Bool × Bool

def weight (u : Triple) : ℕ := u.1.toNat + u.2.1.toNat + u.2.2.toNat

def cell (a : ℕ) (u : Triple) (c : ℕ) : Bool :=
  let n := a + u.1.toNat + u.2.2.toNat + c
  decide (n = 3 ∨ n = 2 ∧ u.2.1 = true)

def mid (u : Strip) : Triple := (u.2.1, u.2.2.1, u.2.2.2.1)

def read (b : Board) (x y : ℤ) : Strip :=
  (b (x,y-2), b (x,y-1), b (x,y), b (x,y+1), b (x,y+2))

theorem step_cell (b : Board) (x y : ℤ) :
    step b (x,y) = cell (weight (mid (read b (x-1) y))) (mid (read b x y))
      (weight (mid (read b (x+1) y))) := by
  have ht (a : Bool) : (if a = true then 1 else 0 : ℕ) = a.toNat := by cases a <;> rfl
  have hn : (offsets.filter (fun d ↦ b ((x,y) - d))).card =
      weight (mid (read b (x-1) y)) + (b (x,y-1)).toNat + (b (x,y+1)).toNat +
      weight (mid (read b (x+1) y)) := by
    rw [Finset.card_filter]
    simp [offsets, ht, read, mid, weight, Prod.mk_sub_mk]
    ac_rfl
  unfold step cell
  rw [hn]
  rfl

/-- Under superstability, a single occurrence already forces arbitrarily late returns. -/
theorem late {w l : Finset Cell} {b : Board} (hs : IsSuperstable w l)
    (hb : Matches w l b) (m : ℕ) : ∃ t : ℕ, m ≤ t ∧ Matches w l (step^[t] b) := by
  induction m with
  | zero => exact ⟨0, le_rfl, hb⟩
  | succ m ih =>
    obtain ⟨t,hle,ht⟩ := ih
    obtain ⟨u,hu,hm⟩ := hs.2.2 _ ht
    exact ⟨u+t, by omega, by rwa [Function.iterate_add_apply]⟩

theorem always_something {w l : Finset Cell} {b : Board} (hs : IsSuperstable w l)
    (hb : Matches w l b) (m : ℕ) : ∃ p, step^[m] b p = true := by
  by_contra! h
  have he : step^[m] b = boardOf ∅ := by
    funext p
    simp [boardOf, Bool.eq_false_iff.mpr (h p)]
  obtain ⟨t,hle,ht⟩ := late hs hb m
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [add_comm, Function.iterate_add_apply, he, iterate_empty] at ht
  have hl : l = ∅ := by simpa [Matches, boardOf, eq_comm] using ht
  exact hs.1.ne_empty hl

def box : Finset Cell := insert 0 offsets

theorem cause {b : Board} {p : Cell} (hp : step b p = true) :
    3 ≤ (box.filter (fun d ↦ b (p - d))).card := by
  have hn := of_decide_eq_true hp
  change (offsets.filter (fun d ↦ b (p - d))).card = 3 ∨
    (offsets.filter (fun d ↦ b (p - d))).card = 2 ∧ b p = true at hn
  have h0 : (0 : Cell) ∉ offsets := by decide
  have h0' : (0 : Cell) ∉ offsets.filter (fun d ↦ b (p-d)) :=
    fun h ↦ h0 (Finset.mem_filter.mp h).1
  unfold box
  rw [Finset.filter_insert, sub_zero]
  split
  · rw [Finset.card_insert_of_notMem h0']
    omega
  · rename_i h
    rcases hn with he | ⟨_, he⟩
    · exact le_of_eq he.symm
    · exact (h he).elim

end FC3Life
