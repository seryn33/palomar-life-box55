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

public import LifeColumns
public import LifeEncoding
public import LifePacked
public import LifeSpread

/-!
# An extinction certificate for every filling of a rectangle

In batch `b`, lane `j` is the filling with index `b * 2^k + j`. The checker supplies
all interior columns using the bit numbering `pos`. The certificate gives arbitrary
columns for a two-cell margin. The simulation uses two extra cells of
zero padding on each side for one step. The checker verifies confinement after
each tick, so the same padding can be reused throughout.
-/

@[expose] public section

open Mathoverflow132687

namespace FC3LifeBox

/-- The enlarged rectangle, expressed in infinite-plane coordinates. -/
def inside (n m : ℕ) (v p : Cell) : Prop :=
  v.1 - 2 ≤ p.1 ∧ p.1 < v.1 + (n : ℤ) + 2 ∧
  v.2 - 2 ≤ p.2 ∧ p.2 < v.2 + (m : ℤ) + 2

instance (n m : ℕ) (v p : Cell) : Decidable (inside n m v p) := by
  unfold inside
  infer_instance

/-- Interpret a single bit of every input word as a board on the whole plane. -/
def lane (n m j : ℕ) (v : Cell) (f : ℕ → ℕ → ℕ) : Board := fun p =>
  decide (inside n m v p) &&
    (f (p.1 - v.1 + 2).toNat (p.2 - v.2 + 2).toNat).testBit j

theorem lane_support {n m j : ℕ} {v : Cell} {f : ℕ → ℕ → ℕ} (p : Cell)
    (hp : lane n m j v f p = true) : inside n m v p :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp hp).1

theorem lane_start (n m k b j : ℕ) (v : Cell) (pos : ℕ → ℕ → ℕ) (halo : Halo) (hj : j < 2 ^ k)
    (x y : ℕ) (hx : x < n) (hy : y < m) :
    lane n m j v (fill n m k b pos halo) (((x : ℤ), (y : ℤ)) + v) =
      (b * 2 ^ k + j).testBit (pos x y) := by
  have h : inside n m v (((x : ℤ), (y : ℤ)) + v) := by
    simp only [inside, Prod.fst_add, Prod.snd_add]
    omega
  simp only [lane, h, decide_true, Bool.true_and, Prod.fst_add, Prod.snd_add]
  rw [show ((x : ℤ) + v.1 - v.1 + 2).toNat = x+2 by omega,
      show ((y : ℤ) + v.2 - v.2 + 2).toNat = y+2 by omega, fill,
      ite_eq_left (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel, column_bit _ _ _ _ hj]

theorem lane_grid (n m s w j : ℕ) (v : Cell) (f : ℕ → ℕ → ℕ)
    (x y : ℕ) (hy : y < m+4+2*s) (hj : j < w) :
    readBit w ((m+4+2*s)*w) j (grid s w (n+4) (m+4) f) x y =
      lane n m j v f (v.1-2-s+x, v.2-2-s+y) := by
  rw [grid_bit _ _ _ _ _ _ _ _ hy hj]
  have h : inside n m v (v.1-2-s+x, v.2-2-s+y) ↔
      (s ≤ x ∧ x < s+(n+4)) ∧ (s ≤ y ∧ y < s+(m+4)) := by
    unfold inside
    dsimp
    omega
  simp only [lane, h]
  rw [show (v.1-2-s+x-v.1+2).toNat = x-s by omega,
      show (v.2-2-s+y-v.2+2).toNat = y-s by omega]
  exact Bool.eq_iff_iff.mpr (by simp)

private theorem extended_lane (n m j : ℕ) (v : Cell) (f : ℕ → ℕ → ℕ) :
    lane (max n 5) (max m 5) j v (restrictTo n m f) = lane n m j v f := by
  funext p
  by_cases h : inside n m v p
  · have h' : inside (max n 5) (max m 5) v p := by unfold inside at *; omega
    unfold lane restrictTo
    rw [ite_eq_left (by unfold inside at h; omega)]
    simp [h, h']
  · by_cases h' : inside (max n 5) (max m 5) v p
    · unfold lane restrictTo
      rw [ite_eq_right (by unfold inside at h h'; omega)]
      simp [h]
    · simp [lane, h, h']

private theorem confined_sound {n m w j p : ℕ} {v : Cell} {b : Board} (t : ℕ) (hj : j < w)
    (hs : ∀ a : Cell, b a = true → inside n m v a)
    (hp : ∀ x y : ℕ, x < n+4+4 → y < m+4+4 →
      readBit w ((m+4+4)*w) j p x y = b (v.1-2-2+x, v.2-2-2+y))
    (h : confined w ((m+4+4)*w) (grid 2 w (n+4) (m+4) (fun _ _ => mask w)) p t = true) :
    step^[t] b = boardOf ∅ := by
  let d := (m+4+4)*w
  induction t generalizing p b with
  | zero =>
    rw [confined] at h
    have hz : p = 0 := eq_of_beq h
    subst p
    rw [Function.iterate_zero_apply]
    funext a
    simp only [boardOf, Finset.notMem_empty, decide_false]
    apply Bool.eq_false_iff.mpr
    intro ha
    have hb := hs a ha
    unfold inside at hb
    let x := (a.1-v.1+4).toNat
    let y := (a.2-v.2+4).toNat
    have e : (v.1-2-2+x, v.2-2-2+y) = a := by
      apply Prod.ext <;> dsimp [x, y] <;> omega
    specialize hp x y (by unfold x; omega) (by unfold y; omega)
    simp [e, ha, readBit] at hp
  | succ t ih =>
    let q := pulse w d p <<< (d+w)
    rw [confined, Bool.and_eq_true] at h
    have hq : q &&& grid 2 w (n+4) (m+4) (fun _ _ => mask w) = q := eq_of_beq h.1
    have hmask (x y : ℕ) (hy : y < m+4+4) (hqxy : readBit w d j q x y = true) :
        2 ≤ x ∧ x < 2+(n+4) ∧ 2 ≤ y ∧ y < 2+(m+4) := by
      have hh := congrArg (fun z => readBit w d j z x y) hq
      change readBit w d j (q &&& _) x y = readBit w d j q x y at hh
      unfold readBit at hh hqxy
      rw [Nat.testBit_and, hqxy, Bool.true_and] at hh
      rw [← readBit, grid_bit 2 w (n+4) (m+4) _ x y j hy hj] at hh
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
      exact ⟨hh.1.1.1, hh.1.1.2, hh.1.2⟩
    have he (x y : ℕ) (hx : x+2 < n+4+4) (hy : y+2 < m+4+4) :
        readBit w d j q (x+1) (y+1) = step b (v.1-2-2+x+1, v.2-2-2+y+1) := by
      have ht : readBit w d j (pulse w d p) x y =
          step b (v.1-2-2+x+1, v.2-2-2+y+1) := by
        exact pulse_step hp x y hx hy
      rw [← ht]
      unfold q readBit
      rw [Nat.testBit_shiftLeft, show (x+1)*d+((y+1)*w+j) = d+w+(x*d+(y*w+j)) by
        rw [Nat.succ_mul, Nat.succ_mul]; omega]
      simp
    have hs' (a : Cell) (ha : step b a = true) : inside n m v a := by
      obtain ⟨r, hr, h1, h2, h3, h4⟩ := neighbour ha
      have hb := hs r hr
      unfold inside at hb ⊢
      let x := (a.1-v.1+3).toNat
      let y := (a.2-v.2+3).toNat
      have e : (v.1-2-2+x+1, v.2-2-2+y+1) = a := by
        apply Prod.ext <;> dsimp [x, y] <;> omega
      specialize he x y (by unfold x; omega) (by unfold y; omega)
      rw [e, ha] at he
      have := hmask (x+1) (y+1) (by unfold y; omega) he
      unfold x y at this
      omega
    rw [Function.iterate_succ_apply]
    refine ih hs' ?_ h.2
    intro x y hx hy
    by_cases hr : 1 ≤ x ∧ x+1 < n+4+4 ∧ 1 ≤ y ∧ y+1 < m+4+4
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le' hr.1
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_of_le' hr.2.2.1
      have := he x y (by omega) (by omega)
      simpa only [q, d, Nat.cast_add, Nat.cast_one, add_assoc] using this
    · apply Bool.eq_iff_iff.mpr
      constructor
      · intro hxy
        have := hmask x y hy hxy
        omega
      · intro hxy
        have hinside := hs' _ hxy
        unfold inside at hinside
        dsimp at hinside
        omega

/-- Every checked lane dies on the full integer lattice. -/
theorem lane_extinct {n m t k b : ℕ} {pos : ℕ → ℕ → ℕ} {halo : Halo}
    (h : check n m t k b pos halo = true)
    (v : Cell) (j : ℕ) (hj : j < 2 ^ k) :
    step^[t] (lane n m j v (fill n m k b pos halo)) = boardOf ∅ := by
  rw [← extended_lane]
  let f := restrictTo n m (fill n m k b pos halo)
  exact confined_sound (n := max n 5) (m := max m 5) (v := v) (p := grid 2 (2^k)
      (max n 5 + 4) (max m 5 + 4) f) t hj (fun _ => lane_support _)
    (fun x y _ hy => lane_grid (max n 5) (max m 5) 2 (2^k) j v f x y hy hj) h

/-- An interval of filling indices has finite, uniformly short-lived extensions. -/
def Covers (n m t lo len : ℕ) : Prop :=
  ∀ a : ℕ, lo ≤ a → a < lo + len → ∀ v : Cell, ∃ c : Board,
    (∀ x y : ℕ, x < n → y < m →
      c (((x : ℤ), (y : ℤ)) + v) = a.testBit (x*m+y)) ∧
    (∀ p : Cell, c p = true → inside n m v p) ∧ step^[t] c = boardOf ∅

theorem check_sound (n m t k b : ℕ) (halo : Halo)
    (h : check n m t k b (fun x y => x*m+y) halo = true) :
    Covers n m t (b * 2 ^ k) (2 ^ k) := by
  intro a hlo hhi v
  let j := a - b * 2 ^ k
  have hj : j < 2 ^ k := by unfold j; omega
  refine ⟨lane n m j v (fill n m k b (fun x y => x*m+y) halo), ?_, fun _ => lane_support _,
    lane_extinct h v j hj⟩
  intro x y hx hy
  rw [lane_start _ _ _ _ _ _ _ _ hj x y hx hy, show b * 2 ^ k + j = a by unfold j; omega]

end FC3LifeBox
