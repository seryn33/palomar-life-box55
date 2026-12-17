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
columns for a two-cell margin. For extinction at time `t`, the packing has an additional `2*t` cells of
zero padding on each side. This pays for both outward propagation and the backward
cones of all potentially live output cells.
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

/-- Every checked lane dies on the full integer lattice. -/
theorem lane_extinct {n m t k b : ℕ} {pos : ℕ → ℕ → ℕ} {halo : Halo}
    (h : check n m t k b pos halo = true)
    (v : Cell) (j : ℕ) (hj : j < 2 ^ k) :
    step^[t] (lane n m j v (fill n m k b pos halo)) = boardOf ∅ := by
  let f := fill n m k b pos halo
  let u := v.1 - 2 - (↑(2*t) : ℤ)
  let r := v.2 - 2 - (↑(2*t) : ℤ)
  have he := simulate_bit (rows := n+4+2*(2*t)) (u := u) (v := r)
    (fun x y _ hy => lane_grid n m (2*t) (2^k) j v f x y hy hj) t
  have hz : simulate (2 ^ k) ((m+4+2*(2*t))*(2^k))
      (grid (2*t) (2^k) (n+4) (m+4) f) t = 0 := eq_of_beq h
  rw [hz] at he
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [boardOf, Finset.notMem_empty, decide_false, Bool.false_eq_true, iff_false]
  intro hp
  have hb := spread (n := n) (m := m) (v := v)
    (fun q hq => lane_support q hq) t p hp
  let x := (p.1-u-t).toNat
  let y := (p.2-r-t).toNat
  have hx : x+2*t < n+4+2*(2*t) := by unfold x u; omega
  have hy : y+2*t < m+4+2*(2*t) := by unfold y r; omega
  have ep : (u+x+t,r+y+t) = p := by
    apply Prod.ext <;> dsimp [x, y, u, r] <;> omega
  specialize he x y hx hy
  rw [ep] at he
  change step^[t] (lane n m j v f) p = true at hp
  simp [readBit, hp] at he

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

theorem Covers.join {n m t lo len len' : ℕ} (h : Covers n m t lo len)
    (h' : Covers n m t (lo + len) len') : Covers n m t lo (len + len') := by
  intro a hlo hhi
  by_cases ha : a < lo + len
  · exact h a hlo ha
  · exact h' a (by omega) (by omega)

end FC3LifeBox
