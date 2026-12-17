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
# Encoding arbitrary translated windows

We number the sites of an `n` by `m` rectangle in order of increasing second coordinate
within each column. Every prescription of live and dead sites has an index below `2^(n*m)`.
-/

@[expose] public section

open Mathoverflow132687

namespace FC3LifeBox

/-- Axis-aligned rectangle with lower left corner at the origin. -/
def box (n m : ℕ) : Finset Cell :=
  Finset.Icc (0 : ℤ) ((n : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((m : ℤ) - 1)

theorem mem_box {n m : ℕ} {p : Cell} :
    p ∈ box n m ↔ ∃ x y : ℕ, x < n ∧ y < m ∧ p = ((x : ℤ), (y : ℤ)) := by
  obtain ⟨u, v⟩ := p
  simp only [box, Finset.mem_product, Finset.mem_Icc, Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨u.toNat, v.toNat, by omega⟩
  · rintro ⟨x, y, h⟩
    omega

theorem exists_bits (f : ℕ → Bool) (k : ℕ) :
    ∃ a : ℕ, a < 2 ^ k ∧ ∀ i < k, a.testBit i = f i := by
  induction k with
  | zero => exact ⟨0, by decide, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
  | succ k ih =>
    obtain ⟨a, ha, he⟩ := ih
    refine ⟨2 ^ k * (f k).toNat + a, ?_, ?_⟩
    · rw [pow_succ]
      cases f k <;> simp <;> omega
    · intro i hi
      rw [Nat.testBit_two_pow_mul_add _ ha]
      split
      · exact he i ‹_›
      · have : i = k := by omega
        subst i
        rw [Nat.sub_self]
        cases f k <;> decide

theorem encode (n m : ℕ) (v : Cell) (L : Finset Cell) :
    ∃ a : ℕ, a < 2 ^ (n * m) ∧ ∀ x y : ℕ, x < n → y < m →
      a.testBit (x * m + y) = boardOf L (((x : ℤ), (y : ℤ)) + v) := by
  let f (z : ℕ) := boardOf L ((((z / m : ℕ) : ℤ), ((z % m : ℕ) : ℤ)) + v)
  obtain ⟨a, ha, he⟩ := exists_bits f (n * m)
  refine ⟨a, ha, ?_⟩
  intro x y hx hy
  have h : x * m + y < n * m := calc
    x * m + y < x * m + m := Nat.add_lt_add_left hy _
    _ = (x + 1) * m := (Nat.succ_mul x m).symm
    _ ≤ n * m := Nat.mul_le_mul_right m hx
  rw [he _ h]
  dsimp only [f]
  rw [Nat.mul_comm x m, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt hy,
    Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]

end FC3LifeBox
