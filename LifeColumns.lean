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

public import LifeCalc
public import LifeFinite

/-!
# Columns of the truth table of binary assignments

A batch consists of all assignments with the same high bits `b`. The low `k` bits
vary over the rows, in increasing order. One natural number stores a whole column.
-/

@[expose] public section

namespace FC3LifeBox

theorem lowColumn_bit (k i j : ℕ) (hi : i < k) :
    (lowColumn k i).testBit j = (decide (j < 2 ^ k) && j.testBit i) := by
  induction k generalizing j with
  | zero => omega
  | succ k ih =>
    rw [lowColumn, pow_succ]
    by_cases h : i = k
    · subst i
      rw [ite_eq_left rfl, mask, Nat.one_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < 2 ^ k
      · simp [Nat.testBit_lt_two_pow hj, Nat.not_le.mpr hj]
      by_cases hj' : j < 2 ^ k * 2
      · have e := Nat.testBit_two_pow_add_eq (j - 2 ^ k) k
        rw [Nat.add_sub_of_le (by omega), Nat.testBit_lt_two_pow (show j - 2 ^ k < 2 ^ k by omega)] at e
        simp [e, hj', show j ≥ 2 ^ k by omega, show j - 2 ^ k < 2 ^ k by omega]
      · simp [hj', show ¬ j - 2 ^ k < 2 ^ k by omega]
    · have hlt : i < k := by omega
      rw [ite_eq_right h, Nat.testBit_or, Nat.testBit_shiftLeft, ih j hlt, ih _ hlt]
      by_cases hj : j < 2 ^ k
      · simp [hj, Nat.not_le.mpr hj, show j < 2 ^ k * 2 by omega]
      have e := Nat.testBit_two_pow_add_gt hlt (j - 2 ^ k)
      rw [Nat.add_sub_of_le (by omega)] at e
      simp [hj, show j ≥ 2 ^ k by omega, show j - 2 ^ k < 2 ^ k ↔ j < 2 ^ k * 2 by omega, e]

theorem column_bit (k b i j : ℕ) (hj : j < 2 ^ k) :
    (column k b i).testBit j = (b * 2 ^ k + j).testBit i := by
  rw [Nat.mul_comm, Nat.testBit_two_pow_mul_add b hj, column]
  by_cases h : i < k
  · simp [h, lowColumn_bit k i j h, hj]
  · cases b.testBit (i - k) <;> simp [h, hj, mask, Nat.one_shiftLeft]

end FC3LifeBox
