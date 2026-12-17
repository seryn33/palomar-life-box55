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

public import LifeCircuit

/-!
# Simulating a rectangle of Life by shifts

A position occupies a word of `w` bits, one per independent board. The displacement of
one row is `d` bits. In each tick we read a three by three square using *right* shifts.
The output at `(x,y)` is centred on the input at `(x+1,y+1)`. LifePanel shifts it
back into place and checks the boundary before the next tick.
-/

@[expose] public section

open Mathoverflow132687

namespace FC3LifeBox

private theorem truncate_eq (x w : ℕ) : x &&& mask w = x % 2 ^ w := by
  rw [mask, Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod]

theorem pack_bit (w n : ℕ) (f : ℕ → ℕ) (x j : ℕ) (hj : j < w) :
    (pack w n f).testBit (x*w+j) = (decide (x < n) && (f x).testBit j) := by
  induction n generalizing f x with
  | zero => simp [pack]
  | succ n ih =>
    cases x with
    | zero =>
      simp [pack, truncate_eq, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hj,
        Nat.not_le.mpr hj]
    | succ x =>
      have h : (x+1)*w+j = w + (x*w+j) := by rw [Nat.succ_mul]; omega
      rw [pack, h, Nat.testBit_or, truncate_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      simp [ih]

theorem pad_bit (s w n : ℕ) (f : ℕ → ℕ) (x j : ℕ) (hj : j < w) :
    (pad s w n f).testBit (x*w+j) =
      (decide (s ≤ x ∧ x < s+n) && (f (x-s)).testBit j) := by
  rw [pad, Nat.testBit_shiftLeft]
  by_cases h : s ≤ x
  · have e : x*w+j-s*w = (x-s)*w+j := by
      rw [Nat.sub_mul]
      have := Nat.mul_le_mul_right w h
      omega
    have le : s*w ≤ x*w+j := by have := Nat.mul_le_mul_right w h; omega
    rw [e, pack_bit _ _ _ _ _ hj]
    simp [le, h, show x - s < n ↔ x < s + n by omega]
  · have lt := Nat.mul_le_mul_right w (show x+1 ≤ s by omega)
    rw [Nat.succ_mul] at lt
    simp [h, show ¬x*w+j ≥ s*w by omega]

theorem grid_bit (s w n m : ℕ) (f : ℕ → ℕ → ℕ) (x y j : ℕ)
    (hy : y < m+2*s) (hj : j < w) :
    readBit w ((m+2*s)*w) j (grid s w n m f) x y =
      (decide (s ≤ x ∧ x < s+n) && decide (s ≤ y ∧ y < s+m) &&
        (f (x-s) (y-s)).testBit j) := by
  have hh : y*w+j < (m+2*s)*w := by
    have := Nat.mul_le_mul_right w hy
    rw [Nat.succ_mul] at this
    omega
  rw [grid, readBit, pad_bit _ _ _ _ _ _ hh, pad_bit _ _ _ _ _ _ hj, Bool.and_assoc]

private theorem pulse_eq (w d p : ℕ) :
    pulse w d p = gate p (p >>> w) (p >>> (2*w))
      (p >>> d) (p >>> (d+w)) (p >>> (d+2*w))
      (p >>> (2*d)) (p >>> (2*d+w)) (p >>> (2*d+2*w)) := by
  simp only [pulse, gate, Nat.shiftRight_xor_distrib, Nat.shiftRight_and_distrib,
    Nat.shiftRight_or_distrib, ← Nat.shiftRight_add, Nat.add_comm (2*w) d,
    Nat.add_comm (2*w) (2*d), Nat.add_comm w (2*d)]

theorem pulse_bit (w d j p x y : ℕ) :
    let b := readBit w d j p
    readBit w d j (pulse w d p) x y =
      FC3Life.cell (FC3Life.weight (b x y, b x (y+1), b x (y+2)))
        (b (x+1) y, b (x+1) (y+1), b (x+1) (y+2))
        (FC3Life.weight (b (x+2) y, b (x+2) (y+1), b (x+2) (y+2))) := by
  simp only [readBit, pulse_eq, gate_bit, Nat.testBit_shiftRight]
  simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

/-- The complete neighbourhood must fit inside the packed rectangle. -/
theorem pulse_step {w d j p rows cols : ℕ} {u v : ℤ} {b : Board}
    (h : ∀ x y : ℕ, x < rows → y < cols →
      readBit w d j p x y = b (u+x, v+y))
    (x y : ℕ) (hx : x+2 < rows) (hy : y+2 < cols) :
    readBit w d j (pulse w d p) x y = step b (u+x+1, v+y+1) := by
  rw [pulse_bit, FC3Life.step_cell]
  simp only [FC3Life.mid, FC3Life.read]
  simp (disch := omega) only [h]
  simp [add_assoc, sub_eq_add_neg]

end FC3LifeBox
