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
public import Life_reduction

/-!
# A bit-parallel Life gate

Each bit position represents a separate neighbourhood. The inputs have the same ordering
as the three vertical triples in `FC3Life.step_cell`, with the central cell in `e`.
-/

@[expose] public section

namespace FC3LifeBox

set_option maxHeartbeats 3000000 in
theorem gate_bit (a b c d e f g h i j : ℕ) :
    (gate a b c d e f g h i).testBit j =
      FC3Life.cell (FC3Life.weight (a.testBit j, b.testBit j, c.testBit j))
        (d.testBit j, e.testBit j, f.testBit j)
        (FC3Life.weight (g.testBit j, h.testBit j, i.testBit j)) := by
  simp only [gate, combine, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or]
  generalize a.testBit j = A, b.testBit j = B, c.testBit j = C, d.testBit j = D,
    e.testBit j = E, f.testBit j = F, g.testBit j = G, h.testBit j = H, i.testBit j = I
  revert A B C D E F G H I
  decide +kernel

theorem gate_zero : gate 0 0 0 0 0 0 0 0 0 = 0 := by rfl

end FC3LifeBox
