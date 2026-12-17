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
meta import LifeWitness

/-!
# Checked extinction certificates

The generator proposes only the exterior columns. Each proposition is checked
by reduction in the kernel, with the assignments reconstructed by LifeCalc.
Each batch splits into independent panels of 32,768 fillings, joined by Checked.join.
The 5 × 5 proof uses one batch per boundary key. The 4 × 4 and 4 × 5 proofs
retain the sharper three- and four-tick bounds.
-/

namespace FC3LifeBox

set_option maxHeartbeats 2000000

certify cert44 4 4 3 16 0 using 15 (fun x y => x*4+y)

certify cert45 4 5 4 20 0 using 15 (fun x y => x*5+y)

certify batch0 5 5 5 17 0 using 15 pos55
certify batch1 5 5 5 17 1 using 15 pos55
certify batch3 5 5 5 17 3 using 15 pos55
certify batch5 5 5 5 17 5 using 15 pos55
certify batch6 5 5 5 17 6 using 15 pos55
certify batch7 5 5 5 17 7 using 15 pos55
certify batch12 5 5 5 17 12 using 15 pos55
certify batch13 5 5 5 17 13 using 15 pos55
certify batch15 5 5 5 17 15 using 15 pos55
certify batch18 5 5 5 17 18 using 15 pos55
certify batch19 5 5 5 17 19 using 15 pos55
certify batch23 5 5 5 17 23 using 15 pos55
certify batch24 5 5 5 17 24 using 15 pos55
certify batch25 5 5 5 17 25 using 15 pos55
certify batch26 5 5 5 17 26 using 15 pos55
certify batch27 5 5 5 17 27 using 15 pos55
certify batch28 5 5 5 17 28 using 15 pos55
certify batch29 5 5 5 17 29 using 15 pos55
certify batch30 5 5 5 17 30 using 15 pos55
certify batch31 5 5 5 17 31 using 15 pos55
certify batch49 5 5 5 17 49 using 15 pos55
certify batch51 5 5 5 17 51 using 15 pos55
certify batch53 5 5 5 17 53 using 15 pos55
certify batch54 5 5 5 17 54 using 15 pos55
certify batch55 5 5 5 17 55 using 15 pos55
certify batch60 5 5 5 17 60 using 15 pos55
certify batch61 5 5 5 17 61 using 15 pos55
certify batch63 5 5 5 17 63 using 15 pos55
certify batch77 5 5 5 17 77 using 15 pos55
certify batch78 5 5 5 17 78 using 15 pos55
certify batch79 5 5 5 17 79 using 15 pos55
certify batch90 5 5 5 17 90 using 15 pos55
certify batch91 5 5 5 17 91 using 15 pos55
certify batch95 5 5 5 17 95 using 15 pos55
certify batch102 5 5 5 17 102 using 15 pos55
certify batch103 5 5 5 17 103 using 15 pos55
certify batch109 5 5 5 17 109 using 15 pos55
certify batch111 5 5 5 17 111 using 15 pos55
certify batch123 5 5 5 17 123 using 15 pos55
certify batch125 5 5 5 17 125 using 15 pos55
certify batch126 5 5 5 17 126 using 15 pos55
certify batch127 5 5 5 17 127 using 15 pos55
certify batch255 5 5 5 17 255 using 15 pos55

public theorem cert55 : ∀ b ∈ reps55, Checked 5 5 5 17 b pos55 := by
  simp only [reps55, List.forall_mem_cons]
  exact ⟨batch0, batch1, batch3, batch5, batch6, batch7, batch12, batch13, batch15,
    batch18, batch19, batch23, batch24, batch25, batch26, batch27, batch28, batch29,
    batch30, batch31, batch49, batch51, batch53, batch54, batch55, batch60, batch61,
    batch63, batch77, batch78, batch79, batch90, batch91, batch95, batch102, batch103,
    batch109, batch111, batch123, batch125, batch126, batch127, batch255, fun _ h => nomatch h⟩

end FC3LifeBox
