/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearRow28
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearRow29
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearRow30
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearRow31
public import MathlibExt.Geometry.SpherePackingDimensionFour.Reduction.NearRow32

/-!
# Proposition 3.5 of Jaswal (2026): the check `NearCheck`, proved

`nearCheck : NearCheck` (the row `reduction.near` of the BB1-R2 check definitions). For each row
`(m, R)` of `nearRows`, the data are the deposit file `certificates/near/row_mM_R*.json`: the
radial data `radialOfInt q mats`, the polynomial `H = hPoly hs q En Ed` and `β_l = beta_l / q`.
Lemma 3.4's hypotheses for them are `NearRowM.tests` (`radialCapTests_of` from the kernel-checked
pair tests, with the cap credits on the cosine piece `[-1, -0.607]`, and one-point tests), and
`c + m · max{β₀, β₁} < 24` is `NearRowM.c_bound`.
-/

@[expose] public section

set_option autoImplicit false

namespace D4Packing.Reduction.Near

open D4Packing.PackingBounds

/-- One row of `NearCheck` from its tests at a radius written as a fraction. -/
theorem row_of {q : ℕ} {mats : List (List (List ℤ))} {hs : List ℤ} {En Ed β0 β1 : ℤ}
    {R R' : ℝ}
    (m : ℕ) (hR : R = R')
    (h : RadialCapTests (radialOfInt q mats) (fun a => (hPoly hs q En Ed).eval a) R'
      ((β0 : ℝ) / q) ((β1 : ℝ) / q))
    (hc : (radialOfInt q mats).c + m * max ((β0 : ℝ) / q) ((β1 : ℝ) / q) < 24) :
    ∃ (X : RadialData) (H : Polynomial ℝ) (b0 b1 : ℝ),
      RadialCapTests X (fun a => H.eval a) R b0 b1 ∧ X.c + m * max b0 b1 < 24 :=
  ⟨_, _, _, _, hR ▸ h, hc⟩

/-- **Proposition 3.5's check.** -/
theorem nearCheck : NearCheck := by
  intro r hr
  simp only [nearRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl
  · exact row_of 28 (by norm_num) NearRow28.tests NearRow28.c_bound
  · exact row_of 29 (by norm_num) NearRow29.tests NearRow29.c_bound
  · exact row_of 30 (by norm_num) NearRow30.tests NearRow30.c_bound
  · exact row_of 31 (by norm_num) NearRow31.tests NearRow31.c_bound
  · exact row_of 32 (by norm_num) NearRow32.tests NearRow32.c_bound

end D4Packing.Reduction.Near
