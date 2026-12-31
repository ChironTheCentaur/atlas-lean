/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D`
-/

namespace MathlibExtTest.WeightedLaunchKernelDeriv3D

open MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D

/-- Control of the majorant: with `B ≡ 0` the derivative majorant of the two-sheet kernel is `0`. -/
example (D : MathlibExt.Analysis.Scattering.KernelToBox3D.E3 →L[ℝ] ℝ)
    (Qp Qm : MathlibExt.Analysis.Scattering.KernelToBox3D.E3 →L[ℝ] Pq) :
    ‖(2 : ℝ) • ((0 : Pq →L[ℝ] ℝ).comp Qp + (0 : Pq →L[ℝ] ℝ).comp Qm) + ((0 : ℝ) + 0) • D‖ ≤
      |(2 : ℝ)| * (‖(0 : Pq →L[ℝ] ℝ)‖ * ‖Qp‖ + ‖(0 : Pq →L[ℝ] ℝ)‖ * ‖Qm‖) +
        (|(0 : ℝ)| + |(0 : ℝ)|) * ‖D‖ :=
  norm_twoSheet_deriv_le 2 0 0 D Qp Qm 0 0

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.hasFDerivAt_twoSheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_twoSheet

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.norm_twoSheet_deriv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_twoSheet_deriv_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.norm_fderiv_launchKernel_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_fderiv_launchKernel_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.norm_weight_sub_deriv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_weight_sub_deriv_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.norm_fderiv_launchKernel_weight_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_fderiv_launchKernel_weight_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.WeightedLaunchKernelDeriv3D.phaseWeight_fderiv_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms phaseWeight_fderiv_le

end MathlibExtTest.WeightedLaunchKernelDeriv3D
