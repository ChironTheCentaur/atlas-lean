/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchKernelCoV3D`
-/

namespace MathlibExtTest.LaunchKernelCoV3D

open MeasureTheory MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

/-- The launch coordinates of `2 · lv(3, 1)` are `(1, 3, 2)`. -/
example : cylInv ((2 : ℝ) • MathlibExt.Analysis.Scattering.LaunchSphereCoV3D.lv 3 1) =
    (1, 3, 2) :=
  cylInv_smul_lv (by norm_num) ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ 3

/-- Control: the reversed sheet flips only the time. -/
example : flipS (1, 2, 3) = (1, 2, -3) := rfl

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.cylInv_smul_lv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cylInv_smul_lv

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.lintegral_eq_launchVol' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lintegral_eq_launchVol

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.map_launchCoord_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_launchCoord_eq

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integral_launch_eq_kernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_launch_eq_kernel

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integrable_kernel_of_launch' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integrable_kernel_of_launch

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.det_comp_neg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_comp_neg

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.negSheet_data' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms negSheet_data

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integral_launch_neg_eq_kernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_launch_neg_eq_kernel

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integrable_kernel_of_launch_neg' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integrable_kernel_of_launch_neg

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integral_twoSheet_eq_launchKernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_twoSheet_eq_launchKernel

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.integral_launch6_eq_kernel' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_launch6_eq_kernel

end MathlibExtTest.LaunchKernelCoV3D
