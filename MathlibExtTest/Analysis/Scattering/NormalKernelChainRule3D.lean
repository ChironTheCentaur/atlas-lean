/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.NormalKernelChainRule3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.NormalKernelChainRule3D`
-/

namespace MathlibExtTest.NormalKernelChainRule3D

open MathlibExt.Analysis.Scattering.NormalKernelChainRule3D
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- `cylS` at a sample point: `cylS (0, 3, 4) = 5`. -/
example : cylS (EuclideanSpace.single 1 3 + EuclideanSpace.single 2 4 : E3) = 5 := by
  rw [cylS]
  simp
  rw [show (3 : ℝ) ^ 2 + 4 ^ 2 = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Control: `cylS` is not `1/2`-Lipschitz (`cylS (0,1,0) - cylS 0 = 1 > 1/2`). -/
example : ¬ LipschitzWith (1 / 2) (cylS : E3 → ℝ) := by
  intro h
  have := h.dist_le_mul (EuclideanSpace.single 1 1) 0
  simp [cylS, dist_zero_right] at this
  norm_num at this

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelChainRule3D.contDiff_det' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contDiff_det

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelChainRule3D.lipschitzWith_cylS' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lipschitzWith_cylS

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelChainRule3D.scale_hasFDerivAt_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scale_hasFDerivAt_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelChainRule3D.jac_hasFDerivAt_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms jac_hasFDerivAt_le

/-- info: 'MathlibExt.Analysis.Scattering.NormalKernelChainRule3D.jac_hasFDerivAt_le_of_C3' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms jac_hasFDerivAt_le_of_C3

end MathlibExtTest.NormalKernelChainRule3D
