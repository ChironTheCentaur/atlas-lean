/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchRatioRel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchRatioRel3D`

Non-vacuity: `rel_ratio` with `X_z ≡ 2`, `X_y(y) = 2 + y` on `ℝ` at `p = 1/10`, `e = 3`
(so `m = 2`, `ε = 1/10 ≤ m/2`, `L_z = 0`), every hypothesis discharged.
-/

namespace MathlibExtTest.LaunchRatioRel3D

open MathlibExt.Analysis.Scattering.LaunchRatioRel3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRatioRel3D.rel_ratio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_ratio

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRatioRel3D.cmp_logRatio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_logRatio

theorem hy : HasFDerivAt (fun y : ℝ => 2 + y) (ContinuousLinearMap.id ℝ ℝ) (1 / 10) := by
  simpa using (hasFDerivAt_id (𝕜 := ℝ) (1 / 10 : ℝ)).const_add 2

/-- **`rel_ratio` at a point**: the ratio `(2/(2 + y))³` against `1`. -/
example := rel_ratio (Xz := fun _ : ℝ => 2) (Xy := fun y => 2 + y) (p := 1 / 10) (m := 2)
  (ε := 1 / 10) (Lz := 0) 3 (hasFDerivAt_const _ _) hy (by norm_num) le_rfl (by norm_num)
  (by norm_num) le_rfl (by simp)

end MathlibExtTest.LaunchRatioRel3D
