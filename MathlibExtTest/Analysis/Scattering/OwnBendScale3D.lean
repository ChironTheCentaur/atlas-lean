/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OwnBendScale3D
import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.OwnBendScale3D`

Non-vacuity at the curved model `curvPsi 1`: `ownA₁ (1/2) = 2` and `ownA₁ (1/4) = 4`
(`LaunchBoxCurved3D.ownA₁_curv`), and `ownA₁_scale` relates them with `a′/a = 2`.
-/

namespace MathlibExtTest.OwnBendScale3D

open MathlibExt.Analysis.Scattering.OwnBendScale3D
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi ownA₁_curv)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- info:
'MathlibExt.Analysis.Scattering.OwnBendScale3D.abs_ownBend_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_ownBend_sub_le

/-- The scaling at a curved model point: `own(1/4) = 2·own(1/2)`, both read off `ownA₁_curv`. -/
example (z : E3) : ownA₁ (1 / 4) (curvPsi 1) z = 2 * ownA₁ (1 / 2) (curvPsi 1) z := by
  have h := ownA₁_scale (a := 1 / 4) (a' := 1 / 2) (curvPsi 1) z (by norm_num) (by norm_num)
  rw [h]; norm_num

/-- The two values agree with the model's own formula `1/a`. -/
example (z : E3) : ownA₁ (1 / 4) (curvPsi 1) z = 4 ∧ ownA₁ (1 / 2) (curvPsi 1) z = 2 := by
  rw [ownA₁_curv, ownA₁_curv]; norm_num

end MathlibExtTest.OwnBendScale3D
