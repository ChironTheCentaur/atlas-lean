/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchRowSplit3D
import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchRowSplit3D`

The last example discharges every hypothesis of `box_model_fderiv_row_le` at the curved box
`curvPsi 1`, `z = 0`, `Δ = e₁`, `a = 1/2`, `t = 2⁻²²` (`M₂ = 16`, `M₃ = 0`): the row error is then
`≤ 16 t ‖h‖`; the same box (with the diagonal identity `curv_diag`) discharges
`jacZ_sub_row_le`.
-/

namespace MathlibExtTest.LaunchRowSplit3D

open MathlibExt.Analysis.Scattering.LaunchRowSplit3D
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRowSplit3D.box_model_fderiv_row_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_model_fderiv_row_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRowSplit3D.jacZ_sub_row_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms jacZ_sub_row_le

/-- **Non-vacuity of the row split at a curved box.** -/
example : True := by
  have hB := curved_boxHyp 1 0 Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  have := fun h i hi => box_model_fderiv_row_le hB.ha hB.ht hB.hat hB.hψ1 hB.hM₂ hB.hψ hB.hM₃ h i hi
  have := fun h k i hi =>
    jacZ_sub_row_le hB.ha hB.ht hB.hat (curv_diag 1 0).2 hB.hψ hB.hM₃ h k i hi
  trivial

end MathlibExtTest.LaunchRowSplit3D
