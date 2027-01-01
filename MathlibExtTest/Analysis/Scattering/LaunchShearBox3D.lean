/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchShearBox3D
import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchShearBox3D`

Non-vacuity with numbers: at the curved box `curvPsi 1`, `z = 0`, `Δ = e₁`, `a = 1/2`, `t = 2⁻²²`
(`M₂ = 16`, `M₃ = 0`, own coefficients `2, 2, 0`, so `K = 4`), `ε₀ = 64 t`, `ε₁ = 16 t`,
`φ = 64 t + 16 · 16 t = 320 t`, and the sharp bound gives `|det − 1| ≤ 1/1000`.
-/

namespace MathlibExtTest.LaunchShearBox3D

open MathlibExt.Analysis.Scattering.LaunchShearBox3D
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (dY)
open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearBox3D.box_det_sub_le_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_det_sub_le_sharp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearBox3D.abs_modelG_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_modelG_le

/-- **The sharp determinant bound at a curved box, with numbers.** -/
example : |LinearMap.det (dY (curvPsi 1) (0, diagLin (boxScaleA (1 / 2) (1 / 4194304)) Δ₁) :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) - 1| ≤ 1 / 1000 := by
  have hB := curved_boxHyp 1 0 Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  have h := box_det_sub_le_sharp hB.ha hB.ht hB.hat hB.hψ1 hB.hM₂ hB.hψ hB.hM₃
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ] at h
  norm_num at h
  linarith

end MathlibExtTest.LaunchShearBox3D
