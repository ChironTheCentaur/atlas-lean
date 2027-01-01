/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchPsiFacts3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchPsiFacts3D`

Non-vacuity: the curved box of `LaunchJointCurved3D` (`curvPsi 1`, `c = 0`, `p = (0, e₁)`,
`a = 1/2`, `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`) meets every field of `LaunchPsiFacts`, the smallness
`η G ≤ 1/2` of the sharp inverse density holds, and its value error is `≤ 1/20` (the crude
`joint_det_instance` had `≤ 2`).
-/

namespace MathlibExtTest.LaunchPsiFacts3D

open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchPsiFacts3D.cmp_jointDens_inv_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_jointDens_inv_sharp

/-- The curved box meets every field of `LaunchPsiFacts`. -/
theorem curved_psiFacts :
    LaunchPsiFacts (curvPsi 1) 0 0 Δ₁ (1 / 2) (1 / 4194304) 16 0 := by
  have hB := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))) Δ₁
    (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  exact ⟨hB, (curv_diag 1 _).1, (curv_diag 1 _).2⟩

/-- **The sharp inverse density at the curved box, with numbers.** -/
example : ∃ (f' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (η η' B L : ℝ),
    Cmp (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        ((boxJacMat (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1) (1 / 2) (1 / 4194304)
          p.2).det)⁻¹) (fun _ => 1) f' 0 ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁) η η' B L ∧
      η ≤ 1 / 20 ∧ B ≤ 1 := by
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  have h := cmp_jointDens_inv_sharp curved_psiFacts
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ] at h
  obtain ⟨f', hc⟩ := h (by norm_num)
  exact ⟨f', _, _, _, _, hc, by norm_num, by norm_num⟩

end MathlibExtTest.LaunchPsiFacts3D
