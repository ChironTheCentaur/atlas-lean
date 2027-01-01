/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchShearJoint3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchShearJoint3D` and `LaunchShearDeriv3D`

Non-vacuity with numbers: at the curved box of `LaunchJointCurved3D` (`curvPsi 1`, `c = 0`,
`p = (0, e₁)`, `a = 1/2`, `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`, `K = 4`): `φ = 320 t`, `φ′ = 576 t`, and
the sharp relative errors satisfy `η G ≤ 1/50`, `η′ G ≤ 1/20` (the crude `rel_jointJac_det` had
`η G ≈ 0.275` at the same point).
-/

namespace MathlibExtTest.LaunchShearJoint3D

open MathlibExt.Analysis.Scattering.LaunchShearJoint3D
open MathlibExt.Analysis.Scattering.LaunchShearDeriv3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchRelCalc3D (Rel)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearJoint3D.rel_jointJac_det_sharp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_jointJac_det_sharp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchShearDeriv3D.rel_det_shear'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_det_shear

/-- **The sharp joint determinant at a curved box, with numbers.** -/
example : ∃ (D₁ D₀ : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (G η η' L : ℝ),
    Rel (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
        (boxJacMat (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 p.1) (1 / 2) (1 / 4194304)
          p.2).det) (fun _ => 1) D₁ D₀ ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁) G η η' L ∧
      η * G ≤ 1 / 50 ∧ η' * G ≤ 1 / 20 := by
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  set z := boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))
  have hB := curved_boxHyp 1 z Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  rw [abs_one, mul_one] at hB
  obtain ⟨D₁, D₀, r⟩ := rel_jointJac_det_sharp (ψ := curvPsi 1) (c := 0) (Z := 0) (Δ := Δ₁)
    hB.ha hB.ht hB.hat hB.hψ1 (curv_diag 1 z).2 hB.hM₂ hB.hψ hB.hM₃
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ] at r
  refine ⟨D₁, D₀, _, _, _, _, r, ?_, ?_⟩ <;> norm_num

end MathlibExtTest.LaunchShearJoint3D
