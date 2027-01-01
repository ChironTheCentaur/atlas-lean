/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchConeCoord3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchConeCoord3D`

Non-vacuity: `cone_lam_deriv` and `cone_s_deriv` at the curved box (`curvPsi 1`, `c = 0`,
`Z = 0`, `Δ = e₁`, `a = 1/2`, `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`) with `L_u` from `norm_jUv'_le`;
the true launch is off its axis because `s(V) = 1` and `‖U − V‖ ≤ δ < 1`.
-/

namespace MathlibExtTest.LaunchConeCoord3D

open MathlibExt.Analysis.Scattering.LaunchConeCoord3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp boxV_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv joint_coord_bounds)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (abs_cylS_sub_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeCoord3D.cone_lam_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_lam_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeCoord3D.cone_s_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_s_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeCoord3D.norm_jUv'_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_jUv'_le

theorem hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]

/-- Both derivative sizes at the curved box. -/
example : ∃ Lu : ℝ, 0 < cylS (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁)) ∧
    ‖(MathlibExt.Analysis.Scattering.LaunchCoordDeriv3D.lD
        (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁))).comp
      (MathlibExt.Analysis.Scattering.LaunchCoordJoint3D.jUv' (curvPsi 1) 0 (1 / 2)
        (1 / 4194304) ((0 : E3), Δ₁))‖ ≤
      (1 + |MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.cylL
          (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁))|) /
        cylS (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁)) * Lu := by
  have hB := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3)) Δ₁
    (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  have hG0 := (curv_diag 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3))).1
  have hG1 := (curv_diag 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3))).2
  have hz0 : boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3) = 0 := by
    simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA]
  have hsV : cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁)) = 1 := by
    change cylS (MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1)
      (boxMapA (1 / 2) (1 / 4194304) 0 (0 : E3)) (1 / 2) Δ₁) = 1
    rw [hz0]
    obtain ⟨v1, v2⟩ := boxV_Δ₁ 1 (1 / 2)
    unfold cylS; rw [v1, v2]; norm_num
  obtain ⟨hδ, -, -⟩ := joint_coord_bounds (c := 0) hB hG0 hG1
  rw [hΔ] at hδ
  have hs : 0 < cylS (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁)) := by
    have h1 := abs_cylS_sub_le (jUv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : E3), Δ₁))
    rw [hsV] at h1
    have : (1 / 4194304 : ℝ) * (2 * 16 * 1 ^ 2 + 0 / (2 * (1 / 2)) * 1 ^ 3) < 1 := by norm_num
    linarith [(abs_le.1 h1).1]
  exact ⟨_, hs, (cone_lam_deriv hB (norm_jUv'_le hB hG0 hG1) hs).2⟩

end MathlibExtTest.LaunchConeCoord3D
