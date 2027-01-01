/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchSheetFactors3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchSheetFactors3D`

Non-vacuity: at the curved box of `LaunchJointCurved3D` (`curvPsi 1`, `c = 0`, `p = (0, e₁)`,
`a = 1/2`, `t = 2⁻²²`, `M₂ = 16`, `M₃ = 0`; `s = ‖Δ‖ = 1`, `δ = 32 t`, frozen bend `2`, `K = 4`)
every hypothesis of the three sheet factors is discharged: the tensor entries, the density
`|det|` (with `η G < 1`), and the weight times the conjugation at `F = S = χ₀ = 1`, floor `m = 2`.
-/

namespace MathlibExtTest.LaunchSheetFactors3D

open MathlibExt.Analysis.Scattering.LaunchSheetFactors3D
open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv boxV_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁ sqrt_Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jVv)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetFactors3D.sheet_weightConj_rel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_weightConj_rel

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetFactors3D.sheet_density_rel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_density_rel

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSheetFactors3D.sheet_tensor_rel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sheet_tensor_rel

theorem curved_psiFacts :
    LaunchPsiFacts (curvPsi 1) 0 0 Δ₁ (1 / 2) (1 / 4194304) 16 0 := by
  have hB := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))) Δ₁
    (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  exact ⟨hB, (curv_diag 1 _).1, (curv_diag 1 _).2⟩

theorem hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]

/-- The tensor entries at the curved box. -/
example (i : Fin 6) := sheet_tensor_rel curved_psiFacts (by rw [sqrt_Δ₁]; norm_num)
  (by rw [sqrt_Δ₁, hΔ]; norm_num) i

/-- The density `|det|` at the curved box (`η G < 1` discharged). -/
example := by
  have h := sheet_density_rel curved_psiFacts
  simp only [ownA₁_curv, ownA₂_curv, ownB_curv, hΔ] at h
  exact h (by norm_num)

/-- The weight times the conjugation at the curved box (`F = S = χ₀ = 1`, floor `m = 2`). -/
example := by
  have hz0 : boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3)) = 0 := by
    simp [MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA]
  have hV : jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) ((0 : EuclideanSpace ℝ (Fin 3)), Δ₁) =
      MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2) Δ₁ := by
    change MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1)
      (boxMapA (1 / 2) (1 / 4194304) 0 (0 : EuclideanSpace ℝ (Fin 3))) (1 / 2) Δ₁ = _
    rw [hz0]
  obtain ⟨v1, v2⟩ := boxV_Δ₁ 1 (1 / 2)
  have hsV : cylS (MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.boxV (curvPsi 1) 0 (1 / 2)
      Δ₁) = 1 := by
    unfold cylS; rw [v1, v2]; norm_num
  have hgm : (2 : ℝ) ≤ |bendForm (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownA₁ (1 / 2)
      (curvPsi 1) (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownA₂ (1 / 2) (curvPsi 1)
        (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (MathlibExt.Analysis.Scattering.BoxModelOwnBend3D.ownB (1 / 2) (curvPsi 1)
        (boxMapA (1 / 2) (1 / 4194304) 0 0))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁) 1 /
        cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁)))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁) 2 /
        cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4194304) (0, Δ₁)))| := by
    rw [hV, hsV, v1, v2, ownA₁_curv, ownA₂_curv, ownB_curv]
    simp [bendForm]
  exact sheet_weightConj_rel curved_psiFacts (by rw [sqrt_Δ₁]; norm_num)
    (by rw [sqrt_Δ₁, hΔ]; norm_num) (by rw [sqrt_Δ₁, hΔ]; norm_num)
    (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1) (by norm_num) (by norm_num)
    continuous_const (fun _ _ => by norm_num) (m := 2) (by norm_num) hgm
    (by rw [ownA₁_curv, ownA₂_curv, ownB_curv, sqrt_Δ₁, hΔ]; norm_num)

end MathlibExtTest.LaunchSheetFactors3D
