/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchConeSheet3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D
import MathlibExt.Analysis.Scattering.LaunchShearBox3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchConeSheet3D`

Non-vacuity: `cone_sheet_sub_le` at a point of the near-axis cone, with every hypothesis
discharged. The bend is `a₁ = a₂ = 1`, `b = 0` (`κ = 1` on every unit direction, `K = 2`),
`δ = 1/4`, `Δ = (24, 1/2, 0)` (so `|Δ′| = 1/2 = 2δ` and `24δ = 6 ≤ |Δ|`), the launch `u` is the
frozen one, `F = S = χ₀ = 1`, `χ = 1`, `D = Q = 1`.

And `cone_sheet_box` at a real launch phase: `curvPsi 1` (own bend `2, 2, 0`, `K = 4`,
`M₂ = 16`, `M₃ = 0`), `a = 1/2`, `t = 1/4112`, `Z = 0`, `Δ = (4, 1/4, 0)`, so that
`δ = 32 t ‖Δ‖² = 1/8`, `|Δ′| = 1/4 = 2δ`, `24δ = 3 ≤ ‖Δ‖`, `2Kδ = 1`; the true launch is off its
axis because `s(V) = 1/4 > δ`, the density bound is `box_det_sub_le_sharp`, and `Q ≡ 1`.
-/

namespace MathlibExtTest.LaunchConeSheet3D

open MathlibExt.Analysis.Scattering.LaunchConeSheet3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.cone_sheet_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_sheet_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.cone_sheet_box'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_sheet_box

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.abs_sheet_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_sheet_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeSheet3D.abs_weightConj_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_weightConj_le

/-- The test point. -/
noncomputable def Δc : E3 := !₂[24, 1 / 2, 0]

theorem Δc_apply : Δc 0 = 24 ∧ Δc 1 = 1 / 2 ∧ Δc 2 = 0 := by
  simp [Δc]

theorem sqrt_Δc : √(Δc 1 ^ 2 + Δc 2 ^ 2) = 1 / 2 := by
  obtain ⟨-, h1, h2⟩ := Δc_apply
  rw [h1, h2, show ((1 : ℝ) / 2) ^ 2 + 0 ^ 2 = (1 / 2) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem norm_Δc_ge : 24 ≤ ‖Δc‖ := by
  have h := PiLp.norm_apply_le Δc 0
  rw [Δc_apply.1, Real.norm_eq_abs] at h
  norm_num at h
  exact h

/-- On a unit direction the bend `a₁ = a₂ = 1`, `b = 0` is `1`. -/
theorem bend_one (u : E3) (hs : 0 < cylS u) :
    (1 : ℝ) ≤ MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm 1 1 0
      (u 1 / cylS u) (u 2 / cylS u) := by
  have h2 : cylS u ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  unfold MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D.bendForm
  rw [div_pow, div_pow]
  have : 1 * (u 1 ^ 2 / cylS u ^ 2) + 2 * 0 * (u 1 / cylS u) * (u 2 / cylS u) +
      1 * (u 2 ^ 2 / cylS u ^ 2) = (u 1 ^ 2 + u 2 ^ 2) / cylS u ^ 2 := by ring
  rw [this, ← h2, div_self (by positivity)]

theorem hs_c : 0 < cylS (frozenPsi 1 1 0 0 Δc) := by
  rw [frozen_cylS, sqrt_Δc]; norm_num

/-- **`cone_sheet_sub_le` at a cone point**, `k = 2`. -/
example (i j : Fin 6) :=
  cone_sheet_sub_le 1 1 0 (Δ := Δc) (u := frozenPsi 1 1 0 0 Δc) (δ := 1 / 4) (F := 1) (S := 1)
    (χ₀ := 1) (κ₀ := 1) (D := 1) (D₀ := 1) (Q₁ := 1) (Q₀ := 1) (B₀ := 1) (χ := fun _ => 1)
    one_pos zero_le_one one_pos (fun _ _ => by norm_num) (by rw [sqrt_Δc]; norm_num)
    (by rw [sqrt_Δc]; norm_num) (by linarith [norm_Δc_ge]) (by norm_num)
    (by simp) hs_c (bend_one _ hs_c) (bend_one _ hs_c) (by norm_num) le_rfl (by norm_num)
    (by norm_num) i j 2

open MathlibExt.Analysis.Scattering.LaunchPsiFacts3D (LaunchPsiFacts)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxMapA)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp ownA₁_curv ownA₂_curv
  ownB_curv)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (abs_cylS_sub_le)
open MathlibExt.Analysis.Scattering.LaunchShearBox3D (box_det_sub_le_sharp)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (det_boxJacMat)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

/-- The box test point. -/
noncomputable def Δb : E3 := !₂[4, 1 / 4, 0]

theorem Δb_apply : Δb 0 = 4 ∧ Δb 1 = 1 / 4 ∧ Δb 2 = 0 := by simp [Δb]

theorem sqrt_Δb : √(Δb 1 ^ 2 + Δb 2 ^ 2) = 1 / 4 := by
  obtain ⟨-, h1, h2⟩ := Δb_apply
  rw [h1, h2, show ((1 : ℝ) / 4) ^ 2 + 0 ^ 2 = (1 / 4) ^ 2 by norm_num]
  exact Real.sqrt_sq (by norm_num)

theorem norm_Δb_sq : ‖Δb‖ ^ 2 = 257 / 16 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := Δb_apply
  simp only [Real.norm_eq_abs, sq_abs, h0, h1, h2]; norm_num

theorem norm_Δb_ge : 4 ≤ ‖Δb‖ := by
  have h := PiLp.norm_apply_le Δb 0
  rwa [Δb_apply.1, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h

theorem δb : (1 / 4112 : ℝ) * (2 * 16 * ‖Δb‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δb‖ ^ 3) = 1 / 8 := by
  rw [norm_Δb_sq]; norm_num

theorem facts_b : LaunchPsiFacts (curvPsi 1) 0 0 Δb (1 / 2) (1 / 4112) 16 0 := by
  have hB := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4112) 0 (0 : E3)) Δb
    (a := 1 / 2) (t := 1 / 4112) (by norm_num) (by norm_num) (by norm_num)
  rw [abs_one, mul_one] at hB
  exact ⟨hB, (curv_diag 1 _).1, (curv_diag 1 _).2⟩

/-- On a unit direction the bend `2, 2, 0` is `2`. -/
theorem bend_two (u : E3) (hs : 0 < cylS u) :
    (1 : ℝ) ≤ bendForm (1 / (1 / 2)) (1 / (1 / 2)) 0 (u 1 / cylS u) (u 2 / cylS u) := by
  have h2 : cylS u ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  unfold bendForm
  rw [div_pow, div_pow]
  have : 1 / (1 / 2) * (u 1 ^ 2 / cylS u ^ 2) + 2 * 0 * (u 1 / cylS u) * (u 2 / cylS u) +
      1 / (1 / 2) * (u 2 ^ 2 / cylS u ^ 2) = 2 * ((u 1 ^ 2 + u 2 ^ 2) / cylS u ^ 2) := by ring
  rw [this, ← h2, div_self (by positivity)]; norm_num

/-- **`cone_sheet_box` at a launch phase**, `k = 2`, with the density bound of
`box_det_sub_le_sharp`. -/
example (i j : Fin 6) : ∃ C : ℝ,
    |∏ k, MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheetTrue (curvPsi 1) 0 (1 / 2)
        (1 / 4112) 1 1 (fun _ => 1) i j (fun _ => 1) k ((0 : E3), Δb) -
      ∏ k, MathlibExt.Analysis.Scattering.LaunchSheetProduct3D.sheetFrozen (curvPsi 1) 0 (1 / 2)
        (1 / 4112) 1 1 (fun _ => 1) i j (fun _ => 1) k ((0 : E3), Δb)| ≤ C := by
  have h := facts_b
  have hδ := h.box.hδ
  rw [δb] at hδ
  have hsV : cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)) = 1 / 4 := by
    change cylS (frozenPsi _ _ _ 0 Δb) = _
    rw [frozen_cylS, sqrt_Δb]
  have hs : 0 < cylS (jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)) := by
    have h1 := abs_cylS_sub_le (jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb))
      (jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb))
    rw [hsV] at h1
    have h2 : ‖jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb) -
        jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)‖ ≤ 1 / 8 := hδ
    linarith [(abs_le.1 h1).1]
  have hD := box_det_sub_le_sharp h.box.ha h.box.ht h.box.hat h.box.hψ1 h.box.hM₂ h.box.hψ
    h.box.hM₃
  dsimp only at hD
  rw [← det_boxJacMat _ _ h.box.ha h.box.ht] at hD
  obtain ⟨X, hX1, hX0⟩ : ∃ X, |(MathlibExt.Analysis.Scattering.LaunchDensCompare3D.boxJacMat
      (curvPsi 1) (boxMapA (1 / 2) (1 / 4112) 0 0) (1 / 2) (1 / 4112) Δb).det - 1| ≤ X ∧
      0 ≤ X := ⟨_, hD, by positivity⟩
  have hD' : |(MathlibExt.Analysis.Scattering.LaunchDensCompare3D.boxJacMat
      (curvPsi 1) (boxMapA (1 / 2) (1 / 4112) 0 0) (1 / 2) (1 / 4112) Δb).det| ≤ 1 + X := by
    have := abs_sub_abs_le_abs_sub ((MathlibExt.Analysis.Scattering.LaunchDensCompare3D.boxJacMat
      (curvPsi 1) (boxMapA (1 / 2) (1 / 4112) 0 0) (1 / 2) (1 / 4112) Δb).det) 1
    rw [abs_one] at this; linarith
  have hb := cone_sheet_box h (F := 1) (S := 1) (χ₀ := 1) (κ₀ := 1) (B₀ := 1) (χ := fun _ => 1)
    (Q₁ := fun _ => 1) (Q₀ := fun _ => 1) one_pos zero_le_one one_pos (fun _ _ => by norm_num)
    (by rw [sqrt_Δb]; norm_num) (by rw [sqrt_Δb, δb]; norm_num)
    (by rw [δb]; linarith [norm_Δb_ge])
    (by rw [δb, ownA₁_curv, ownA₂_curv, ownB_curv]; norm_num) hs
    (by rw [ownA₁_curv, ownA₂_curv, ownB_curv]; exact bend_two _ hs)
    (by rw [ownA₁_curv, ownA₂_curv, ownB_curv]; exact bend_two _ (hsV ▸ by norm_num))
    (D₀ := 1 + X) hD' (by linarith) (by norm_num) (by norm_num) i j 2
  exact ⟨_, hb⟩

end MathlibExtTest.LaunchConeSheet3D
