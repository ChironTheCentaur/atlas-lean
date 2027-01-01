/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchConeFactors3D
import MathlibExt.Analysis.Scattering.LaunchConeGauss3D
import MathlibExt.Analysis.Scattering.LaunchJointCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchConeFactors3D`

Non-vacuity: both lemmas at the launch phase `curvPsi 1`, `a = 1/2`, `t = 1/4112`, `Z = 0`,
`Δ = (4, 1/4, 0)` of the `LaunchConeSheet3D` twin, where the true launch is off its axis
(`s(U) ≥ 1/8`), with `Lu` the bound of `norm_jUv'_le`. Also `hsmall_of_Kmax` at numbers.
-/

namespace MathlibExtTest.LaunchConeFactors3D

open MathlibExt.Analysis.Scattering.LaunchConeFactors3D
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenPsi boxMapA)
open MathlibExt.Analysis.Scattering.LaunchCoordCompare3D (frozen_cylS abs_cylS_sub_le)
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (cylS)
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp)
open MathlibExt.Analysis.Scattering.LaunchJointCurved3D (curv_diag)
open MathlibExt.Analysis.Scattering.LaunchCoordJoint3D (jUv jVv)
open MathlibExt.Analysis.Scattering.LaunchConeCoord3D (norm_jUv'_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cone_dir_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_dir_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cone_bend_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_bend_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cut_weight_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cut_weight_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cone_tensor_box'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_tensor_box

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cone_weight_box'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_weight_box

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeFactors3D.cone_weight_deriv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cone_weight_deriv

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeGauss3D.hsmall_of_Kmax'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.LaunchConeGauss3D.hsmall_of_Kmax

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

theorem δb : (1 / 4112 : ℝ) * (2 * 16 * ‖Δb‖ ^ 2 + 0 / (2 * (1 / 2)) * ‖Δb‖ ^ 3) = 1 / 8 := by
  rw [norm_Δb_sq]; norm_num

theorem hB : MathlibExt.Analysis.Scattering.LaunchBoxFeed3D.BoxHyp (curvPsi 1)
    (boxMapA (1 / 2) (1 / 4112) 0 (0 : E3)) Δb (1 / 2) (1 / 4112) 16 0 := by
  have h := curved_boxHyp 1 (boxMapA (1 / 2) (1 / 4112) 0 (0 : E3)) Δb
    (a := 1 / 2) (t := 1 / 4112) (by norm_num) (by norm_num) (by norm_num)
  rwa [abs_one, mul_one] at h

theorem hs : 0 < cylS (jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)) := by
  have hδ := hB.hδ
  rw [δb] at hδ
  have hsV : cylS (jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)) = 1 / 4 := by
    change cylS (frozenPsi _ _ _ 0 Δb) = _
    rw [frozen_cylS, sqrt_Δb]
  have h1 := abs_cylS_sub_le (jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb))
    (jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb))
  rw [hsV] at h1
  have h2 : ‖jUv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb) -
      jVv (curvPsi 1) 0 (1 / 2) (1 / 4112) ((0 : E3), Δb)‖ ≤ 1 / 8 := hδ
  linarith [(abs_le.1 h1).1]

/-- `cone_dir_deriv` at the launch phase, `i = 1`. -/
example := cone_dir_deriv hB (norm_jUv'_le hB (curv_diag 1 _).1 (curv_diag 1 _).2) hs 1
  (by decide)

/-- `cone_bend_deriv` at the launch phase. -/
example := cone_bend_deriv hB (norm_jUv'_le hB (curv_diag 1 _).1 (curv_diag 1 _).2) hs

/-- `hsmall_of_Kmax`: `1/100 ≤ 1/(8·4)` from `K = 4 ≤ K_max = 8`, `1/100 ≤ 1/64`. -/
example : (1 / 100 : ℝ) ≤ 1 / (8 * 4) :=
  MathlibExt.Analysis.Scattering.LaunchConeGauss3D.hsmall_of_Kmax (Kmax := 8) zero_le_one
    (by norm_num) (by norm_num) (by norm_num)

/-- `cone_weight_deriv` on `ℝ` at `p = 0`: `κ ≡ 1`, `λ = id`, `s ≡ 1`, `χ ≡ 1`, `m = 1`. -/
example := cone_weight_deriv (X := ℝ) (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1)
  zero_le_one zero_le_one continuous_const (fun _ _ => by norm_num)
  (hasFDerivAt_const (1 : ℝ) (0 : ℝ)) (hasFDerivAt_id (0 : ℝ)) (hasFDerivAt_const (1 : ℝ) (0 : ℝ))
  (Bκ := 1) (Lκ := 0) (Bl := 0) (Ll := 1) (Br := 1) (Lr := 0) (m := 1)
  (by simp) (by simp) (by simp) (ContinuousLinearMap.norm_id_le) (by simp) (by simp) one_pos
  (by simp)

open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (ownA₁_curv ownA₂_curv ownB_curv)
open MathlibExt.Analysis.Scattering.ScatteringTensorSymbol3D (bendForm)

/-- On a unit direction the bend `2, 2, 0` is `2`. -/
theorem bend_two (u : E3) (hs : 0 < cylS u) :
    (1 : ℝ) ≤ bendForm (1 / (1 / 2)) (1 / (1 / 2)) 0 (u 1 / cylS u) (u 2 / cylS u) := by
  have h2 : cylS u ^ 2 = u 1 ^ 2 + u 2 ^ 2 := Real.sq_sqrt (by positivity)
  unfold bendForm
  rw [div_pow, div_pow]
  have : 1 / (1 / 2) * (u 1 ^ 2 / cylS u ^ 2) + 2 * 0 * (u 1 / cylS u) * (u 2 / cylS u) +
      1 / (1 / 2) * (u 2 ^ 2 / cylS u ^ 2) = 2 * ((u 1 ^ 2 + u 2 ^ 2) / cylS u ^ 2) := by ring
  rw [this, ← h2, div_self (by positivity)]; norm_num

/-- `cone_weight_box` at the launch phase, floor `m = 1` (the bend is `2` on unit directions). -/
example := cone_weight_box hB (norm_jUv'_le hB (curv_diag 1 _).1 (curv_diag 1 _).2) hs
  (F := 1) (S := 1) (χ₀ := 1) (χ := fun _ => 1) (m := 1) zero_le_one zero_le_one
  continuous_const (fun _ _ => by norm_num) one_pos
  (by rw [ownA₁_curv, ownA₂_curv, ownB_curv]; exact (bend_two _ hs).trans (le_abs_self _))

/-- `cone_tensor_box` at the launch phase, every tensor component. -/
example (i : Fin 6) :=
  cone_tensor_box hB (norm_jUv'_le hB (curv_diag 1 _).1 (curv_diag 1 _).2) hs i

/-- `cut_weight_deriv` on `ℝ` at `0`: `W ≡ 1`, `λ = id`, `ψ = cos` (`|cos 0| = 1`, `cos′ 0 = 0`). -/
example := cut_weight_deriv (X := ℝ) (W := fun _ => 1) (l := id) (p := 0) (ψc := Real.cos)
  (G := 1) (LW := 0) (Dψ := 0) (Ll := 1) (hasFDerivAt_const (1 : ℝ) (0 : ℝ))
  (hasFDerivAt_id (0 : ℝ)) (by simpa using Real.hasDerivAt_cos 0) (by simp) (by simp)
  (by simp) (by simp) ContinuousLinearMap.norm_id_le

end MathlibExtTest.LaunchConeFactors3D
