/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D`
-/

open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open scoped ComplexInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.memLp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_mul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.mulOp_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_ae

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.inner_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.mulOp_mulOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_mulOp

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_sq_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_L2

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_mulOp_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulOp_sq

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.fmul_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_apply

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.inner_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fmul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.fmul_fmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_fmul

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_fmul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fmul_sq

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.inner_fmul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fmul_self

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.fmul_fmul_eq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fmul_fmul_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.integrable_norm_sq_L2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_sq_L2

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_fmul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fmul_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.trunc_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_pos

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.abs_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.abs_sqrt_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.abs_inv_sqrt_trunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inv_sqrt_trunc_le

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.measurable_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_trunc

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_inner_le_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_trunc

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.tendsto_integral_trunc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_integral_trunc

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_inner_le_halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.trunc_bound_of_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trunc_bound_of_weighted

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.measurable_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.sqrt_le_halfWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_le_halfWeight

/--
info: 'MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D.norm_inner_le_halfSobolev_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_le_halfSobolev_schwartz

/-! ### Controls -/

section Controls

variable {w : E3 → ℝ} {a : ℝ}

theorem abs_inv_w_le (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (ξ : E3) : |(w ξ)⁻¹| ≤ a⁻¹ := by
  rw [abs_of_pos (inv_pos.2 (ha.trans_le (hwa ξ)))]; exact inv_anti₀ ha (hwa ξ)

/-- Non-vacuity, and the constant `ε = 1` is sharp: `R = Λ⁻¹ = 𝓕⁻¹ w⁻¹ 𝓕` meets every hypothesis
of the headline with `ε = 1`, and for it `⟨R f, f⟩ = ∫ |𝓕 f|² / w` exactly. -/
example (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (f : Lp (α := E3) ℂ 2) :
    ‖⟪fmul hw.inv (abs_inv_w_le ha hwa) f, f⟫‖ ≤
        1 * ∫ ξ, ‖(Lp.fourierTransformₗᵢ E3 ℂ f : Lp (α := E3) ℂ 2) ξ‖ ^ 2 / w ξ ∧
      ⟪fmul hw.inv (abs_inv_w_le ha hwa) f, f⟫ =
        ((∫ ξ, ‖(Lp.fourierTransformₗᵢ E3 ℂ f : Lp (α := E3) ℂ 2) ξ‖ ^ 2 / w ξ : ℝ) : ℂ) := by
  refine ⟨norm_inner_le_halfSobolev hw ha hwa _ (inner_fmul _ _) zero_le_one
    (fun N haN u => ?_) f, ?_⟩
  · have hq : ∀ ξ, |min (w ξ) N * (w ξ)⁻¹| ≤ 1 := fun ξ => by
      have hw0 : 0 < w ξ := ha.trans_le (hwa ξ)
      rw [abs_of_nonneg (mul_nonneg (ha.le.trans (trunc_pos hwa haN ξ)) (inv_nonneg.2 hw0.le)),
        ← div_eq_mul_inv, div_le_one hw0]
      exact min_le_left _ _
    rw [fmul_fmul _ _ _ _ u ((measurable_trunc hw).mul hw.inv) hq (fun _ => rfl)]
    exact norm_fmul_le _ _ u
  · rw [inner_fmul_self]
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [div_eq_inv_mul, Pi.inv_apply])

/-- Discriminating control: the weight hypothesis `a ≤ w` with `a > 0` fails for the weight `0`. -/
example : ¬ ∃ a : ℝ, 0 < a ∧ ∀ ξ : E3, a ≤ (fun _ : E3 => (0 : ℝ)) ξ := by
  rintro ⟨a, ha, h⟩; have := h 0; simp at this; linarith

/-- The frozen weight equals `√λ` at `ξ = 0` (so the bound `√λ ≤ w` is attained). -/
example (lam : ℝ) : halfWeight lam 0 = √lam := by
  simp [halfWeight]

end Controls
