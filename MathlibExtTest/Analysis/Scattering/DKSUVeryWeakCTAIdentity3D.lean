/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D

set_option autoImplicit false

/-! # Tests for `DKSUVeryWeakCTAIdentity3D`

Axiom guards for the main results, and an unfolding check of `IsVeryWeakCTASol`.
-/

open MeasureTheory
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.DKSUAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)
open MathlibExt.Analysis.Scattering.VeryWeakDivFormMollify3D
open MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.divAnisoOpND_cta_eq_divAC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divAnisoOpND_cta_eq_divAC

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.divA_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divA_congr

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.isVeryWeakSol_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isVeryWeakSol_congr

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.exists_ctaCut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_ctaCut

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.ctaW_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ctaW_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.exists_bound_ctaW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_ctaW

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.exists_bound_h1GradNormSqC_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_h1GradNormSqC_trace

/--
info: 'MathlibExt.Analysis.Scattering.DKSUVeryWeakCTAIdentity3D.cta_weak_dtn_veryWeak_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_weak_dtn_veryWeak_exact

/-- `IsVeryWeakCTASol` is the very weak form of `Δ_g u = q u`: `∫ u · div(A₀∇φ) = ∫ e^{2μ} q u φ`. -/
example (V : Set R3) (μ : R2 → ℝ) (q u : R3 → ℂ) (h : IsVeryWeakCTASol V μ q u)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφc : HasCompactSupport φ) (hφV : tsupport φ ⊆ V) :
    ∫ y, u y * (divA (ctaDiag μ) φ y : ℂ) =
      ∫ y, ((Real.exp (2 * μ (yz2 y)) : ℝ) : ℂ) * q y * u y * (φ y : ℂ) := by
  have := h φ hφ hφc hφV
  simp only [Pi.zero_apply, zero_mul, MeasureTheory.integral_zero, Finset.sum_const_zero,
    sub_zero, neg_mul, MeasureTheory.integral_neg, neg_neg] at this
  exact this
