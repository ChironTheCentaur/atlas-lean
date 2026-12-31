/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D`
-/

open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open LineDeriv
open scoped SchwartzMap ComplexConjugate

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.shift_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shift_continuous

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.integrable_genOp_prod'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_genOp_prod'

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.integrable_genOp'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_genOp'

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.fourier_genOp'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_genOp'

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.integral_conj_mul_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_conj_mul_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.integrable_W_sq_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_W_sq_shift

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.norm_integral_coefOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_coefOp_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.lineDeriv_smulLeft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineDeriv_smulLeft

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.sqrt_integral_smulLeft_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_integral_smulLeft_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.integrable_conj_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_conj_mul

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.continuous_phiWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.continuous_phiWeight

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.abs_phiWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.abs_phiWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.integrable_phiWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.integrable_phiWeight

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.integral_st_phi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.integral_st_phi

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.genSymbol_phi_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.genSymbol_phi_eq

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.norm_genSymbol_phi_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.norm_genSymbol_phi_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.symbol_gain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.symbol_gain

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.norm_integral_lineDeriv_genOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.norm_integral_lineDeriv_genOp_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.integral_weight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.integral_weight_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.coefOp_gradAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.coefOp_gradAmp

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.continuous_gradAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.continuous_gradAmp

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.weak_lineDeriv_factOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.weak_lineDeriv_factOp_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.genOp_phi_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.genOp_phi_symm

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.factOp_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.factOp_adjoint

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.weak_lineDeriv_factAdj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.weak_lineDeriv_factAdj_le

/--
info: 'MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D.AnisoAdm.norm_integral_factOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms AnisoAdm.norm_integral_factOp_le

/-! ### Controls -/

/-- Non-vacuity, signed factor: `φ(θ, s) = cos θ` with the constant coefficient `c ≡ 1`
satisfies every hypothesis of the headline, with `C₁ = 0` (so only the Plancherel term is left). -/
example {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (u ψ : 𝓢(E3, ℂ)) (v : E3) :
    ‖∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) *
        factOp lam κ χ A {()} (fun _ _ => 1) (fun _ θ _ => Real.cos θ) (u : E3 → ℂ) x‖ ≤
      (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ _k ∈ ({()} : Finset Unit), 1 +
        0 * (3 * π ^ 2 / √(lam * κm))) * ‖v‖ *
        (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
  refine AnisoAdm.weak_lineDeriv_factOp_le h {()} (by fun_prop)
    (fun _ θ _ => Real.abs_cos_le_one θ) (fun _ => by fun_prop) (fun _ _ => by simp)
    (B' := fun _ => 0) (fun _ _ w => by simp) v le_rfl (fun x p => by simp [gradAmp])
    A ha₀ hA u ψ

/-- Non-vacuity of the gradient half: the non-constant coefficient `c(x) = sin ⟨w, x⟩` with
`φ ≡ 1` satisfies every hypothesis, with `B = 1` and `B' = C₁ = ‖w‖`. -/
example {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (w : E3) (u ψ : 𝓢(E3, ℂ)) (v : E3) :
    ‖∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) *
        factOp lam κ χ A {()} (fun _ x => Real.sin (inner ℝ w x)) (fun _ _ _ => 1)
          (u : E3 → ℂ) x‖ ≤
      (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ _k ∈ ({()} : Finset Unit), 1 +
        ‖w‖ * (3 * π ^ 2 / √(lam * κm))) * ‖v‖ *
        (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
  have hd : ∀ x v : E3, fderiv ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x v =
      Real.cos (inner ℝ w x) * inner ℝ w v := fun x v => by
    have h := ((innerSL ℝ w).hasFDerivAt (x := x)).sin
    simp only [innerSL_apply_apply] at h
    rw [h.fderiv]
    simp
  have hb : ∀ x v : E3, |fderiv ℝ (fun x : E3 => Real.sin (inner ℝ w x)) x v| ≤ ‖w‖ * ‖v‖ :=
    fun x v => by
      rw [hd, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (abs_real_inner_le_norm w v)
  refine AnisoAdm.weak_lineDeriv_factOp_le h {()} (by fun_prop)
    (fun _ _ _ => by simp) (fun _ => by fun_prop) (fun _ x => Real.abs_sin_le_one _)
    (B' := fun _ => ‖w‖) (fun _ x v => hb x v) v (norm_nonneg w)
    (fun x p => by simpa [gradAmp] using hb x v) A ha₀ hA u ψ

/-- Re-summation is genuinely weaker: with `c₁ = c`, `c₂ = -c` and equal factors, the re-summed
gradient amplitude vanishes identically while each `∇c_k` is as large as `∇c`. -/
example (c : E3 → ℝ) (v x : E3) (p : ℝ × ℝ × ℝ) :
    gradAmp ({true, false} : Finset Bool) (fun k => if k then c else -c) (fun _ _ _ => 1) v x p
      = 0 := by
  simp [gradAmp, fderiv_neg]

/-- Discriminating control: a factor with `|φ| = 2` violates the hypothesis `|φ| ≤ 1`. -/
example : ¬ (∀ θ s : ℝ, |(fun _ _ : ℝ => (2 : ℝ)) θ s| ≤ 1) := by
  intro h; have := h 0 0; norm_num at this
