/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D`
-/

open MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open LineDeriv
open scoped SchwartzMap ComplexConjugate ComplexInnerProductSpace FourierTransform

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.symRe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms symRe

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.wNorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms wNorm

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.continuous_genPhase_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_genPhase_left

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.continuous_genSymbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_genSymbol

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.measurable_symRe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_symRe

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.abs_symRe_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_symRe_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.lineL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.fourier_toLp_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_toLp_ae

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_lineL2_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_lineL2_fourier

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_lineL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_lineL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_half_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_half_symm

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_half_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_half_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.TL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms TL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.TadjL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms TadjL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.RL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms RL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_TL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_TL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_TadjL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_TadjL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_RL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_RL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_TL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_TL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_TadjL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_TadjL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_RL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_RL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_TL2_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_TL2_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_TadjL2_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_TadjL2_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_toLp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_toLp_eq

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.weakConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakConst

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.weakConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.genSymbol_phi_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms genSymbol_phi_real

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.factL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.factAdjL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factAdjL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.factSymL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms factSymL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_factL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_factAdjL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factAdjL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.weak_factSymL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factSymL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.inner_factSymL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_factSymL2

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_factSymL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_factSymL2_le

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.weak_factSymL2_ej' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weak_factSymL2_ej

/--
info: 'MathlibExt.Analysis.Scattering.FactorizedOpL2Wiring3D.norm_inner_factSymL2_le_halfSobolev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inner_factSymL2_le_halfSobolev

/-! ### Controls -/

/-- The anisotropic hypotheses hold for a genuinely non-constant `κ(θ) = 2 + cos θ` (the witness
of the base module's twin), so `AnisoAdm` below is not vacuous. -/
theorem anisoAdm_witness :
    AnisoAdm 1 1 3 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 3) (by norm_num)) :=
  anisoAdm_gaussCutoff one_pos (by fun_prop) one_pos
    (fun θ => by linarith [Real.neg_one_le_cos θ]) (fun θ => by linarith [Real.cos_le_one θ])
    (by norm_num)

/-- Non-vacuity of the headline: with the witness above, the non-constant coefficient
`c(x) = sin ⟨w, x⟩` and `φ ≡ 1`, every hypothesis is met, with `B = 1` and `B' = C₁ = ‖w‖`. -/
example (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (w : E3) (f : 𝓢(E3, ℂ)) :
    ‖⟪factSymL2 {()} anisoAdm_witness (φ := fun _ _ _ => 1) (by fun_prop) (fun _ _ _ => by simp)
        (c := fun _ x => Real.sin (inner ℝ w x)) (fun _ => by fun_prop)
        (B := fun _ => 1) (fun _ x => Real.abs_sin_le_one _) A (f.toLp 2), f.toLp 2⟫‖ ≤
      √(1 * (∑ k ∈ ({()} : Finset Unit), 1 *
            wNorm (phiWeight 1 (fun θ => 2 + Real.cos θ) (gaussCutoff (S := 3) (by norm_num))
              ((fun _ _ _ => 1) k))) ^ 2 +
          3 * weakConst 1 1 3 a₀ ‖w‖ {()} (fun _ => 1) ^ 2 / 4) *
        ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight 1 ξ := by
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
  exact norm_inner_factSymL2_le_halfSobolev {()} anisoAdm_witness _ _ _ _ A
    (B' := fun _ => ‖w‖) (fun _ x v => hb x v) (norm_nonneg w)
    (fun v x p => by simpa [gradAmp] using hb x v) ha₀ hA f

/-- Discriminating control: `weakConst_nonneg` needs `0 ≤ C₁`; with `C₁ = -1` and `B = 0` the
weak constant is negative. -/
example : weakConst 1 1 1 1 (-1) ({()} : Finset Unit) (fun _ => 0) < 0 := by
  unfold weakConst
  have : 0 < 3 * π ^ 2 / √(1 * 1) := by positivity
  simp only [mul_zero, Finset.sum_const_zero] at *
  linarith
