/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D

/-!
# The Step 0 form against one realised remainder (Theorem A, MS6c-2a, step 2a)

For a Schwartz `u` in the first slot, `ψ ↦ ∫ stepZero(u, ∇u, Φψ, DΦψ)` is continuous on
`Ẋ^{1/2}_{−ζ}` for every realisation `Φ` (`pair_stepZero_left`): after cutting `u` off near the
coefficients' support, the Step 0 integrand is the difference of the two transposed conjugate
integrands, plus a `ζ·H` term (`stepZeroIntegrand_eq_magConj`). So every bounded `B` that extends
the Step 0 form on Schwartz pairs satisfies `B(ιu, ψ) = ∫ stepZero(u, ∇u, Φψ, DΦψ)`
(`stepZero_identity_left`), by density, as `magP_identity`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D

open MeasureTheory Filter LineDeriv
open scoped SchwartzMap ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D

variable {P₁ P₂ : MagPot} {R₀ τ : ℝ}

/-- `s(χ, f) = c_{P₁.negA}(f, χ) − c_{P₂.negA}(f, χ) − 2i ∑ⱼ ζⱼ Hⱼ χ f`, `H = A₁ − A₂`. -/
theorem stepZeroIntegrand_eq_magConj (G : HabFrame) (P₁ P₂ : MagPot) (χ f : R3 → ℂ)
    (Df : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) f Df x =
      magConjIntegrand τ G P₁.negA f Df χ (fun j => pd j χ) x -
        magConjIntegrand τ G P₂.negA f Df χ (fun j => pd j χ) x -
        ∑ j, 2 * Complex.I * habZeta τ G j * ((P₁.A j x : ℂ) - P₂.A j x) * χ x * f x := by
  simp only [stepZeroIntegrand, magConjIntegrand, MagPot.negA, Fin.sum_univ_three,
    Complex.ofReal_neg]
  ring

variable {G : HabFrame} {Φ : HabXDotSp τ G → R3 → ℂ} {DΦ : R3 → HabXDotSp τ G → R3 → ℂ}

/-- For a test `χ` in the first slot, `ψ ↦ ∫ s(χ, Φψ)` is continuous, with integrable
integrands. -/
theorem pair_stepZero_test (hR : HabRealise6 τ G Φ DΦ) (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) {χ : R3 → ℂ} (hχ : IsTest χ) :
    (Continuous fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) ∧
    ∀ ψ, Integrable fun x => stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x := by
  have C1 := pair_magConj (τ := τ) (F := G) hR (magCoeff_negA hP₁) hχ
  have C2 := pair_magConj (τ := τ) (F := G) hR (magCoeff_negA hP₂) hχ
  set k : R3 → ℂ := fun x =>
    ∑ j, 2 * Complex.I * habZeta τ G j * ((P₁.A j x : ℂ) - P₂.A j x) * χ x with hk
  have hkm : MemLp k (6 / 5) volume := by
    have := memLp_finsetSum (μ := volume) (p := 6 / 5) Finset.univ
      (f := fun j x => (2 * Complex.I * habZeta τ G j) * ((P₁.A j x : ℂ) - P₂.A j x) * χ x)
      fun j _ => memLp_mul_cont ((((hP₁.memLp_A six_fifths_le_three j).sub
        (hP₂.memLp_A six_fifths_le_three j)).const_mul (2 * Complex.I * habZeta τ G j)))
        hχ.1.continuous hχ.2
    refine this.ae_eq (Eventually.of_forall fun x => ?_)
    simp only [hk]
  have hks : HasCompactSupport k := by
    refine HasCompactSupport.intro hχ.2.isCompact fun x hx => ?_
    have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
    simp [hk, h0]
  have C3 := pair_65 hR hkm hks
  have hpt : ∀ ψ, (fun x => stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) = fun x =>
      magConjIntegrand τ G P₁.negA (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x -
        magConjIntegrand τ G P₂.negA (Φ ψ) (fun j => DΦ (unitE j) ψ) χ (fun j => pd j χ) x -
        k x * Φ ψ x := fun ψ => by
    funext x
    rw [stepZeroIntegrand_eq_magConj G, hk, Finset.sum_mul]
  have hint : ∀ ψ, Integrable fun x => stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x := fun ψ => by
    rw [hpt ψ]; exact ((C1.2 ψ).sub (C2.2 ψ)).sub (C3.2 ψ)
  refine ⟨?_, hint⟩
  have he : (fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ χ (fun j => pd j χ) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) = fun ψ =>
      (∫ x, magConjIntegrand τ G P₁.negA (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
        (fun j => pd j χ) x) -
      (∫ x, magConjIntegrand τ G P₂.negA (Φ ψ) (fun j => DΦ (unitE j) ψ) χ
        (fun j => pd j χ) x) - ∫ x, k x * Φ ψ x := by
    funext ψ
    have e1 := integral_sub ((C1.2 ψ).sub (C2.2 ψ)) (C3.2 ψ)
    simp only [Pi.sub_apply] at e1
    rw [hpt ψ, e1, integral_sub (C1.2 ψ) (C2.2 ψ)]
  rw [he]
  exact (C1.1.sub C2.1).sub C3.1

/-- A compactly supported Schwartz cut-off equal to `1` on `ball 0 (max R 0 + 1)`. -/
theorem exists_schwartz_test_one (R : ℝ) :
    ∃ φ : 𝓢(R3, ℂ), HasCompactSupport (⇑φ) ∧
      ∀ x ∈ Metric.ball (0 : R3) (max R 0 + 1), φ x = 1 := by
  set R' := max R 0 + 1
  have hR'0 : 0 < R' := by positivity
  let b : ContDiffBump (0 : R3) := ⟨R', R' + 1, hR'0, by linarith⟩
  set f : R3 → ℂ := fun x => ((b x : ℝ) : ℂ) with hf
  have hfc : HasCompactSupport f := b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hfd : ContDiff ℝ (↑(⊤ : ℕ∞)) f := Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hfc.toSchwartzMap hfd, hfc, fun x hx => ?_⟩
  change f x = 1
  simp only [hf]
  rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx), Complex.ofReal_one]

/-- **Cutting off the first slot.** If `φ = 1` on `ball 0 (max R₀ 0 + 1)`, the Step 0 integrand
does not see the difference between `u` and `φu`. -/
theorem stepZeroIntegrand_cut (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀) {φ : 𝓢(R3, ℂ)}
    (hφ : ∀ x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1), φ x = 1) (u : 𝓢(R3, ℂ)) (f : R3 → ℂ)
    (Df : Fin 3 → R3 → ℂ) (x : R3) :
    stepZeroIntegrand P₁ P₂ u (sGrad u) f Df x =
      stepZeroIntegrand P₁ P₂ (schwartzMul φ u) (fun j => pd j (schwartzMul φ u)) f Df x := by
  by_cases hx : x ∈ Metric.ball (0 : R3) (max R₀ 0 + 1)
  · have hev : (u : R3 → ℂ) =ᶠ[nhds x] schwartzMul φ u :=
      eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy => by
        rw [schwartzMul_apply, hφ y hy, one_mul]
    have hd : ∀ j, (∂_{unitE j} u : 𝓢(R3, ℂ)) x =
        (∂_{unitE j} (schwartzMul φ u) : 𝓢(R3, ℂ)) x := fun j => by
      rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
        hev.fderiv_eq]
    simp only [stepZeroIntegrand, sGrad, pd_schwartz, ← hd, ← hev.eq_of_nhds]
  · have hout : R₀ < ‖x‖ := by
      simp only [Metric.mem_ball, dist_zero_right, not_lt] at hx
      linarith [le_max_left R₀ 0]
    simp only [stepZeroIntegrand, hP₁.A0 _ x hout, hP₁.g00 x hout, hP₁.gj0 _ x hout,
      hP₂.A0 _ x hout, hP₂.g00 x hout, hP₂.gj0 _ x hout, Complex.ofReal_zero, mul_zero,
      zero_mul, zero_pow two_ne_zero, Finset.sum_const_zero, add_zero, sub_self]

/-- **MS6c-2a, step 2a: pairing.** For Schwartz `u`, `ψ ↦ ∫ s(u, Φψ)` is continuous, with
integrable integrands. -/
theorem pair_stepZero_left (hR : HabRealise6 τ G Φ DΦ) (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (u : 𝓢(R3, ℂ)) :
    (Continuous fun ψ => ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) ∧
    ∀ ψ, Integrable fun x => stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x := by
  obtain ⟨φ, hφc, hφ⟩ := exists_schwartz_test_one R₀
  have hχ : IsTest (⇑(schwartzMul φ u)) := by
    refine ⟨(schwartzMul φ u).smooth ⊤, ?_⟩
    have : (⇑(schwartzMul φ u)) = fun x => φ x * u x := funext (schwartzMul_apply φ u)
    rw [this]; exact hφc.mul_right
  have h := pair_stepZero_test (τ := τ) hR hP₁ hP₂ hχ
  have he : ∀ ψ, (fun x => stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ)
      (fun j => DΦ (unitE j) ψ) x) = fun x => stepZeroIntegrand P₁ P₂ (schwartzMul φ u)
      (fun j => pd j (schwartzMul φ u)) (Φ ψ) (fun j => DΦ (unitE j) ψ) x := fun ψ =>
    funext fun x => stepZeroIntegrand_cut hP₁ hP₂ hφ u _ _ x
  simp only [he]
  exact h

/-- **MS6c-2a, step 2a: identity.** Every bounded `B` on `Ẋ_ζ × Ẋ_{−ζ}` extending the Step 0
form on Schwartz pairs satisfies `B(ιu, ψ) = ∫ s(u, ∇u, Φψ, DΦψ)` for Schwartz `u` and every
realisation `Φ` on `Ẋ_{−ζ}`. -/
theorem stepZero_identity_left {F : HabFrame} {Φ : HabXDotSp τ F.neg → R3 → ℂ}
    {DΦ : R3 → HabXDotSp τ F.neg → R3 → ℂ} (hR : HabRealise6 τ F.neg Φ DΦ)
    (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀)
    {B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ}
    (hB : ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) v (sGrad v) x)
    (u : 𝓢(R3, ℂ)) (ψ : HabXDotSp τ F.neg) :
    B (habEmbedDot τ F u) ψ =
      ∫ x, stepZeroIntegrand P₁ P₂ u (sGrad u) (Φ ψ) (fun j => DΦ (unitE j) ψ) x := by
  have PC := pair_stepZero_left hR hP₁ hP₂ u
  have := (denseRange_habEmbedDot τ F.neg).equalizer (B (habEmbedDot τ F u)).continuous PC.1
    (funext fun v => ?_)
  · exact congrFun this ψ
  simp only [Function.comp_apply]
  rw [hB]
  refine integral_congr_ae ?_
  filter_upwards [hR.1 v, hR.2.1 (unitE 0) v, hR.2.1 (unitE 1) v, hR.2.1 (unitE 2) v]
    with x h0 h1 h2 h3
  simp only [stepZeroIntegrand, Fin.sum_univ_three, h0, h1, h2, h3, sGrad]

end MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroIdent3D
