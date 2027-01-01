/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D
public import MathlibExt.Analysis.Scattering.DiagonalVanishingKernelL2ToH1_3D

/-!
# Factorised variable-coefficient line operators: `L² → H¹` in `ℝ³` (BR-11b-B, rung B-1)

Rung B-1 of BR-11b piece B. For the anisotropic line family of BR-9b-1
(`K f(z) = ∫ W₀(p) f(z + t D(θ,s))`, `W₀ = χ(s) e^{-λκ(θ)t²}`, `p = (θ,(s,t))`) we take a finite
family of signed angular factors `φ_k(θ,s)` with `|φ_k| ≤ 1` and coefficients `c_k(x)`, and study
the factorised operator
`T u(x) = Σ_k c_k(x) · K_{φ_k} u(x)`, `K_{φ_k} f(z) = ∫ φ_k(θ,s) W₀(p) f(z + t D(θ,s))`.
This is the form a variable amplitude `b(x,θ,s)` takes after expanding it in the angular variables;
the expansion itself is not done here.

* `genSymbol_phi_eq`, `norm_genSymbol_phi_le`: the multiplier of `K_φ` is real and
  `|σ_φ(ξ)| ≤ σ(ξ)` (the positive symbol of BR-9b-1); `symbol_gain`: `2π|ξ| σ(ξ) ≤ M₁`,
  `M₁ = 6π²/√(κ_min m/K)`, `m = min K (min 1 a₀)`;
* `integral_conj_mul_eq_fourier`: Parseval `∫ conj g · ψ = ∫ conj ĝ · ψ̂` for integrable `g`
  and Schwartz `ψ` (so no `L²` theory of `K f` is needed);
* `norm_integral_lineDeriv_genOp_le` (Plancherel term): `|⟨∂ᵥψ, K_φ f⟩| ≤ M₁ ‖v‖ ‖f‖₂ ‖ψ‖₂`;
* `norm_integral_coefOp_le` (Minkowski term): an operator with amplitude `a(x,p)`, `|a| ≤ C`,
  satisfies `|⟨φ, A u⟩| ≤ C ‖W‖_{L¹} ‖u‖₂ ‖φ‖₂`; `integral_weight_le`: `‖W₀‖_{L¹} ≤ 3π²/√(λκ_min)`;
* `weak_lineDeriv_factOp_le` (headline): for Schwartz `u, ψ`,
  `|⟨∂ᵥψ, T u⟩| ≤ (M₁ Σ_k sup|c_k| + C₁ · 3π²/√(λκ_min)) ‖v‖ ‖u‖₂ ‖ψ‖₂`
  where `|Σ_k ∂ᵥc_k(x) φ_k(θ,s)| ≤ C₁ ‖v‖` is the RE-SUMMED gradient bound (product rule
  `c_k ∂ᵥψ = ∂ᵥ(c_k ψ) - (∂ᵥc_k) ψ`; the gradient terms are summed inside the line integral
  before taking norms, because `Σ_k sup|∇c_k|` diverges for the `C^{1,1}` amplitudes of the
  application);
* `genOp_phi_symm`, `factOp_adjoint`, `weak_lineDeriv_factAdj_le`: each `K_φ` is symmetric, the
  formal adjoint is `T* w = Σ_k K_{φ_k}(c_k w)`, and it obeys the same bound with no gradient
  term;
* `norm_integral_factOp_le`: `T` is bounded on `L²`,
  `|⟨w, T u⟩| ≤ Σ_k sup|c_k| · 3π²/√(λκ_min) ‖u‖₂ ‖w‖₂` (what the density extension needs).

The Minkowski constant `3π²/√(λκ_min)` grows like `λ^{-1/2}`, so the bound is uniform only for
`λ` bounded below; `3π²` is not sharp (`2π²` would do), which is harmless here.

## Scope

Rung B-1 only: finite sums, Schwartz `u, ψ` (an a-priori estimate, so `T` extends to `L² → H¹`
by density, which is not done here), coefficients with temperate growth and bounded gradients
(the per-`k` gradient bounds are used only for integrability and do not enter the constant).
NOT done: the angular expansion of the real `C^{1,1}` amplitude and the convergence of the
resulting series (B-2; the open check found `Σ sup|c_k| = O(√L)` but `Σ sup|∇c_k|` divergent,
which is why the gradient bound is taken re-summed); infinite sums and the `L²` extension (B-3);
the identification with the curved-minus-frozen remainder of BR-11b (B-4), including the passage
from the secant-slope cut-off `χ(s)` of the frozen family to launch slopes (see #1541). Like
piece A (#1539), this is a standalone estimate: nothing here connects it to the cap of BR-11c
(see #1538).
Mathematics classical (Plancherel, Minkowski, product rule). No novelty is claimed; other formal
libraries were not searched for this estimate.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D

open MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D
open MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MeasureTheory Real
open LineDeriv
open scoped SchwartzMap FourierTransform ComplexConjugate

variable {W : ℝ × ℝ × ℝ → ℝ} {D : ℝ → ℝ → E3}

/-- The shifted base point `x + t D(θ,s)` depends continuously on `(x, p)`. -/
theorem shift_continuous (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2) :
    Continuous fun q : E3 × (ℝ × ℝ × ℝ) => q.1 + q.2.2.2 • D q.2.1 q.2.2.1 := by
  have hd : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => D q.2.1 q.2.2.1 :=
    hDc.comp (by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => (q.2.1, q.2.2.1))
  fun_prop

/-- Signed-weight version of `integrable_genOp_prod`. -/
theorem integrable_genOp_prod' (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))
      (volume.prod paramMeasure) := by
  have hmeas : AEStronglyMeasurable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      (W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)) (volume.prod paramMeasure) :=
    ((Complex.continuous_ofReal.comp (hWc.comp continuous_snd)).mul
      (f.continuous.comp (shift_continuous hDc))).aestronglyMeasurable
  rw [integrable_prod_iff' hmeas]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · simp only
    exact (f.integrable.comp_add_right (p.2.2 • D p.1 p.2.1)).const_mul _
  · have he : ∀ p : ℝ × ℝ × ℝ, ∫ z, ‖(W p : ℂ) * f (z + p.2.2 • D p.1 p.2.1)‖ =
        ‖W p‖ * ∫ z, ‖f z‖ := by
      intro p
      simp_rw [norm_mul, Complex.norm_real]
      rw [MeasureTheory.integral_const_mul,
        integral_add_right_eq_self (fun z => ‖f z‖) (p.2.2 • D p.1 p.2.1)]
    simp_rw [he]
    exact hWi.norm.mul_const _

theorem integrable_genOp' (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) : Integrable (genOp W D (f : E3 → ℂ)) :=
  (integrable_genOp_prod' hWc hWi hDc f).integral_prod_left

/-- Signed-weight version of `fourier_genOp`. -/
theorem fourier_genOp' (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (f : 𝓢(E3, ℂ)) (ξ : E3) :
    𝓕 (genOp W D (f : E3 → ℂ)) ξ = genSymbol W D ξ * 𝓕 (f : E3 → ℂ) ξ := by
  have hint := integrable_genOp_prod' hWc hWi hDc f
  have hint' : Integrable (fun q : E3 × (ℝ × ℝ × ℝ) =>
      Complex.exp (↑(-2 * π * inner ℝ q.1 ξ) * Complex.I) *
        ((W q.2 : ℂ) * f (q.1 + q.2.2.2 • D q.2.1 q.2.2.1))) (volume.prod paramMeasure) := by
    refine hint.norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((by fun_prop : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
        Complex.exp (↑(-2 * π * inner ℝ q.1 ξ) * Complex.I)).aestronglyMeasurable).mul
        hint.aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  set F : ℂ := ∫ z, Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I) * f z with hF
  rw [Real.fourier_eq', Real.fourier_eq']
  simp only [smul_eq_mul]
  rw [← hF]
  unfold genOp genSymbol
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap hint', ← MeasureTheory.integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only
  have hsub := integral_add_right_eq_self (μ := (volume : Measure E3))
    (fun z => Complex.exp (↑(-2 * π * inner ℝ (z - p.2.2 • D p.1 p.2.1) ξ) * Complex.I) *
      ((W p : ℂ) * f z)) (p.2.2 • D p.1 p.2.1)
  simp only [add_sub_cancel_right] at hsub
  rw [hsub, hF, ← MeasureTheory.integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [genPhase, inner_sub_left, real_inner_smul_left]
  rw [show (W p : ℂ) * Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (D p.1 p.2.1) ξ)) *
      (Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I) * f z) =
      (Complex.exp (2 * π * Complex.I * (p.2.2 * inner ℝ (D p.1 p.2.1) ξ)) *
      Complex.exp (↑(-2 * π * inner ℝ z ξ) * Complex.I)) * ((W p : ℂ) * f z) by ring,
    ← Complex.exp_add]
  congr 2
  push_cast; ring

/-- **Parseval against a Schwartz function** for an integrable `g`:
`∫ conj (g x) ψ x = ∫ conj (𝓕 g ξ) 𝓕 ψ ξ`. -/
theorem integral_conj_mul_eq_fourier {g : E3 → ℂ} (hg : Integrable g) (ψ : 𝓢(E3, ℂ)) :
    ∫ x, conj (g x) * ψ x = ∫ ξ, conj (𝓕 g ξ) * 𝓕 (ψ : E3 → ℂ) ξ := by
  have h := VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip (innerSL ℂ (E := ℂ))
    (L := innerₗ E3) Real.continuous_fourierChar continuous_inner hg
    ((𝓕 ψ).integrable (μ := volume))
  have e1 : ∀ x, VectorFourier.fourierIntegral 𝐞 volume (-innerₗ E3) (⇑(𝓕 ψ : 𝓢(E3, ℂ))) x =
      ψ x := by
    intro x
    change 𝓕⁻ (⇑(𝓕 ψ : 𝓢(E3, ℂ))) x = ψ x
    rw [← SchwartzMap.fourierInv_coe,
      FourierPair.fourierInv_fourier_eq (E := 𝓢(E3, ℂ)) (F := 𝓢(E3, ℂ)) ψ]
  simp only [flip_innerₗ] at h
  simp only [e1] at h
  have e2 : ∀ a b : ℂ, innerSL ℂ a b = conj a * b := fun a b => by
    simp [innerSL_apply_apply, mul_comm]
  simp only [e2] at h
  exact h.symm

/-- The anisotropic weight with a signed angular factor `φ(θ, s)`. -/
noncomputable def phiWeight (lam : ℝ) (κ χ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ :=
  φ p.1 p.2.1 * anisoWeight lam κ χ p

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
  {φ : ℝ → ℝ → ℝ}
include h

theorem continuous_phiWeight (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2) :
    Continuous (phiWeight lam κ χ φ) := by
  unfold phiWeight
  exact (hφc.comp (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1))).mul
    h.continuous_weight

theorem abs_phiWeight_le (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (p : ℝ × ℝ × ℝ) :
    |phiWeight lam κ χ φ p| ≤ anisoWeight lam κ χ p := by
  unfold phiWeight
  rw [abs_mul, abs_of_nonneg (h.weight_nonneg p)]
  exact mul_le_of_le_one_left (h.weight_nonneg p) (hφ1 _ _)

theorem integrable_phiWeight (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) : Integrable (phiWeight lam κ χ φ) paramMeasure :=
  h.integrable_weight.mono' (continuous_phiWeight h hφc).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by
      rw [Real.norm_eq_abs]; exact abs_phiWeight_le h hφ1 p)

theorem integral_st_phi (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) (θ : ℝ) :
    ∫ q : ℝ × ℝ, (phiWeight lam κ χ φ (θ, q) : ℂ) * genPhase (anisoDir A) ξ (θ, q) =
      ((∫ s : ℝ, φ θ s * (χ s * sProfile lam κ A ξ θ s) : ℝ) : ℂ) := by
  have hint : Integrable (fun q : ℝ × ℝ => (phiWeight lam κ χ φ (θ, q) : ℂ) *
      genPhase (anisoDir A) ξ (θ, q)) (volume.prod volume) := by
    refine (h.integrable_section A ξ θ).norm.mono' ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact ((Complex.continuous_ofReal.comp ((continuous_phiWeight h hφc).comp
        (Continuous.prodMk continuous_const continuous_id))).mul
        ((continuous_genPhase (continuous_anisoDir A) ξ).comp
        (Continuous.prodMk continuous_const continuous_id))).aestronglyMeasurable
    · rw [norm_mul, norm_mul, norm_genPhase, Complex.norm_real, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (abs_phiWeight_le h hφ1 _ |>.trans
        (le_abs_self _)) zero_le_one
  rw [Measure.volume_eq_prod, integral_prod _ hint]
  have ht : ∀ s : ℝ, ∫ t : ℝ, (phiWeight lam κ χ φ (θ, s, t) : ℂ) *
      genPhase (anisoDir A) ξ (θ, s, t) = ((φ θ s * (χ s * sProfile lam κ A ξ θ s) : ℝ) : ℂ) := by
    intro s
    have e : ∀ t : ℝ, (phiWeight lam κ χ φ (θ, s, t) : ℂ) * genPhase (anisoDir A) ξ (θ, s, t) =
        (φ θ s : ℂ) * ((anisoWeight lam κ χ (θ, s, t) : ℂ) *
          genPhase (anisoDir A) ξ (θ, s, t)) := fun t => by
      simp only [phiWeight]; push_cast; ring
    simp_rw [e]
    rw [MeasureTheory.integral_const_mul, h.integral_t A ξ θ s]
    push_cast; ring
  simp only [ht]
  rw [integral_complex_ofReal]

/-- The Fourier multiplier of the signed family, as a real integral. -/
theorem genSymbol_phi_eq (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ =
      ((∫ θ in Set.Ioc (0 : ℝ) (2 * π), ∫ s : ℝ, φ θ s * (χ s * sProfile lam κ A ξ θ s) : ℝ) :
        ℂ) := by
  unfold genSymbol paramMeasure
  have hi : Integrable (fun p => (phiWeight lam κ χ φ p : ℂ) * genPhase (anisoDir A) ξ p)
      ((volume.restrict (Set.Ioc (0 : ℝ) (2 * π))).prod volume) := by
    have := (integrable_phiWeight h hφc hφ1)
    unfold paramMeasure at this
    refine this.norm.mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · exact ((Complex.continuous_ofReal.comp (continuous_phiWeight h hφc)).mul
        (continuous_genPhase (continuous_anisoDir A) ξ)).aestronglyMeasurable
    · rw [norm_mul, norm_genPhase, mul_one, Complex.norm_real]
  rw [integral_prod _ hi]
  simp only [integral_st_phi h hφc hφ1 A ξ]
  rw [integral_complex_ofReal]

/-- **The signed multiplier is dominated by the positive one**: `‖σ_φ(ξ)‖ ≤ σ(ξ)`. -/
theorem norm_genSymbol_phi_le (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (ξ : E3) :
    ‖genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ‖ ≤ anisoSymbol lam κ χ A ξ := by
  rw [genSymbol_phi_eq h hφc hφ1 A ξ, Complex.norm_real, anisoSymbol,
    intervalIntegral.integral_of_le (by positivity)]
  have hII := h.intervalIntegrable_inner A ξ
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)] at hII
  refine norm_integral_le_of_norm_le hII (Filter.Eventually.of_forall fun θ => ?_)
  have hs : Integrable (fun s : ℝ => χ s * sProfile lam κ A ξ θ s) := by
    have hg : Integrable (fun s : ℝ => Real.exp (-s ^ 2) * √(π / (lam * κ θ))) := by
      simpa using (integrable_exp_neg_mul_sq (b := 1) one_pos).mul_const _
    refine hg.mono' ?_ (Filter.Eventually.of_forall fun s => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      have := h.χ_cont
      unfold sProfile; fun_prop
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (h.χ_nonneg s) (sProfile_nonneg _ _ _ _ _ _))]
      exact mul_le_mul (h.χ_le s) (sProfile_le A ξ (h.L_pos θ) s) (sProfile_nonneg _ _ _ _ _ _)
        (Real.exp_pos _).le
  refine norm_integral_le_of_norm_le hs (Filter.Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (h.χ_nonneg s)
    (sProfile_nonneg _ _ _ _ _ _))]
  exact mul_le_of_le_one_left (mul_nonneg (h.χ_nonneg s) (sProfile_nonneg _ _ _ _ _ _)) (hφ1 _ _)

/-- `2π |ξ| σ(ξ) ≤ 6π² / √(κ_min m / K)`: the frozen multiplier gains one derivative. -/
theorem symbol_gain (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (ξ : E3) :
    2 * π * ‖ξ‖ * anisoSymbol lam κ χ A ξ ≤ 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) := by
  have hpi := Real.pi_pos
  have hKpos : 0 < K := h.κm_pos.trans_le h.κm_le_K
  have hm0 : 0 < min K (min 1 a₀) := lt_min hKpos (lt_min one_pos ha₀)
  set q := κm * min K (min 1 a₀) / K with hq
  have hq0 : 0 < q := by have := h.κm_pos; positivity
  have hup := FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.symbol_upper h A ha₀ hA ξ
  rw [← hq] at hup
  have hX : 0 < lam + π ^ 2 * ‖ξ‖ ^ 2 := by have := h.lam_pos; positivity
  have hsq : π * ‖ξ‖ ≤ √(lam + π ^ 2 * ‖ξ‖ ^ 2) := by
    rw [show π * ‖ξ‖ = √((π * ‖ξ‖) ^ 2) from (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith [h.lam_pos])
  rw [Real.sqrt_mul hq0.le] at hup
  have hs0 : 0 < √(lam + π ^ 2 * ‖ξ‖ ^ 2) := Real.sqrt_pos.2 hX
  have hq1 : 0 < √q := Real.sqrt_pos.2 hq0
  calc 2 * π * ‖ξ‖ * anisoSymbol lam κ χ A ξ
      ≤ 2 * π * ‖ξ‖ * (3 * π ^ 2 / (√q * √(lam + π ^ 2 * ‖ξ‖ ^ 2))) := by gcongr
    _ = 6 * π ^ 2 / √q * ((π * ‖ξ‖) / √(lam + π ^ 2 * ‖ξ‖ ^ 2)) := by field_simp; ring
    _ ≤ 6 * π ^ 2 / √q * 1 := by
        gcongr; exact (div_le_one hs0).2 hsq
    _ = _ := mul_one _

/-- **Plancherel term.** For Schwartz `f, ψ` and a signed angular factor `|φ| ≤ 1`:
`|∫ conj (∂ᵥψ) · K_φ f| ≤ M₁ ‖v‖ ‖f‖₂ ‖ψ‖₂`, `M₁ = 6π²/√(κ_min m / K)`. -/
theorem norm_integral_lineDeriv_genOp_le (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (f ψ : 𝓢(E3, ℂ)) (v : E3) :
    ‖∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * genOp (phiWeight lam κ χ φ) (anisoDir A) (f : E3 → ℂ) x‖ ≤
      6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ‖v‖ *
        (√(∫ x, ‖f x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
  set M₁ := 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) with hM₁
  have hM0 : 0 ≤ M₁ := by positivity
  have hWc := continuous_phiWeight h hφc
  have hWi := integrable_phiWeight h hφc hφ1
  have hDc := continuous_anisoDir A
  set g := genOp (phiWeight lam κ χ φ) (anisoDir A) (f : E3 → ℂ) with hg
  have hgi : Integrable g := integrable_genOp' hWc hWi hDc f
  -- swap the conjugate to the operator side
  have hc : ∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * g x =
      conj (∫ x, conj (g x) * (∂_{v} ψ : 𝓢(E3, ℂ)) x) := by
    rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
  rw [hc, RCLike.norm_conj, integral_conj_mul_eq_fourier hgi]
  -- Fourier side
  have hF : ∀ ξ, 𝓕 (⇑(∂_{v} ψ : 𝓢(E3, ℂ))) ξ =
      (2 * π * Complex.I) * (inner ℝ ξ v : ℂ) * 𝓕 (ψ : E3 → ℂ) ξ := by
    intro ξ
    have := congrArg (fun F : 𝓢(E3, ℂ) => F ξ) (SchwartzMap.fourier_lineDerivOp_eq ψ v)
    have ht : (inner ℝ · v : E3 → ℝ).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    have e3 : ((2 * (π : ℂ) * Complex.I) • (SchwartzMap.smulLeftCLM ℂ fun x => inner ℝ x v)
        (𝓕 ψ)) ξ = (2 * (π : ℂ) * Complex.I) * ((inner ℝ ξ v : ℂ) * (𝓕 ψ) ξ) := by
      have := SchwartzMap.smulLeftCLM_apply_apply (F := ℂ) ht (𝓕 ψ) ξ
      change (2 * (π : ℂ) * Complex.I) • ((SchwartzMap.smulLeftCLM ℂ fun x => inner ℝ x v)
        (𝓕 ψ)) ξ = _
      rw [this, smul_eq_mul, Complex.real_smul]
    rw [← SchwartzMap.fourier_coe, this, e3, ← SchwartzMap.fourier_coe]
    ring
  simp_rw [hF, hg, fourier_genOp' hWc hWi hDc f]
  have hsq : ∀ F : 𝓢(E3, ℂ), Integrable (fun ξ => ‖𝓕 (F : E3 → ℂ) ξ‖ ^ 2) := fun F => by
    simp_rw [← SchwartzMap.fourier_coe]
    exact ((𝓕 F).memLp (2 : ℕ)).integrable_norm_pow two_ne_zero
  have hP : ∀ F : 𝓢(E3, ℂ), ∫ ξ, ‖𝓕 (F : E3 → ℂ) ξ‖ ^ 2 = ∫ x, ‖F x‖ ^ 2 := fun F => by
    simp_rw [← SchwartzMap.fourier_coe]; exact SchwartzMap.integral_norm_sq_fourier F
  rw [← hP f, ← hP ψ]
  set Af := ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2
  set Bψ := ∫ ξ, ‖𝓕 (ψ : E3 → ℂ) ξ‖ ^ 2
  have hA0 : 0 ≤ Af := integral_nonneg fun _ => by positivity
  have hB0 : 0 ≤ Bψ := integral_nonneg fun _ => by positivity
  have key := DiagonalVanishingKernelL2ToH1_3D.le_of_forall_scaling
    (X := ‖∫ ξ, conj (genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ * 𝓕 (f : E3 → ℂ) ξ) *
      (2 * π * Complex.I * (inner ℝ ξ v : ℂ) * 𝓕 (ψ : E3 → ℂ) ξ)‖)
    hA0 hB0 (c := M₁ * ‖v‖ / 2) (by positivity) (fun t ht => by
      have hb : ∀ ξ, ‖conj (genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ * 𝓕 (f : E3 → ℂ) ξ) *
          (2 * π * Complex.I * (inner ℝ ξ v : ℂ) * 𝓕 (ψ : E3 → ℂ) ξ)‖ ≤
          M₁ * ‖v‖ / 2 * (t * ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 + ‖𝓕 (ψ : E3 → ℂ) ξ‖ ^ 2 / t) := by
        intro ξ
        have hs := norm_genSymbol_phi_le h hφc hφ1 A ξ
        have hg := symbol_gain h A ha₀ hA ξ
        have hcs : |inner ℝ ξ v| ≤ ‖ξ‖ * ‖v‖ := abs_real_inner_le_norm ξ v
        set a := ‖𝓕 (f : E3 → ℂ) ξ‖
        set b := ‖𝓕 (ψ : E3 → ℂ) ξ‖
        have ha : 0 ≤ a := norm_nonneg _
        have hb : 0 ≤ b := norm_nonneg _
        have hab : a * b ≤ (t * a ^ 2 + b ^ 2 / t) / 2 := by
          have e : t * a ^ 2 + b ^ 2 / t - 2 * (a * b) = (t * a - b) ^ 2 / t := by
            field_simp; ring
          have : 0 ≤ (t * a - b) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
          linarith
        rw [norm_mul, RCLike.norm_conj, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
          Complex.norm_real, Complex.norm_I, Complex.norm_two, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
        have hσ0 : 0 ≤ ‖genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ‖ := norm_nonneg _
        calc ‖genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ‖ * a * (2 * π * 1 * |inner ℝ ξ v| * b)
            ≤ anisoSymbol lam κ χ A ξ * a * (2 * π * 1 * (‖ξ‖ * ‖v‖) * b) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hs ha) (by gcongr) (by positivity)
                (mul_nonneg (hσ0.trans hs) ha)
          _ = 2 * π * ‖ξ‖ * anisoSymbol lam κ χ A ξ * ‖v‖ * (a * b) := by ring
          _ ≤ M₁ * ‖v‖ * ((t * a ^ 2 + b ^ 2 / t) / 2) := by gcongr
          _ = _ := by ring
      refine (norm_integral_le_of_norm_le (((hsq f).const_mul t).add ((hsq ψ).div_const t)
        |>.const_mul (M₁ * ‖v‖ / 2)) (Filter.Eventually.of_forall hb)).trans_eq ?_
      rw [integral_const_mul]
      simp only [Pi.add_apply]
      rw [integral_add ((hsq f).const_mul t) ((hsq ψ).div_const t),
        integral_const_mul, integral_div])
  refine key.trans_eq ?_
  ring

end AnisoAdm

/-- A line operator whose amplitude `a(x, p)` also depends on the base point. -/
noncomputable def coefOp (a : E3 → ℝ × ℝ × ℝ → ℝ) (W : ℝ × ℝ × ℝ → ℝ) (D : ℝ → ℝ → E3)
    (u : E3 → ℂ) (x : E3) : ℂ :=
  ∫ p, ((a x p * W p : ℝ) : ℂ) * u (x + p.2.2 • D p.1 p.2.1) ∂paramMeasure

theorem integrable_W_sq_shift (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (u : 𝓢(E3, ℂ)) :
    Integrable (fun q : E3 × (ℝ × ℝ × ℝ) => W q.2 * ‖u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖ ^ 2)
      (volume.prod paramMeasure) := by
  have hm : Continuous fun q : E3 × (ℝ × ℝ × ℝ) =>
      W q.2 * ‖u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖ ^ 2 :=
    (hWc.comp continuous_snd).mul ((u.continuous.comp (shift_continuous hDc)).norm.pow 2)
  have hu2 : Integrable (fun x : E3 => ‖u x‖ ^ 2) :=
    (u.memLp (2 : ℕ)).integrable_norm_pow two_ne_zero
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall fun p => ?_, ?_⟩
  · exact (hu2.comp_add_right (p.2.2 • D p.1 p.2.1)).const_mul (W p)
  · have e : ∀ p : ℝ × ℝ × ℝ, ∫ x : E3, ‖W p * ‖u (x + p.2.2 • D p.1 p.2.1)‖ ^ 2‖ =
        W p * ∫ x : E3, ‖u x‖ ^ 2 := fun p => by
      have e1 : ∀ x : E3, ‖W p * ‖u (x + p.2.2 • D p.1 p.2.1)‖ ^ 2‖ =
          W p * ‖u (x + p.2.2 • D p.1 p.2.1)‖ ^ 2 := fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 p) (by positivity))]
      simp_rw [e1]
      rw [integral_const_mul, integral_add_right_eq_self (fun x : E3 => ‖u x‖ ^ 2)]
    simp_rw [e]
    exact hWi.mul_const _

/-- **Minkowski term.** If `|a(x, p)| ≤ C` then
`|∫ conj φ · A u| ≤ C ‖W‖_{L¹} ‖u‖₂ ‖φ‖₂`, by Cauchy–Schwarz on each line and
translation invariance. -/
theorem norm_integral_coefOp_le (a : E3 → ℝ × ℝ × ℝ → ℝ)
    (ha : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => a q.1 q.2) {C : ℝ} (hC : 0 ≤ C)
    (haC : ∀ x p, |a x p| ≤ C) (hW0 : ∀ p, 0 ≤ W p) (hWc : Continuous W)
    (hWi : Integrable W paramMeasure) (hDc : Continuous fun q : ℝ × ℝ => D q.1 q.2)
    (u φ : 𝓢(E3, ℂ)) :
    ‖∫ x, conj (φ x) * coefOp a W D (u : E3 → ℂ) x‖ ≤
      C * (∫ p, W p ∂paramMeasure) * (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖φ x‖ ^ 2)) := by
  set U := ∫ x, ‖u x‖ ^ 2
  set Φ := ∫ x, ‖φ x‖ ^ 2
  set I := ∫ p, W p ∂paramMeasure
  have hI : 0 ≤ I := integral_nonneg hW0
  have hU : 0 ≤ U := integral_nonneg fun _ => by positivity
  have hΦ : 0 ≤ Φ := integral_nonneg fun _ => by positivity
  have hu2 : Integrable (fun x : E3 => ‖u x‖ ^ 2) :=
    (u.memLp (2 : ℕ)).integrable_norm_pow two_ne_zero
  have hφ2 : Integrable (fun x : E3 => ‖φ x‖ ^ 2) :=
    (φ.memLp (2 : ℕ)).integrable_norm_pow two_ne_zero
  set H : E3 × (ℝ × ℝ × ℝ) → ℂ := fun q => conj (φ q.1) *
    (((a q.1 q.2 * W q.2 : ℝ) : ℂ) * u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)) with hH
  have hHc : Continuous H := by
    refine (Complex.continuous_conj.comp (φ.continuous.comp continuous_fst)).mul
      ((Complex.continuous_ofReal.comp (ha.mul (hWc.comp continuous_snd))).mul
      (u.continuous.comp (shift_continuous hDc)))
  have hWu := integrable_W_sq_shift hW0 hWc hWi hDc u
  have hφW := hφ2.mul_prod hWi
  have hHi : Integrable H (volume.prod paramMeasure) := by
    refine ((hWu.add hφW).const_mul (C / 2)).mono' hHc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q => ?_)
    set α := ‖φ q.1‖
    set β := ‖u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖
    have hα : 0 ≤ α := norm_nonneg _
    have hβ : 0 ≤ β := norm_nonneg _
    have hw := hW0 q.2
    rw [hH]; dsimp only
    rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg hw]
    calc α * (|a q.1 q.2| * W q.2 * β) ≤ α * (C * W q.2 * β) := by
          gcongr; exact haC _ _
      _ ≤ C / 2 * (W q.2 * β ^ 2 + α ^ 2 * W q.2) := by
          nlinarith [mul_nonneg (mul_nonneg hC hw) (sq_nonneg (α - β))]
  have hrw : ∫ x, conj (φ x) * coefOp a W D (u : E3 → ℂ) x =
      ∫ q, H q ∂(volume.prod paramMeasure) := by
    rw [integral_prod H hHi]
    congr 1; funext x
    simp only [hH, coefOp]
    exact (integral_const_mul _ _).symm
  have key := DiagonalVanishingKernelL2ToH1_3D.le_of_forall_scaling
    (X := ‖∫ x, conj (φ x) * coefOp a W D (u : E3 → ℂ) x‖) hU hΦ (c := C * I / 2)
    (by positivity) (fun t ht => by
      set G : E3 × (ℝ × ℝ × ℝ) → ℝ := fun q => C / 2 * (t * (W q.2 *
        ‖u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖ ^ 2) + (‖φ q.1‖ ^ 2 * W q.2) / t) with hG
      have hGi : Integrable G (volume.prod paramMeasure) :=
        (((integrable_W_sq_shift hW0 hWc hWi hDc u).const_mul t).add
          ((hφ2.mul_prod hWi).div_const t)).const_mul (C / 2)
      have hb : ∀ q, ‖H q‖ ≤ G q := by
        intro q
        set α := ‖φ q.1‖
        set β := ‖u (q.1 + q.2.2.2 • D q.2.1 q.2.2.1)‖
        have hα : 0 ≤ α := norm_nonneg _
        have hβ : 0 ≤ β := norm_nonneg _
        have hw := hW0 q.2
        have hab : α * β ≤ (t * β ^ 2 + α ^ 2 / t) / 2 := by
          have e : t * β ^ 2 + α ^ 2 / t - 2 * (α * β) = (t * β - α) ^ 2 / t := by
            field_simp; ring
          have : 0 ≤ (t * β - α) ^ 2 / t := div_nonneg (sq_nonneg _) ht.le
          linarith
        rw [hH]; dsimp only
        rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg hw]
        calc α * (|a q.1 q.2| * W q.2 * β) ≤ α * (C * W q.2 * β) := by
              gcongr; exact haC _ _
          _ = C * W q.2 * (α * β) := by ring
          _ ≤ C * W q.2 * ((t * β ^ 2 + α ^ 2 / t) / 2) := by gcongr
          _ = G q := by rw [hG]; ring
      rw [hrw]
      refine (norm_integral_le_of_norm_le hGi (Filter.Eventually.of_forall hb)).trans_eq ?_
      rw [hG, integral_const_mul, integral_add (hWu.const_mul t) (hφW.div_const t),
        integral_const_mul, integral_div,
        integral_prod_mul (μ := volume) (ν := paramMeasure) (fun x : E3 => ‖φ x‖ ^ 2) W,
        integral_prod_symm _ hWu]
      have e : ∀ p : ℝ × ℝ × ℝ, ∫ x : E3, W p * ‖u (x + p.2.2 • D p.1 p.2.1)‖ ^ 2 = W p * U :=
        fun p => by
          rw [integral_const_mul, integral_add_right_eq_self (fun x : E3 => ‖u x‖ ^ 2)]
      simp only [e]
      rw [integral_mul_const]
      ring)
  refine key.trans_eq ?_
  ring

theorem lineDeriv_smulLeft {c : E3 → ℝ} (hc : c.HasTemperateGrowth) (φ : 𝓢(E3, ℂ)) (v x : E3) :
    (∂_{v} (SchwartzMap.smulLeftCLM ℂ c φ) : 𝓢(E3, ℂ)) x =
      (c x : ℂ) * (∂_{v} φ : 𝓢(E3, ℂ)) x + (fderiv ℝ c x v : ℂ) * φ x := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.smulLeftCLM_apply hc]
  have hcd : DifferentiableAt ℝ c x := (hc.1.differentiable (by simp)) x
  have hφd : DifferentiableAt ℝ (φ : E3 → ℂ) x := φ.differentiableAt
  rw [fderiv_fun_smul hcd hφd]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, Complex.real_smul]

theorem sqrt_integral_smulLeft_le {c : E3 → ℝ} (hc : c.HasTemperateGrowth) {B : ℝ}
    (hB : ∀ x, |c x| ≤ B) (φ : 𝓢(E3, ℂ)) :
    √(∫ x, ‖(SchwartzMap.smulLeftCLM ℂ c φ : 𝓢(E3, ℂ)) x‖ ^ 2) ≤ B * √(∫ x, ‖φ x‖ ^ 2) := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hφ2 : Integrable (fun x : E3 => ‖φ x‖ ^ 2) :=
    (φ.memLp (2 : ℕ)).integrable_norm_pow two_ne_zero
  rw [← Real.sqrt_sq hB0, ← Real.sqrt_mul (sq_nonneg _), ← integral_const_mul]
  refine Real.sqrt_le_sqrt (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by
    positivity) (hφ2.const_mul _) (Filter.Eventually.of_forall fun x => ?_))
  simp only [SchwartzMap.smulLeftCLM_apply_apply hc, norm_smul, Real.norm_eq_abs, mul_pow]
  gcongr
  exact hB x

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

/-- The `L¹` mass of the weight: `∫ W₀ ≤ 3π² / √(λ κ_min)`. -/
theorem integral_weight_le :
    ∫ p, anisoWeight lam κ χ p ∂paramMeasure ≤ 3 * π ^ 2 / √(lam * κm) := by
  have e := FixedLambdaAnisoCutoffScalarNormal3D.AnisoAdm.genSymbol_eq
    h (1 : Matrix (Fin 2) (Fin 2) ℝ) 0
  have e0 : genSymbol (anisoWeight lam κ χ) (anisoDir 1) 0 =
      ((∫ p, anisoWeight lam κ χ p ∂paramMeasure : ℝ) : ℂ) := by
    unfold genSymbol genPhase
    simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    exact integral_complex_ofReal
  rw [e0, Complex.ofReal_inj] at e
  rw [e]
  refine (FixedLambdaHalfSobolevRemainderBound3D.AnisoAdm.symbol_upper_raw
    h 1 0).trans_eq ?_
  have hη : etaX (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 ^ 2 + etaY 1 0 ^ 2 = 0 := by
    simp [etaX, etaY]
  rw [hη]
  simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, Real.sqrt_one, div_one]
  ring

end AnisoAdm

theorem integrable_conj_mul (f : 𝓢(E3, ℂ)) {g : E3 → ℂ} (hg : Integrable g) :
    Integrable (fun x => conj (f x) * g x) :=
  hg.bdd_mul (c := SchwartzMap.seminorm ℝ 0 0 f)
    (Complex.continuous_conj.comp f.continuous).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [RCLike.norm_conj]; exact SchwartzMap.norm_le_seminorm ℝ f x)

variable {ι : Type*}

/-- The factorised variable-coefficient operator `T u = Σ_k c_k · K_{φ_k} u`. -/
noncomputable def factOp (lam : ℝ) (κ χ : ℝ → ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset ι)
    (c : ι → E3 → ℝ) (φ : ι → ℝ → ℝ → ℝ) (u : E3 → ℂ) (x : E3) : ℂ :=
  ∑ k ∈ S, (c k x : ℂ) * genOp (phiWeight lam κ χ (φ k)) (anisoDir A) u x

/-- The re-summed gradient amplitude `a(x, p) = Σ_k ∂ᵥ c_k(x) φ_k(θ, s)`. -/
noncomputable def gradAmp (S : Finset ι) (c : ι → E3 → ℝ) (φ : ι → ℝ → ℝ → ℝ) (v : E3)
    (x : E3) (p : ℝ × ℝ × ℝ) : ℝ :=
  ∑ k ∈ S, fderiv ℝ (c k) x v * φ k p.1 p.2.1

namespace AnisoAdm

variable {lam κm K : ℝ} {κ χ : ℝ → ℝ} (h : AnisoAdm lam κm K κ χ)
include h

theorem coefOp_gradAmp (S : Finset ι) (c : ι → E3 → ℝ) {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (v : E3) (u : 𝓢(E3, ℂ)) (x : E3) :
    coefOp (gradAmp S c φ v) (anisoWeight lam κ χ) (anisoDir A) (u : E3 → ℂ) x =
      ∑ k ∈ S, (fderiv ℝ (c k) x v : ℂ) *
        genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (u : E3 → ℂ) x := by
  unfold coefOp genOp
  have hint : ∀ k ∈ S, Integrable (fun p : ℝ × ℝ × ℝ => (fderiv ℝ (c k) x v : ℂ) *
      ((phiWeight lam κ χ (φ k) p : ℂ) * u (x + p.2.2 • anisoDir A p.1 p.2.1))) paramMeasure :=
    fun k _ => ((integrable_phiWeight h (hφc k) (hφ1 k)).ofReal.mul_bdd
      (c := SchwartzMap.seminorm ℝ 0 0 u)
      ((u.continuous.comp ((continuous_const.add ((continuous_snd.comp continuous_snd).smul
        ((continuous_anisoDir A).comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd)))))))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => SchwartzMap.norm_le_seminorm ℝ u _)).const_mul _
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum S hint]
  congr 1; funext p
  simp only [gradAmp, phiWeight, Finset.sum_mul]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

omit h in
theorem continuous_gradAmp (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hc : ∀ k, (c k).HasTemperateGrowth)
    (v : E3) : Continuous fun q : E3 × (ℝ × ℝ × ℝ) => gradAmp S c φ v q.1 q.2 := by
  unfold gradAmp
  refine continuous_finsetSum _ fun k _ => ?_
  exact ((((hc k).1.continuous_fderiv (by simp)).clm_apply continuous_const).comp
    continuous_fst).mul ((hφc k).comp ((continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.comp (continuous_snd.comp continuous_snd))))

/-- **B-1 headline (weak form).** For the factorised operator `T u = Σ_k c_k K_{φ_k} u`,
`|⟨∂ᵥψ, T u⟩| ≤ (M₁ Σ_k sup|c_k| + C₁ · 3π²/√(λ κ_min)) ‖v‖ ‖u‖₂ ‖ψ‖₂`, where
`|Σ_k ∂ᵥ c_k(x) φ_k(θ, s)| ≤ C₁ ‖v‖` is the re-summed gradient bound. The per-`k` gradient
bounds `B'` are used only for integrability and do not enter the constant. -/
theorem weak_lineDeriv_factOp_le (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
    (hc : ∀ k, (c k).HasTemperateGrowth) {B : ι → ℝ} (hB : ∀ k x, |c k x| ≤ B k)
    {B' : ι → ℝ} (hB' : ∀ k x w, |fderiv ℝ (c k) x w| ≤ B' k * ‖w‖) (v : E3) {C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hgrad : ∀ x p, |gradAmp S c φ v x p| ≤ C₁ * ‖v‖)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2) (u ψ : 𝓢(E3, ℂ)) :
    ‖∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x‖ ≤
      (6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * ∑ k ∈ S, B k +
        C₁ * (3 * π ^ 2 / √(lam * κm))) * ‖v‖ *
        (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
  set M₁ := 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K)
  have hM₁ : 0 ≤ M₁ := by positivity
  set K' : ι → E3 → ℂ := fun k => genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (u : E3 → ℂ)
    with hK'
  have hKi : ∀ k, Integrable (K' k) := fun k =>
    integrable_genOp' (continuous_phiWeight h (hφc k)) (integrable_phiWeight h (hφc k) (hφ1 k))
      (continuous_anisoDir A) u
  set ψk : ι → 𝓢(E3, ℂ) := fun k => SchwartzMap.smulLeftCLM ℂ (c k) ψ with hψk
  set G : E3 → ℂ := fun x => conj (ψ x) *
    coefOp (gradAmp S c φ v) (anisoWeight lam κ χ) (anisoDir A) (u : E3 → ℂ) x with hG
  have hpt : ∀ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x =
      (∑ k ∈ S, conj ((∂_{v} (ψk k) : 𝓢(E3, ℂ)) x) * K' k x) - G x := by
    intro x
    simp only [hG, coefOp_gradAmp h S c hφc hφ1 A v u x, factOp, hψk, lineDeriv_smulLeft (hc _),
      hK']
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_add, map_mul, Complex.conj_ofReal]
    ring
  have hI1 : ∀ k ∈ S, Integrable fun x => conj ((∂_{v} (ψk k) : 𝓢(E3, ℂ)) x) * K' k x :=
    fun k _ => integrable_conj_mul _ (hKi k)
  have hI2 : Integrable G := by
    have e : G = fun x => ∑ k ∈ S, (fderiv ℝ (c k) x v : ℂ) * (conj (ψ x) * K' k x) := by
      funext x
      simp only [hG, coefOp_gradAmp h S c hφc hφ1 A v u x, Finset.mul_sum, hK']
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine integrable_finsetSum _ fun k _ => (integrable_conj_mul ψ (hKi k)).bdd_mul
      (c := B' k * ‖v‖) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact (Complex.continuous_ofReal.comp (((hc k).1.continuous_fderiv (by simp)).clm_apply
        continuous_const)).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs]; exact hB' k x v
  simp_rw [hpt]
  rw [integral_sub (integrable_finsetSum S hI1) hI2, integral_finsetSum S hI1]
  have hU := Real.sqrt_nonneg (∫ x, ‖u x‖ ^ 2)
  have hΨ := Real.sqrt_nonneg (∫ x, ‖ψ x‖ ^ 2)
  have hT1 : ∀ k ∈ S, ‖∫ x, conj ((∂_{v} (ψk k) : 𝓢(E3, ℂ)) x) * K' k x‖ ≤
      M₁ * ‖v‖ * (√(∫ x, ‖u x‖ ^ 2) * (B k * √(∫ x, ‖ψ x‖ ^ 2))) := fun k _ =>
    (norm_integral_lineDeriv_genOp_le h (hφc k) (hφ1 k) A ha₀ hA u (ψk k) v).trans
      (by gcongr; exact sqrt_integral_smulLeft_le (hc k) (hB k) ψ)
  have hT2 : ‖∫ x, G x‖ ≤ C₁ * ‖v‖ * (∫ p, anisoWeight lam κ χ p ∂paramMeasure) *
      (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) :=
    norm_integral_coefOp_le _ (continuous_gradAmp S hφc hc v) (by positivity) hgrad
      h.weight_nonneg h.continuous_weight h.integrable_weight (continuous_anisoDir A) u ψ
  have hW := integral_weight_le h
  have hW0 : 0 ≤ ∫ p, anisoWeight lam κ χ p ∂paramMeasure := integral_nonneg h.weight_nonneg
  calc _
      ≤ ∑ k ∈ S, ‖∫ x, conj ((∂_{v} (ψk k) : 𝓢(E3, ℂ)) x) * K' k x‖ + ‖∫ x, G x‖ :=
        (norm_sub_le _ _).trans (add_le_add_left (norm_sum_le _ _) _)
    _ ≤ ∑ k ∈ S, M₁ * ‖v‖ * (√(∫ x, ‖u x‖ ^ 2) * (B k * √(∫ x, ‖ψ x‖ ^ 2))) +
        C₁ * ‖v‖ * (∫ p, anisoWeight lam κ χ p ∂paramMeasure) *
          (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := add_le_add (Finset.sum_le_sum hT1) hT2
    _ ≤ ∑ k ∈ S, M₁ * ‖v‖ * (√(∫ x, ‖u x‖ ^ 2) * (B k * √(∫ x, ‖ψ x‖ ^ 2))) +
        C₁ * ‖v‖ * (3 * π ^ 2 / √(lam * κm)) *
          (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by gcongr
    _ = (M₁ * ∑ k ∈ S, B k + C₁ * (3 * π ^ 2 / √(lam * κm))) * ‖v‖ *
        (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
        have e : ∑ k ∈ S, M₁ * ‖v‖ * (√(∫ x, ‖u x‖ ^ 2) * (B k * √(∫ x, ‖ψ x‖ ^ 2))) =
            M₁ * ‖v‖ * √(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2) * ∑ k ∈ S, B k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
        rw [e]; ring

/-- Each signed line operator is symmetric: `⟨g, K f⟩ = ⟨K g, f⟩` (its multiplier is real). -/
theorem genOp_phi_symm {φ : ℝ → ℝ → ℝ} (hφc : Continuous fun q : ℝ × ℝ => φ q.1 q.2)
    (hφ1 : ∀ θ s, |φ θ s| ≤ 1) (A : Matrix (Fin 2) (Fin 2) ℝ) (f g : 𝓢(E3, ℂ)) :
    ∫ x, conj (g x) * genOp (phiWeight lam κ χ φ) (anisoDir A) (f : E3 → ℂ) x =
      ∫ x, conj (genOp (phiWeight lam κ χ φ) (anisoDir A) (g : E3 → ℂ) x) * f x := by
  have hWc := continuous_phiWeight h hφc
  have hWi := integrable_phiWeight h hφc hφ1
  have hDc := continuous_anisoDir A
  have hσ : ∀ ξ, conj (genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ) =
      genSymbol (phiWeight lam κ χ φ) (anisoDir A) ξ := fun ξ => by
    rw [genSymbol_phi_eq h hφc hφ1 A ξ, Complex.conj_ofReal]
  have hc : ∫ x, conj (g x) * genOp (phiWeight lam κ χ φ) (anisoDir A) (f : E3 → ℂ) x =
      conj (∫ x, conj (genOp (phiWeight lam κ χ φ) (anisoDir A) (f : E3 → ℂ) x) * g x) := by
    rw [← integral_conj]; congr 1; funext x; simp [mul_comm]
  rw [hc, integral_conj_mul_eq_fourier (integrable_genOp' hWc hWi hDc f),
    integral_conj_mul_eq_fourier (integrable_genOp' hWc hWi hDc g), ← integral_conj]
  congr 1; funext ξ
  rw [fourier_genOp' hWc hWi hDc f, fourier_genOp' hWc hWi hDc g]
  simp only [map_mul, RCLike.conj_conj, hσ]
  ring

/-- The formal adjoint `T* w = Σ_k K_{φ_k} (c_k w)`. -/
noncomputable def factAdj (A : Matrix (Fin 2) (Fin 2) ℝ) (S : Finset ι)
    (c : ι → E3 → ℝ) (φ : ι → ℝ → ℝ → ℝ) (w : 𝓢(E3, ℂ)) (x : E3) : ℂ :=
  ∑ k ∈ S, genOp (phiWeight lam κ χ (φ k)) (anisoDir A)
    ((SchwartzMap.smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) : E3 → ℂ) x

/-- `T*` is the adjoint of `T`: `⟨w, T u⟩ = ⟨T* w, u⟩`. -/
theorem factOp_adjoint (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
    (hc : ∀ k, (c k).HasTemperateGrowth) (A : Matrix (Fin 2) (Fin 2) ℝ) (u w : 𝓢(E3, ℂ)) :
    ∫ x, conj (w x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x =
      ∫ x, conj (factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ w x) * u x := by
  have hK : ∀ k (f : 𝓢(E3, ℂ)),
      Integrable (genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (f : E3 → ℂ)) := fun k f =>
    integrable_genOp' (continuous_phiWeight h (hφc k)) (integrable_phiWeight h (hφc k) (hφ1 k))
      (continuous_anisoDir A) f
  have e1 : ∀ x, conj (w x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x = ∑ k ∈ S,
      conj ((SchwartzMap.smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) x) *
        genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (u : E3 → ℂ) x := fun x => by
    simp only [factOp, Finset.mul_sum, SchwartzMap.smulLeftCLM_apply_apply (hc _),
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e2 : ∀ x, conj (factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ w x) * u x = ∑ k ∈ S,
      conj (genOp (phiWeight lam κ χ (φ k)) (anisoDir A)
        ((SchwartzMap.smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) : E3 → ℂ) x) * u x := fun x => by
    simp only [factAdj, map_sum, Finset.sum_mul]
  have hR : ∀ k, Integrable (fun x => conj (genOp (phiWeight lam κ χ (φ k)) (anisoDir A)
      ((SchwartzMap.smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) : E3 → ℂ) x) * u x) := fun k =>
    ((hK k _).norm.mul_const (SchwartzMap.seminorm ℝ 0 0 u)).mono'
      ((Complex.continuous_conj.comp_aestronglyMeasurable (hK k _).aestronglyMeasurable).mul
        u.continuous.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, RCLike.norm_conj]
        exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ u x) (norm_nonneg _))
  simp_rw [e1, e2]
  rw [integral_finsetSum S fun k _ => integrable_conj_mul _ (hK k u),
    integral_finsetSum S fun k _ => hR k]
  exact Finset.sum_congr rfl fun k _ => genOp_phi_symm h (hφc k) (hφ1 k) A u _

/-- **The adjoint gains a derivative too**: `|⟨∂ᵥψ, T* w⟩| ≤ M₁ Σ_k sup|c_k| ‖v‖ ‖w‖₂ ‖ψ‖₂`,
with no gradient term (the coefficient sits inside). -/
theorem weak_lineDeriv_factAdj_le (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
    (hc : ∀ k, (c k).HasTemperateGrowth) {B : ι → ℝ} (hB : ∀ k x, |c k x| ≤ B k)
    (A : Matrix (Fin 2) (Fin 2) ℝ) {a₀ : ℝ} (ha₀ : 0 < a₀)
    (hA : ∀ ξ : E3, a₀ * (ξ 0 ^ 2 + ξ 1 ^ 2) ≤ etaX A ξ ^ 2 + etaY A ξ ^ 2)
    (w ψ : 𝓢(E3, ℂ)) (v : E3) :
    ‖∫ x, conj ((∂_{v} ψ : 𝓢(E3, ℂ)) x) * factAdj (lam := lam) (κ := κ) (χ := χ) A S c φ w x‖ ≤
      6 * π ^ 2 / √(κm * min K (min 1 a₀) / K) * (∑ k ∈ S, B k) * ‖v‖ *
        (√(∫ x, ‖w x‖ ^ 2) * √(∫ x, ‖ψ x‖ ^ 2)) := by
  set M₁ := 6 * π ^ 2 / √(κm * min K (min 1 a₀) / K)
  have hM₁ : 0 ≤ M₁ := by positivity
  have hK : ∀ k (f : 𝓢(E3, ℂ)),
      Integrable (genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (f : E3 → ℂ)) := fun k f =>
    integrable_genOp' (continuous_phiWeight h (hφc k)) (integrable_phiWeight h (hφc k) (hφ1 k))
      (continuous_anisoDir A) f
  simp only [factAdj, Finset.mul_sum]
  rw [integral_finsetSum S fun k _ => integrable_conj_mul _ (hK k _)]
  refine (norm_sum_le _ _).trans ?_
  have hW := Real.sqrt_nonneg (∫ x, ‖w x‖ ^ 2)
  have hΨ := Real.sqrt_nonneg (∫ x, ‖ψ x‖ ^ 2)
  calc _ ≤ ∑ k ∈ S, M₁ * ‖v‖ * ((B k * √(∫ x, ‖w x‖ ^ 2)) * √(∫ x, ‖ψ x‖ ^ 2)) :=
        Finset.sum_le_sum fun k _ =>
          (norm_integral_lineDeriv_genOp_le h (hφc k) (hφ1 k) A ha₀ hA _ ψ v).trans
            (by gcongr; exact sqrt_integral_smulLeft_le (hc k) (hB k) w)
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

/-- **`T` is bounded on `L²`** (needed for the density extension):
`|⟨w, T u⟩| ≤ Σ_k sup|c_k| · 3π²/√(λ κ_min) · ‖u‖₂ ‖w‖₂`. -/
theorem norm_integral_factOp_le (S : Finset ι) {c : ι → E3 → ℝ} {φ : ι → ℝ → ℝ → ℝ}
    (hφc : ∀ k, Continuous fun q : ℝ × ℝ => φ k q.1 q.2) (hφ1 : ∀ k θ s, |φ k θ s| ≤ 1)
    (hc : ∀ k, (c k).HasTemperateGrowth) {B : ι → ℝ} (hB : ∀ k x, |c k x| ≤ B k)
    (A : Matrix (Fin 2) (Fin 2) ℝ) (u w : 𝓢(E3, ℂ)) :
    ‖∫ x, conj (w x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x‖ ≤
      (∑ k ∈ S, B k) * (3 * π ^ 2 / √(lam * κm)) *
        (√(∫ x, ‖u x‖ ^ 2) * √(∫ x, ‖w x‖ ^ 2)) := by
  have hK : ∀ k, Integrable (genOp (phiWeight lam κ χ (φ k)) (anisoDir A) (u : E3 → ℂ)) :=
    fun k => integrable_genOp' (continuous_phiWeight h (hφc k))
      (integrable_phiWeight h (hφc k) (hφ1 k)) (continuous_anisoDir A) u
  have e1 : ∀ x, conj (w x) * factOp lam κ χ A S c φ (u : E3 → ℂ) x = ∑ k ∈ S,
      conj ((SchwartzMap.smulLeftCLM ℂ (c k) w : 𝓢(E3, ℂ)) x) *
        coefOp (fun _ p => φ k p.1 p.2.1) (anisoWeight lam κ χ) (anisoDir A)
          (u : E3 → ℂ) x := fun x => by
    simp only [factOp, Finset.mul_sum, SchwartzMap.smulLeftCLM_apply_apply (hc _),
      Complex.real_smul, map_mul, Complex.conj_ofReal]
    exact Finset.sum_congr rfl fun k _ => by rw [coefOp, genOp]; simp only [phiWeight]; ring
  simp_rw [e1]
  rw [integral_finsetSum S fun k _ => integrable_conj_mul _ (g := coefOp
    (fun _ p => φ k p.1 p.2.1) (anisoWeight lam κ χ) (anisoDir A) (u : E3 → ℂ)) (hK k)]
  refine (norm_sum_le _ _).trans ?_
  have hW := integral_weight_le h
  have hW0 : 0 ≤ ∫ p, anisoWeight lam κ χ p ∂paramMeasure := integral_nonneg h.weight_nonneg
  have hU := Real.sqrt_nonneg (∫ x, ‖u x‖ ^ 2)
  calc _ ≤ ∑ k ∈ S, 1 * (3 * π ^ 2 / √(lam * κm)) *
        (√(∫ x, ‖u x‖ ^ 2) * (B k * √(∫ x, ‖w x‖ ^ 2))) :=
        Finset.sum_le_sum fun k _ =>
          (norm_integral_coefOp_le _ ((hφc k).comp ((continuous_fst.comp continuous_snd).prodMk
            (continuous_fst.comp (continuous_snd.comp continuous_snd)))) zero_le_one
            (fun _ p => hφ1 k _ _) h.weight_nonneg h.continuous_weight h.integrable_weight
            (continuous_anisoDir A) u _).trans
          (by gcongr; exact sqrt_integral_smulLeft_le (hc k) (hB k) w)
    _ = _ := by
        rw [Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by ring

end AnisoAdm

end MathlibExt.Analysis.Scattering.VariableCoeffFactorizedL2ToH1_3D
