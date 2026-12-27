/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

/-!
# `HabMagBilinSmall` from Lemmas U1 and U2 (Theorem A, assembly)

The magnetic form of MS5 splits as the Step 0 form of `conjPot P = (A, conj g₀, conj g)` against
`zeroPot` plus the `ζ`-term `∑ⱼ 2i conj(ζⱼ) ∫ Aⱼ u v`. The Step 0 part is
`habStepZeroSmall_of_lemmas` (U1 for `A·∇`, U2 for the `q`-type datum `∑ Aⱼ² + conj g₀`,
`conj g`). The `ζ`-term needs `τ |∫ A u v̄| ≤ C ‖A‖ X^{1/2}X^{1/2}` for the FULL `A`: Lemma U1(i)
gives it for `A_{≤2^K}` with `C` independent of `K` (`habU1_full_slobNorm`), and
`∫ A_{≤2^K} u v̄ → ∫ A u v̄` (`tendsto_integral_lpLow`, dominated convergence on the Fourier side),
so no representation of the high part `τ A_{>2^K}` as `q`-type data is needed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D

open MeasureTheory Filter Topology FourierTransform
open scoped SchwartzMap ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

/-- `∫ A_{≤2^K} u v̄ → ∫ A u v̄` as `K → ∞`, for `A ∈ L¹` and Schwartz `u, v`. -/
theorem tendsto_integral_lpLow {A : R3 → ℂ} (hA : Integrable A) (u v : 𝓢(R3, ℂ)) :
    Tendsto (fun K : ℕ => ∫ x, lpLow ((2 : ℝ) ^ K) A x * u x * conj (v x)) atTop
      (𝓝 (∫ x, A x * u x * conj (v x))) := by
  have hu : ∀ x, u x = 𝓕⁻ (⇑(𝓕 u : 𝓢(R3, ℂ))) x := fun x => by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have hv : ∀ x, v x = 𝓕⁻ (⇑(𝓕 v : 𝓢(R3, ℂ))) x := fun x => by
    rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
  have ha := (𝓕 u : 𝓢(R3, ℂ)).integrable (μ := volume)
  have hb := (𝓕 v : 𝓢(R3, ℂ)).integrable (μ := volume)
  have hK : ∀ K : ℕ, (0 : ℝ) < 2 ^ K := fun K => by positivity
  simp_rw [hu, hv]
  have e : ∀ K : ℕ, ∫ x, lpLow ((2 : ℝ) ^ K) A x * 𝓕⁻ (⇑(𝓕 u : 𝓢(R3, ℂ))) x *
      conj (𝓕⁻ (⇑(𝓕 v : 𝓢(R3, ℂ))) x) =
      ∫ p : R3 × R3, (𝓕 u : 𝓢(R3, ℂ)) p.1 * conj ((𝓕 v : 𝓢(R3, ℂ)) p.2) *
        (bumpF (((2 : ℝ) ^ K)⁻¹ • (p.2 - p.1)) * 𝓕 A (p.2 - p.1)) := fun K => by
    rw [integral_mul_fourierInv_conj (integrable_lpLow (hK K) hA) ha hb, fourier_lpLow (hK K) hA]
  simp_rw [e]
  rw [integral_mul_fourierInv_conj hA ha hb]
  have hdom : Integrable (fun p : R3 × R3 =>
      ‖(𝓕 u : 𝓢(R3, ℂ)) p.1‖ * ‖(𝓕 v : 𝓢(R3, ℂ)) p.2‖ * ∫ x, ‖A x‖) (volume.prod volume) :=
    (ha.norm.mul_prod hb.norm).mul_const _
  have hFA : Continuous (𝓕 A) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hA
  have hbc : Continuous bumpF := contDiff_bumpF.continuous
  have hFA_le : ∀ ξ, ‖𝓕 A ξ‖ ≤ ∫ x, ‖A x‖ := fun ξ => Real.norm_fourier_le_integral_norm A ξ
  refine tendsto_integral_of_dominated_convergence _ (fun K => ?_) hdom (fun K => ?_) ?_
  · have hcu : Continuous ⇑(𝓕 u : 𝓢(R3, ℂ)) := (𝓕 u : 𝓢(R3, ℂ)).continuous
    have hcv : Continuous ⇑(𝓕 v : 𝓢(R3, ℂ)) := (𝓕 v : 𝓢(R3, ℂ)).continuous
    refine Continuous.aestronglyMeasurable ?_
    fun_prop
  · refine Eventually.of_forall fun p => ?_
    simp only [norm_mul, RCLike.norm_conj]
    have h1 := norm_bumpF_le (((2 : ℝ) ^ K)⁻¹ • (p.2 - p.1))
    have h2 := hFA_le (p.2 - p.1)
    have h3 : ‖bumpF (((2 : ℝ) ^ K)⁻¹ • (p.2 - p.1))‖ * ‖𝓕 A (p.2 - p.1)‖ ≤ ∫ x, ‖A x‖ :=
      calc _ ≤ 1 * ∫ x, ‖A x‖ := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  · refine Eventually.of_forall fun p => ?_
    refine tendsto_const_nhds.congr' ?_
    have ht := (tendsto_pow_atTop_atTop_of_one_lt
      (one_lt_two : (1 : ℝ) < 2)).eventually_ge_atTop (‖p.2 - p.1‖)
    filter_upwards [ht] with K hK'
    have hb1 : bumpF (((2 : ℝ) ^ K)⁻¹ • (p.2 - p.1)) = 1 := by
      refine bumpF_eq_one ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (hK K).le)]
      exact (inv_mul_le_one₀ (hK K)).2 hK'
    rw [hb1, one_mul]

/-- **Lemma U1(i) for the full `A`**: `τ |∫ A u v̄| ≤ C ‖A‖_{W^{s,3}} X(u)^½ X(v)^½`, the limit
`K → ∞` of `habU1_full_slobNorm` (whose constant does not depend on `K`). -/
theorem habU1_full_tau {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      slobNorm s A ≠ ⊤ → ∀ u v : 𝓢(R3, ℂ),
      ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
        C * slobNorm s A *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habU1_full_slobNorm ha14 ha3 h1 h2 hs1
  refine ⟨C, hC, fun {τ} hτ8 F A hA hS u v => ?_⟩
  have ht := ENNReal.Tendsto.const_mul
    ((continuous_eNorm.tendsto _).comp (tendsto_integral_lpLow hA u v))
    (Or.inr (ENNReal.ofReal_ne_top (r := τ)))
  exact le_of_tendsto' ht fun K => hb hτ8 F hA hS K u v

/-- `P` with `g₀, g` conjugated: `magBilinIntegrand` is the Step 0 form of `conjPot P` against
`zeroPot`, plus the `ζ`-term. -/
def conjPot (P : MagPot) : MagPot := ⟨P.A, fun x => conj (P.g0 x), fun j x => conj (P.g j x)⟩

open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D

theorem magBilinIntegrand_eq (τ : ℝ) (F : HabFrame) (P : MagPot) (u : R3 → ℂ)
    (Du : Fin 3 → R3 → ℂ) (v : R3 → ℂ) (Dv : Fin 3 → R3 → ℂ) (x : R3) :
    magBilinIntegrand τ F P u Du v Dv x = stepZeroIntegrand (conjPot P) zeroPot u Du v Dv x +
      ∑ j, 2 * Complex.I * conj (habZeta τ F j) * ((P.A j x : ℂ) * (u x * v x)) := by
  simp only [magBilinIntegrand, stepZeroIntegrand, conjPot, zeroPot, Fin.sum_univ_three]
  push_cast
  ring

theorem magIntCoeff_conjPot {P : MagPot} (hP : MagIntCoeff P) : MagIntCoeff (conjPot P) :=
  ⟨hP.A, hP.A2, integrable_conj hP.g0, fun j => integrable_conj (hP.g j)⟩

theorem magIntCoeff_zeroPot : MagIntCoeff zeroPot :=
  ⟨fun _ => by simp [zeroPot], fun _ => by simp [zeroPot], by simp [zeroPot],
    fun _ => by simp [zeroPot]⟩

theorem integral_magBilin_split (τ : ℝ) (F : HabFrame) {P : MagPot} (hP : MagIntCoeff P)
    (u v : 𝓢(R3, ℂ)) :
    ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x =
      (∫ x, stepZeroIntegrand (conjPot P) zeroPot u (sGrad u) v (sGrad v) x) +
        ∑ j, 2 * Complex.I * conj (habZeta τ F j) * ∫ x, (P.A j x : ℂ) * (u x * v x) := by
  have h0 := integrable_stepZeroIntegrand (magIntCoeff_conjPot hP) magIntCoeff_zeroPot u v
  have hj : ∀ j, Integrable fun x => (P.A j x : ℂ) * (u x * v x) := fun j =>
    integrable_coeff_mul₂ (hP.A j) u v
  simp_rw [magBilinIntegrand_eq]
  rw [integral_add h0 (integrable_finsetSum _ fun j _ => (hj j).const_mul _),
    integral_finsetSum _ fun j _ => (hj j).const_mul _]
  simp_rw [integral_const_mul]

open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.HabermanBrownCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D

/-- **`HabMagBilinSmall` is a theorem.** From Lemma U1 (the `A·∇` part, and the `ζ`-term through
`habU1_full_tau`) and Lemma U2 (the `q`-type datum `∑ Aⱼ² + conj g₀`, `conj g`): at every frame,
`HabMagBilinSmall τ F P ((ε₀ + CZ ∑ⱼ ‖Aⱼ‖_{W^{s,3}})²)` with `ε₀` the Step 0 constant of
`habStepZeroSmall_of_lemmas` for `(conjPot P, zeroPot)`. On good frames
`ε₀ = 2 CA ∑ ‖Aⱼ‖ + O(1)·τ^{-c}` (plus U2's frame term), so `Z₁ ≤ c₀` follows from smallness of `A` and `τ` large. -/
theorem habMagBilinSmall_of_lemmas {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∃ CZ : ℝ≥0∞, CZ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ →
      ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P : MagPot}, MagIntCoeff P →
      (∀ j, slobNorm s (fun x => (P.A j x : ℂ)) ≠ ⊤) →
      slobNorm t (stepZeroD0 (conjPot P) zeroPot) ≠ ⊤ →
      (∀ j, slobNorm t (fun x => conj (P.g j x)) ≠ ⊤) → ∀ F : HabFrame,
      HabMagBilinSmall τ F P
        ((2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) *
            (slobNorm t (stepZeroD0 (conjPot P) zeroPot) +
              ∑ j, slobNorm t (fun x => conj (P.g j x))) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (fun x => conj (P.g j x)) F) +
          CZ * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) ^ 2) := by
  obtain ⟨CA, hCA, CQ, hCQ, hlem⟩ := habStepZeroSmall_of_lemmas ha14 ha3 h1 h2 hs1 ht0 ht1
  obtain ⟨C, hC, hU⟩ := habU1_full_tau ha14 ha3 h1 h2 hs1
  refine ⟨CA, hCA, CQ, hCQ, 4 * C, ENNReal.mul_ne_top (by simp) hC,
    fun {τ} hτ8 J0 hJ1 hJ2 K hK1 hK2 P hP hA hd0 hg F => ?_⟩
  have hAe : ∀ j, (fun x => ((conjPot P).A j x : ℂ) - (zeroPot.A j x : ℂ)) =
      fun x => (P.A j x : ℂ) := fun j => by funext x; simp [conjPot, zeroPot]
  have hge : ∀ j, (fun x => (conjPot P).g j x - zeroPot.g j x) = fun x => conj (P.g j x) :=
    fun j => by funext x; simp [conjPot, zeroPot]
  have hsz := hlem hτ8 hJ1 hJ2 hK1 hK2 (magIntCoeff_conjPot hP) magIntCoeff_zeroPot
    (fun j => by rw [hAe]; exact hA j) hd0 (fun j => by rw [hge]; exact hg j) F
  simp only [hAe, hge] at hsz
  set ε₀ := 2 * ∑ j, CA * slobNorm s (fun x => (P.A j x : ℂ)) +
    (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) *
      (slobNorm t (stepZeroD0 (conjPot P) zeroPot) + ∑ j, slobNorm t (fun x => conj (P.g j x))) +
    ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (fun x => conj (P.g j x)) F)
  intro u v
  set Xu := habX τ F (1 / 2) u
  set Xv := habX τ F.neg (1 / 2) v
  set M := Xu ^ (1 / 2 : ℝ) * Xv ^ (1 / 2 : ℝ)
  have hM : M ^ 2 = Xu * Xv := by
    simp only [M, mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hS : ‖∫ x, stepZeroIntegrand (conjPot P) zeroPot u (sGrad u) v (sGrad v) x‖ₑ ≤ ε₀ * M := by
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    refine (hsz u v).trans (le_of_eq ?_)
    rw [mul_pow, hM, mul_assoc]
  have hv : habX τ F (1 / 2) (schwartzConj v) = Xv := by
    have := habX_neg_schwartzConj τ F.neg (1 / 2) v
    rwa [habFrame_neg_neg] at this
  have hτ0 : 0 ≤ τ := by linarith
  have hZ : ∀ j, ‖2 * Complex.I * conj (habZeta τ F j) * ∫ x, (P.A j x : ℂ) * (u x * v x)‖ₑ ≤
      4 * C * slobNorm s (fun x => (P.A j x : ℂ)) * M := by
    intro j
    have h := hU hτ8 F (hP.A j) (hA j) u (schwartzConj v)
    rw [hv] at h
    have e : (∫ x, (P.A j x : ℂ) * (u x * v x)) =
        ∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [schwartzConj_apply, Complex.conj_conj]; ring
    have hz : ‖2 * Complex.I * conj (habZeta τ F j)‖ₑ ≤ 4 * ENNReal.ofReal τ := by
      rw [← ofReal_norm, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_I, mul_one]
      have := norm_habZeta_le τ F j
      rw [abs_of_nonneg hτ0] at this
      rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← ENNReal.ofReal_mul (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have : ‖(2 : ℂ)‖ = 2 := by simp
      rw [this]; linarith
    rw [eNorm_mul, e]
    calc ‖2 * Complex.I * conj (habZeta τ F j)‖ₑ *
          ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ
        ≤ 4 * ENNReal.ofReal τ * ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ := by
          gcongr
      _ = 4 * (ENNReal.ofReal τ * ‖∫ x, (P.A j x : ℂ) * u x * conj (schwartzConj v x)‖ₑ) := by
          ring
      _ ≤ 4 * (C * slobNorm s (fun x => (P.A j x : ℂ)) * M) := by gcongr
      _ = _ := by ring
  have hsum : ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ≤
      (ε₀ + 4 * C * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) * M := by
    rw [integral_magBilin_split τ F hP]
    refine (eNorm_add_le _ _).trans ?_
    refine (add_le_add hS ((eNorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hZ j))).trans
      (le_of_eq ?_)
    rw [Finset.mul_sum, ← Finset.sum_mul, ← add_mul]
  calc ‖∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x‖ₑ ^ 2
      ≤ ((ε₀ + 4 * C * ∑ j, slobNorm s (fun x => (P.A j x : ℂ))) * M) ^ 2 := by gcongr
    _ = _ := by rw [mul_pow, hM, ← mul_assoc, mul_assoc (4 : ℝ≥0∞)]

end MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
