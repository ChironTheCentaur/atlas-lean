/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# MS8a-G0: Littlewood–Paley sums of a mean-zero Schwartz kernel are bounded on `W^{σ,3}`

Kill test of the gauge rung (PAPER_STEP Step 5). For a Schwartz kernel `K` with `∫ K = 0` and
`0 < σ < 1`, the dyadic sums `T_S f = ∑_{k ∈ S} dil (2^k) K ∗ f` (`S ⊆ ℤ` finite) satisfy
`slobD σ (T_S f) ≤ C · slobD σ f` with `C` independent of `S` and `f`. With `K = 𝓕⁻¹(ξᵢξⱼ/|ξ|² φ)`
this is the `W^{σ,3}` bound for the double Riesz transform, without Calderón–Zygmund theory.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter
open scoped ENNReal LineDeriv SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. Dyadic sums of `min (x^α) (x^{-β})` -/

/-- The dyadic profile `min (x^α, x^{-β})`. -/
def rzMin (α β x : ℝ) : ℝ := min (x ^ α) (x ^ (-β))

theorem rzMin_nonneg (α β : ℝ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ rzMin α β x :=
  le_min (Real.rpow_nonneg hx _) (Real.rpow_nonneg hx _)

/-- On `[2^j, 2^{j+1})`: the profile is at most `2^{-jβ}` (`j ≥ 0`) or `2^{(j+1)α}`. -/
theorem rzMin_le_of_mem {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {x : ℝ} (j : ℤ)
    (h1 : (2 : ℝ) ^ j ≤ x) (h2 : x < 2 ^ (j + 1)) :
    rzMin α β x ≤
      if 0 ≤ j then ((2 : ℝ) ^ (-β)) ^ j.toNat else ((2 : ℝ) ^ (-α)) ^ (-(j + 1)).toNat := by
  have hx : 0 < x := lt_of_lt_of_le (zpow_pos (by norm_num) _) h1
  split_ifs with hj
  · refine (min_le_right _ _).trans ?_
    have e : ((2 : ℝ) ^ (-β)) ^ j.toNat = ((2 : ℝ) ^ j) ^ (-β) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [show ((j.toNat : ℕ) : ℝ) = (j : ℝ) by exact_mod_cast Int.toNat_of_nonneg hj]; ring
    rw [e]
    exact Real.rpow_le_rpow_of_nonpos (zpow_pos (by norm_num) _) h1 (by linarith)
  · push Not at hj
    refine (min_le_left _ _).trans ?_
    have e : ((2 : ℝ) ^ (-α)) ^ (-(j + 1)).toNat = ((2 : ℝ) ^ (j + 1)) ^ α := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_intCast,
        ← Real.rpow_mul (by norm_num)]
      congr 1
      rw [show (((-(j + 1)).toNat : ℕ) : ℝ) = ((-(j + 1) : ℤ) : ℝ) by
        exact_mod_cast Int.toNat_of_nonneg (by omega)]; push_cast; ring
    rw [e]
    exact Real.rpow_le_rpow hx.le h2.le hα

/-- The dyadic bound function, indexed by the dyadic shell `j`. -/
def rzG (α β : ℝ) (j : ℤ) : ℝ :=
  if 0 ≤ j then ((2 : ℝ) ^ (-β)) ^ j.toNat else ((2 : ℝ) ^ (-α)) ^ (-(j + 1)).toNat

/-- The constant `∑_{j ∈ ℤ} rzG α β j`. -/
def rzMinC (α β : ℝ) : ℝ≥0∞ := ∑' j : ℤ, ENNReal.ofReal (rzG α β j)

theorem rzMinC_ne_top {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) : rzMinC α β ≠ ⊤ := by
  unfold rzMinC
  rw [tsum_of_nat_of_neg_add_one CompleteLattice.summable CompleteLattice.summable]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · have e : ∀ n : ℕ, ENNReal.ofReal (rzG α β n) = ENNReal.ofReal (1 * ((2 : ℝ) ^ (-β)) ^ n) :=
      fun n => by simp [rzG]
    simp_rw [e]
    exact tsum_ofReal_geom_ne_top (by norm_num) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  · have e : ∀ n : ℕ, ENNReal.ofReal (rzG α β (-(n + 1 : ℤ))) =
        ENNReal.ofReal (1 * ((2 : ℝ) ^ (-α)) ^ n) := fun n => by
      have h : ¬ (0 : ℤ) ≤ -(n + 1 : ℤ) := by omega
      simp only [rzG, h, ite_false, one_mul]
      congr 2
      omega
    simp_rw [e]
    exact tsum_ofReal_geom_ne_top (by norm_num) (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))

/-- **Dyadic sums of the profile are bounded**, uniformly in the scale `t` and the finite
set `S`. -/
theorem sum_rzMin_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) {t : ℝ} (ht : 0 < t) (S : Finset ℤ) :
    ∑ k ∈ S, ENNReal.ofReal (rzMin α β ((2 : ℝ) ^ k * t)) ≤ rzMinC α β := by
  obtain ⟨m, hm1, hm2⟩ := exists_mem_Ico_zpow ht (by norm_num : (1 : ℝ) < 2)
  have hb : ∀ k : ℤ, ENNReal.ofReal (rzMin α β ((2 : ℝ) ^ k * t)) ≤
      ENNReal.ofReal (rzG α β (k + m)) := by
    intro k
    refine ENNReal.ofReal_le_ofReal (rzMin_le_of_mem hα hβ (k + m) ?_ ?_)
    · rw [zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hm1 (zpow_pos (by norm_num) _).le
    · rw [show k + m + 1 = k + (m + 1) by ring, zpow_add₀ (by norm_num)]
      exact mul_lt_mul_of_pos_left hm2 (zpow_pos (by norm_num) _)
  calc ∑ k ∈ S, ENNReal.ofReal (rzMin α β ((2 : ℝ) ^ k * t))
      ≤ ∑ k ∈ S, ENNReal.ofReal (rzG α β (k + m)) := Finset.sum_le_sum fun k _ => hb k
    _ ≤ ∑' k : ℤ, ENNReal.ofReal (rzG α β (k + m)) := sum_le_tsum _
    _ = rzMinC α β := (Equiv.addRight m).tsum_eq (fun j => ENNReal.ofReal (rzG α β j))

/-! ## 2. Mean-zero kernels: `L³` norm by translation differences -/

/-- The translation-difference integral `∫ |f(a − z) − f(a)|³ da`. -/
def trD (f : R3 → ℂ) (z : R3) : ℝ≥0∞ := ∫⁻ a, ‖f (a - z) - f a‖ₑ ^ (3 : ℝ)

theorem measurable_trD {f : R3 → ℂ} (hf : Measurable f) : Measurable (trD f) := by
  have hm : Measurable fun q : R3 × R3 => ‖f (q.2 - q.1) - f q.2‖ₑ ^ (3 : ℝ) :=
    ((hf.comp (measurable_snd.sub measurable_fst)).sub (hf.comp measurable_snd)).eNorm.pow_const _
  exact hm.lintegral_prod_right'

/-- `slobD` as an integral of translation differences. -/
theorem slobD_eq_lintegral_trD {f : R3 → ℂ} (hf : Measurable f) (σ : ℝ) :
    slobD σ f = ∫⁻ z, trD f z / ‖z‖ₑ ^ (3 + 3 * σ) := by
  have h1 : ∀ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) =
      ∫⁻ z, ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) / ‖z‖ₑ ^ (3 + 3 * σ) := by
    intro a
    rw [← lintegral_sub_left_eq_self
      (fun b => ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ)) a]
    refine lintegral_congr fun z => ?_
    simp only [sub_sub_cancel]
    rw [← eNorm_neg (f a - f (a - z)), neg_sub]
  have hm : Measurable fun q : R3 × R3 =>
      ‖f (q.1 - q.2) - f q.1‖ₑ ^ (3 : ℝ) / ‖q.2‖ₑ ^ (3 + 3 * σ) :=
    (((hf.comp (measurable_fst.sub measurable_snd)).sub (hf.comp measurable_fst)).eNorm.pow_const
      _).div (measurable_snd.eNorm.pow_const _)
  rw [slobD]
  simp_rw [h1]
  rw [lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_congr fun z => ?_
  have hz : Measurable fun a : R3 => ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) :=
    ((hf.comp (measurable_id.sub measurable_const)).sub hf).eNorm.pow_const _
  simp_rw [trD, div_eq_mul_inv]
  exact lintegral_mul_const _ hz

/-- **Mean-zero Hölder, pointwise.** -/
theorem enorm_convK_rpow_le_of_meanZero {K f : R3 → ℂ} (hK : Measurable K) (hKi : Integrable K)
    (hK0 : ∫ z, K z = 0) (hf : Measurable f) (a : R3)
    (hint : Integrable (fun z => K z * f (a - z))) :
    ‖convK K f a‖ₑ ^ (3 : ℝ) ≤
      (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) := by
  have he : convK K f a = ∫ z, K z * (f (a - z) - f a) := by
    have h2 : ∫ z, K z * f a = 0 := by rw [integral_mul_const, hK0, zero_mul]
    rw [convK, ← sub_zero (∫ z, K z * f (a - z)), ← h2, ← integral_sub hint (hKi.mul_const _)]
    exact integral_congr_ae (Eventually.of_forall fun z => by simp [mul_sub])
  rw [he]
  calc ‖∫ z, K z * (f (a - z) - f a)‖ₑ ^ (3 : ℝ)
      ≤ (∫⁻ z, ‖K z‖ₑ * ‖f (a - z) - f a‖ₑ) ^ (3 : ℝ) := by
        refine ENNReal.rpow_le_rpow ((eNorm_integral_le_lintegral_eNorm _).trans_eq ?_)
          (by norm_num)
        exact lintegral_congr fun z => eNorm_mul _ _
    _ ≤ _ := lintegral_mul_rpow_three_le_weighted _ hK.eNorm.aemeasurable
        ((hf.comp (measurable_const.sub measurable_id)).sub measurable_const).eNorm.aemeasurable

/-- **Mean-zero Hölder in `L³`:** `‖K ∗ f‖₃³ ≤ ‖K‖₁² ∫ |K(z)| trD f z dz`. -/
theorem lintegral_convK_rpow_le_of_meanZero {K f : R3 → ℂ} (hK : Measurable K)
    (hKi : Integrable K) (hK0 : ∫ z, K z = 0) (hf : Measurable f)
    (hint : ∀ a, Integrable (fun z => K z * f (a - z))) :
    ∫⁻ a, ‖convK K f a‖ₑ ^ (3 : ℝ) ≤ (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * trD f z := by
  have hm : Measurable fun q : R3 × R3 => ‖K q.2‖ₑ * ‖f (q.1 - q.2) - f q.1‖ₑ ^ (3 : ℝ) :=
    (hK.comp measurable_snd).eNorm.mul
      (((hf.comp (measurable_fst.sub measurable_snd)).sub
        (hf.comp measurable_fst)).eNorm.pow_const _)
  calc ∫⁻ a, ‖convK K f a‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ a, (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) :=
        lintegral_mono fun a => enorm_convK_rpow_le_of_meanZero hK hKi hK0 hf a (hint a)
    _ = (∫⁻ z, ‖K z‖ₑ) ^ (2 : ℝ) * ∫⁻ z, ‖K z‖ₑ * trD f z := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right',
          lintegral_lintegral_swap hm.aemeasurable]
        congr 1
        refine lintegral_congr fun z => ?_
        have hz : Measurable fun a : R3 => ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) :=
          ((hf.comp (measurable_id.sub measurable_const)).sub hf).eNorm.pow_const _
        rw [trD]; exact lintegral_const_mul (‖K z‖ₑ) hz

/-! ## 3. Mean value in `L³` -/

theorem enorm_sub_shift_le {g : R3 → ℂ} (hg : ContDiff ℝ 1 g) (a h : R3) :
    ‖g (a - h) - g a‖ₑ ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖fderiv ℝ g (a - t • h)‖ₑ * ‖h‖ₑ := by
  have hd : Differentiable ℝ g := hg.differentiable (by norm_num)
  have hc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => g (a - t • h))
      (fderiv ℝ g (a - t • h) (-h)) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => a - t • h) (-h) t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_sub a
    exact (hd _).hasFDerivAt.comp_hasDerivAt t h1
  have hcont : Continuous fun t : ℝ => fderiv ℝ g (a - t • h) (-h) :=
    (hc.comp (continuous_const.sub (continuous_id.smul continuous_const))).clm_apply
      continuous_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable 0 1)
  simp only [one_smul, zero_smul, sub_zero] at hftc
  rw [← hftc, intervalIntegral.integral_of_le zero_le_one]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  rw [← eNorm_neg h]
  exact ContinuousLinearMap.le_opENorm _ _

/-- **Mean value in `L³`:** `trD g h ≤ |h|³ ‖∇g‖₃³`. -/
theorem trD_le_of_contDiff {g : R3 → ℂ} (hg : ContDiff ℝ 1 g) (h : R3) :
    trD g h ≤ ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ a, ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ) := by
  have hc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by norm_num)
  set μ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hμ : μ univ = 1 := by simp [μ]
  have hm : Measurable fun q : R3 × ℝ => ‖fderiv ℝ g (q.1 - q.2 • h)‖ₑ ^ (3 : ℝ) :=
    ((hc.comp (continuous_fst.sub (continuous_snd.smul continuous_const))).measurable).eNorm.pow_const _
  have hpt : ∀ a, ‖g (a - h) - g a‖ₑ ^ (3 : ℝ) ≤
      ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ t, ‖fderiv ℝ g (a - t • h)‖ₑ ^ (3 : ℝ) ∂μ := by
    intro a
    have hG : AEMeasurable (fun t : ℝ => ‖fderiv ℝ g (a - t • h)‖ₑ * ‖h‖ₑ) μ :=
      (((hc.comp (continuous_const.sub (continuous_id.smul continuous_const))).measurable).eNorm.mul
        measurable_const).aemeasurable
    have H := lintegral_mul_rpow_three_le_weighted μ (k := fun _ => (1 : ℝ≥0∞)) aemeasurable_const hG
    simp only [one_mul, lintegral_const, hμ, ENNReal.one_rpow] at H
    calc ‖g (a - h) - g a‖ₑ ^ (3 : ℝ)
        ≤ (∫⁻ t, ‖fderiv ℝ g (a - t • h)‖ₑ * ‖h‖ₑ ∂μ) ^ (3 : ℝ) :=
          ENNReal.rpow_le_rpow (enorm_sub_shift_le hg a h) (by norm_num)
      _ ≤ ∫⁻ t, (‖fderiv ℝ g (a - t • h)‖ₑ * ‖h‖ₑ) ^ (3 : ℝ) ∂μ := H
      _ = ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ t, ‖fderiv ℝ g (a - t • h)‖ₑ ^ (3 : ℝ) ∂μ := by
          rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) eNorm_ne_top)]
          refine lintegral_congr fun t => ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), mul_comm]
  calc trD g h ≤ ∫⁻ a, ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ t, ‖fderiv ℝ g (a - t • h)‖ₑ ^ (3 : ℝ) ∂μ :=
        lintegral_mono hpt
    _ = ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ t, (∫⁻ a, ‖fderiv ℝ g (a - t • h)‖ₑ ^ (3 : ℝ)) ∂μ := by
        rw [lintegral_const_mul _ hm.lintegral_prod_right',
          lintegral_lintegral_swap hm.aemeasurable]
    _ = ‖h‖ₑ ^ (3 : ℝ) * ∫⁻ a, ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ) := by
        congr 1
        simp_rw [lintegral_sub_right_eq_self (fun a => ‖fderiv ℝ g a‖ₑ ^ (3 : ℝ))]
        rw [lintegral_const, hμ, mul_one]

/-! ## 4. One dyadic piece: `L³` norm and gradient by translation differences -/

theorem integral_lineDerivOp_eq_zero (K : 𝓢(R3, ℂ)) (v : R3) :
    ∫ z, (∂_{v} K : 𝓢(R3, ℂ)) z = 0 := by
  have h := congrArg (fun F : 𝓢(R3, ℂ) => F 0) (SchwartzMap.fourier_lineDerivOp_eq K v)
  have ht : (fun x : R3 => inner ℝ x v).HasTemperateGrowth :=
    ((innerSL ℝ).flip v).hasTemperateGrowth
  have h2 : 𝓕 (∂_{v} K : 𝓢(R3, ℂ)) 0 = 0 := by
    simpa [SchwartzMap.smulLeftCLM_apply_apply ht] using h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h2
  simpa using h2

theorem integral_dil (κ : R3 → ℂ) {N : ℝ} (hN : 0 < N) : ∫ z, dil N κ z = ∫ z, κ z := by
  simp only [dil]
  rw [integral_smul, Measure.integral_comp_smul volume κ N, finrank_euclideanSpace_fin,
    abs_of_pos (inv_pos.2 (pow_pos hN 3)), smul_smul, mul_inv_cancel₀ (pow_pos hN 3).ne', one_smul]

theorem lintegral_comp_smul_eq {F : R3 → ℝ≥0∞} (hF : Measurable F) {N : ℝ} (hN : 0 < N) :
    ∫⁻ z, F (N • z) = ENNReal.ofReal (N ^ 3)⁻¹ * ∫⁻ z, F z := by
  have hm : Measurable fun z : R3 => N • z := measurable_const_smul N
  rw [← lintegral_map hF hm, Measure.map_addHaar_smul volume hN.ne', lintegral_smul_measure,
    finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hN 3)), smul_eq_mul]

/-- The operator norm is at most the sum over the coordinate directions. -/
theorem enorm_clm_le_sum (L : R3 →L[ℝ] ℂ) :
    ‖L‖ₑ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ₑ := by
  have hb : ‖L‖ ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ := by
    refine L.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
    have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
      simp
    calc ‖L v‖ = ‖∑ i, v i • L (EuclideanSpace.single i 1)‖ := by
          conv_lhs => rw [hv]
          simp [map_sum]
      _ ≤ ∑ i, ‖v i • L (EuclideanSpace.single i 1)‖ := norm_sum_le _ _
      _ ≤ ∑ i, ‖v‖ * ‖L (EuclideanSpace.single i 1)‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_right (PiLp.norm_apply_le v i) (norm_nonneg _)
      _ = (∑ i, ‖L (EuclideanSpace.single i 1)‖) * ‖v‖ := by rw [Finset.sum_mul]; simp [mul_comm]
  rw [← ofReal_norm]
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hb

/-- The coordinate vectors. -/
abbrev eb (i : Fin 3) : R3 := EuclideanSpace.single i 1

/-- The weight `|K| + ∑ᵢ |∂ᵢ K|`. -/
def rzW (K : 𝓢(R3, ℂ)) (y : R3) : ℝ≥0∞ := ‖K y‖ₑ + ∑ i, ‖(∂_{eb i} K : 𝓢(R3, ℂ)) y‖ₑ

/-- The dilated weight `N³ W(N z)`. -/
def rzWd (K : 𝓢(R3, ℂ)) (N : ℝ) (z : R3) : ℝ≥0∞ := ENNReal.ofReal (N ^ 3) * rzW K (N • z)

/-- `∫ W`. -/
def rzM (K : 𝓢(R3, ℂ)) : ℝ≥0∞ := ∫⁻ y, rzW K y

theorem continuous_rzW (K : 𝓢(R3, ℂ)) : Continuous (rzW K) :=
  K.continuous.eNorm.add (continuous_finsetSum _ fun _i _ => (SchwartzMap.continuous _).eNorm)

theorem measurable_rzW (K : 𝓢(R3, ℂ)) : Measurable (rzW K) := (continuous_rzW K).measurable

theorem measurable_rzWd (K : 𝓢(R3, ℂ)) (N : ℝ) : Measurable (rzWd K N) :=
  measurable_const.mul ((measurable_rzW K).comp (measurable_const_smul N))

theorem lintegral_enorm_schwartz_ne_top (κ : 𝓢(R3, ℂ)) : ∫⁻ y, ‖κ y‖ₑ ≠ ⊤ :=
  κ.integrable.2.ne

theorem rzM_ne_top (K : 𝓢(R3, ℂ)) : rzM K ≠ ⊤ := by
  unfold rzM rzW
  rw [lintegral_add_left K.continuous.measurable.eNorm,
    lintegral_finsetSum _ fun i _ => (SchwartzMap.continuous _).measurable.eNorm]
  exact ENNReal.add_ne_top.2 ⟨lintegral_enorm_schwartz_ne_top K,
    ENNReal.sum_ne_top.2 fun i _ => lintegral_enorm_schwartz_ne_top _⟩

theorem lintegral_rzWd (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) : ∫⁻ z, rzWd K N z = rzM K := by
  unfold rzWd
  rw [lintegral_const_mul _ (show Measurable fun z : R3 => rzW K (N • z) from
      (measurable_rzW K).comp (measurable_const_smul N)),
    lintegral_comp_smul_eq (measurable_rzW K) hN, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos hN 3).ne', ENNReal.ofReal_one, one_mul, rzM]

theorem enorm_dil_le_rzWd (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) (z : R3) :
    ‖dil N K z‖ₑ ≤ rzWd K N z := by
  rw [dil, eNorm_smul, rzWd, ← ofReal_norm, Real.norm_of_nonneg (pow_pos hN 3).le]
  exact mul_le_mul_right (le_self_add) _

theorem enorm_dil_lineDeriv_le_rzWd (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) (i : Fin 3) (z : R3) :
    ‖dil N ⇑(∂_{eb i} K : 𝓢(R3, ℂ)) z‖ₑ ≤ rzWd K N z := by
  rw [dil, eNorm_smul, rzWd, ← ofReal_norm, Real.norm_of_nonneg (pow_pos hN 3).le]
  refine mul_le_mul_right ?_ _
  exact (Finset.single_le_sum (f := fun i => ‖(∂_{eb i} K : 𝓢(R3, ℂ)) (N • z)‖ₑ)
    (fun _ _ => bot_le) (Finset.mem_univ i)).trans le_add_self

/-- Mean-zero Hölder for one dilated Schwartz piece, with the weight `rzWd`. -/
theorem lintegral_convK_dil_rpow_le_aux (K κ : 𝓢(R3, ℂ)) (hκ0 : ∫ z, κ z = 0) {N : ℝ}
    (hN : 0 < N) (hw : ∀ z, ‖dil N κ z‖ₑ ≤ rzWd K N z) {f : R3 → ℂ} (hf : Integrable f)
    (hfm : Measurable f) :
    ∫⁻ a, ‖convK (dil N κ) f a‖ₑ ^ (3 : ℝ) ≤ rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z := by
  have hi : Integrable (dil N κ) := ((κ.integrable).comp_smul hN.ne').smul (N ^ 3)
  refine (lintegral_convK_rpow_le_of_meanZero (measurable_dil κ N) hi
    (by rw [integral_dil _ hN, hκ0]) hfm (integrable_dil_mul κ hN hf)).trans ?_
  have h1 : ∫⁻ z, ‖dil N κ z‖ₑ ≤ rzM K := (lintegral_mono hw).trans_eq (lintegral_rzWd K hN)
  gcongr with z
  exact hw z

theorem lintegral_convK_dil_rpow_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    ∫⁻ a, ‖convK (dil N K) f a‖ₑ ^ (3 : ℝ) ≤ rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z :=
  lintegral_convK_dil_rpow_le_aux K K hK0 hN (enorm_dil_le_rzWd K hN) hf hfm

theorem lintegral_fderiv_convK_dil_rpow_le (K : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    ∫⁻ a, ‖fderiv ℝ (convK (dil N K) f) a‖ₑ ^ (3 : ℝ) ≤
      27 * ENNReal.ofReal N ^ (3 : ℝ) * (rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z) := by
  set B := rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z
  set c : Fin 3 → R3 → ℂ := fun i => convK (dil N ⇑(∂_{eb i} K : 𝓢(R3, ℂ))) f
  have hcm : ∀ i, Measurable (c i) := fun i =>
    (continuous_convK_dil (∂_{eb i} K : 𝓢(R3, ℂ)) hN hf).measurable
  have hN' : ‖((N : ℝ) : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  have hpt : ∀ a, ‖fderiv ℝ (convK (dil N K) f) a‖ₑ ^ (3 : ℝ) ≤
      9 * ∑ i, ENNReal.ofReal N ^ (3 : ℝ) * ‖c i a‖ₑ ^ (3 : ℝ) := by
    intro a
    have h1 : ‖fderiv ℝ (convK (dil N K) f) a‖ₑ ≤ ∑ i, ENNReal.ofReal N * ‖c i a‖ₑ := by
      refine (enorm_clm_le_sum _).trans_eq (Finset.sum_congr rfl fun i _ => ?_)
      rw [fderiv_convK_dil_apply K hN hf a (eb i), eNorm_mul, hN']
    calc ‖fderiv ℝ (convK (dil N K) f) a‖ₑ ^ (3 : ℝ)
        ≤ (∑ i, ENNReal.ofReal N * ‖c i a‖ₑ) ^ (3 : ℝ) := ENNReal.rpow_le_rpow h1 (by norm_num)
      _ ≤ (Finset.univ.card : ℝ≥0∞) ^ ((3 : ℝ) - 1) *
            ∑ i, (ENNReal.ofReal N * ‖c i a‖ₑ) ^ (3 : ℝ) :=
          ENNReal.rpow_sum_le_const_mul_sum_rpow _ _ (by norm_num)
      _ = 9 * ∑ i, ENNReal.ofReal N ^ (3 : ℝ) * ‖c i a‖ₑ ^ (3 : ℝ) := by
          congr 1
          · rw [Finset.card_univ, Fintype.card_fin, show (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) by norm_num,
              ENNReal.rpow_natCast]; norm_num
          · exact Finset.sum_congr rfl fun i _ => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
  calc ∫⁻ a, ‖fderiv ℝ (convK (dil N K) f) a‖ₑ ^ (3 : ℝ)
      ≤ ∫⁻ a, 9 * ∑ i, ENNReal.ofReal N ^ (3 : ℝ) * ‖c i a‖ₑ ^ (3 : ℝ) := lintegral_mono hpt
    _ = 9 * (ENNReal.ofReal N ^ (3 : ℝ) * ∑ i, ∫⁻ a, ‖c i a‖ₑ ^ (3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num), lintegral_finsetSum
          (f := fun i a => ENNReal.ofReal N ^ (3 : ℝ) * ‖c i a‖ₑ ^ (3 : ℝ)) _ fun i _ =>
          measurable_const.mul ((hcm i).eNorm.pow_const _)]
        congr 1
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ =>
          lintegral_const_mul _ ((hcm i).eNorm.pow_const _)
    _ ≤ 9 * (ENNReal.ofReal N ^ (3 : ℝ) * ∑ _i : Fin 3, B) := by
        gcongr with i
        exact lintegral_convK_dil_rpow_le_aux K _ (integral_lineDerivOp_eq_zero K _) hN
          (enorm_dil_lineDeriv_le_rzWd K hN i) hf hfm
    _ = 27 * ENNReal.ofReal N ^ (3 : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ## 5. One dyadic piece: translation differences -/

theorem trD_le_eight {g : R3 → ℂ} (hg : Measurable g) (h : R3) :
    trD g h ≤ 8 * ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ) := by
  have hm : Measurable fun a : R3 => ‖g a‖ₑ ^ (3 : ℝ) := hg.eNorm.pow_const _
  calc trD g h ≤ ∫⁻ a, 4 * (‖g (a - h)‖ₑ ^ (3 : ℝ) + ‖g a‖ₑ ^ (3 : ℝ)) := by
        refine lintegral_mono fun a => ?_
        have := enorm_add_rpow_le (g (a - h)) (-g a)
        rwa [eNorm_neg, ← sub_eq_add_neg] at this
    _ = 4 * ((∫⁻ a, ‖g (a - h)‖ₑ ^ (3 : ℝ)) + ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ)) := by
        rw [lintegral_const_mul' _ _ (by norm_num),
          lintegral_add_right _ hm]
    _ = 8 * ∫⁻ a, ‖g a‖ₑ ^ (3 : ℝ) := by
        rw [lintegral_sub_right_eq_self (fun a => ‖g a‖ₑ ^ (3 : ℝ)) h, ← two_mul, ← mul_assoc]
        norm_num

/-- **One piece:** `trD (dil N K ∗ f) h ≤ 27 min(1, N|h|)³ ‖W‖₁² ∫ W_N trD f`. -/
theorem trD_convK_dil_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (h : R3) :
    trD (convK (dil N K) f) h ≤ 27 * ENNReal.ofReal (min 1 (N * ‖h‖)) ^ (3 : ℝ) *
      (rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z) := by
  set B := rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z
  have hg : ContDiff ℝ 1 (convK (dil N K) f) :=
    (contDiff_convK_dil hN hf K).of_le (by exact_mod_cast le_top)
  rcases le_total (N * ‖h‖) 1 with h1 | h1
  · rw [min_eq_right h1]
    refine (trD_le_of_contDiff hg h).trans ?_
    refine (mul_le_mul_right (lintegral_fderiv_convK_dil_rpow_le K hN hf hfm) _).trans_eq ?_
    rw [← ofReal_norm, ENNReal.ofReal_mul hN.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    ring
  · rw [min_eq_left h1, ENNReal.ofReal_one, ENNReal.one_rpow, mul_one]
    refine (trD_le_eight (continuous_convK_dil K hN hf).measurable h).trans ?_
    calc 8 * ∫⁻ a, ‖convK (dil N K) f a‖ₑ ^ (3 : ℝ) ≤ 8 * B :=
          mul_le_mul_right (lintegral_convK_dil_rpow_le K hK0 hN hf hfm) _
      _ ≤ 27 * B := mul_le_mul_left (by norm_num) _

/-! ## 6. Decay of the weight, and the scale-invariant constants -/

/-- Sup and `‖·‖⁷`-sup bounds of `K` and its first derivatives. -/
def rzB (K : 𝓢(R3, ℂ)) : ℝ :=
  (SchwartzMap.seminorm ℝ 0 0 K + SchwartzMap.seminorm ℝ 7 0 K) +
    ∑ i, (SchwartzMap.seminorm ℝ 0 0 (∂_{eb i} K : 𝓢(R3, ℂ)) +
      SchwartzMap.seminorm ℝ 7 0 (∂_{eb i} K : 𝓢(R3, ℂ)))

theorem norm_le_rzB_aux (κ : 𝓢(R3, ℂ)) (y : R3) :
    ‖κ y‖ ≤ 2 ^ 7 * (SchwartzMap.seminorm ℝ 0 0 κ + SchwartzMap.seminorm ℝ 7 0 κ) *
      ((1 + ‖y‖) ^ 7)⁻¹ := by
  have h0 := SchwartzMap.norm_le_seminorm ℝ κ y
  have h7 := SchwartzMap.norm_pow_mul_le_seminorm ℝ κ 7 y
  have hp : 0 < (1 + ‖y‖) ^ 7 := by positivity
  have hb : (1 + ‖y‖) ^ 7 ≤ 2 ^ 7 * (1 + ‖y‖ ^ 7) := by
    rcases le_total ‖y‖ 1 with hy | hy
    · calc (1 + ‖y‖) ^ 7 ≤ 2 ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
        _ ≤ 2 ^ 7 * (1 + ‖y‖ ^ 7) := by nlinarith [pow_nonneg (norm_nonneg y) 7]
    · calc (1 + ‖y‖) ^ 7 ≤ (2 * ‖y‖) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
        _ = 2 ^ 7 * ‖y‖ ^ 7 := by ring
        _ ≤ 2 ^ 7 * (1 + ‖y‖ ^ 7) := by nlinarith
  rw [le_mul_inv_iff₀ hp]
  calc ‖κ y‖ * (1 + ‖y‖) ^ 7 ≤ ‖κ y‖ * (2 ^ 7 * (1 + ‖y‖ ^ 7)) :=
        mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = 2 ^ 7 * (‖κ y‖ + ‖y‖ ^ 7 * ‖κ y‖) := by ring
    _ ≤ _ := by nlinarith

theorem rzW_le (K : 𝓢(R3, ℂ)) (y : R3) :
    rzW K y ≤ ENNReal.ofReal (2 ^ 7 * rzB K * ((1 + ‖y‖) ^ 7)⁻¹) := by
  have hq : 0 ≤ ((1 + ‖y‖) ^ 7)⁻¹ := by positivity
  unfold rzW rzB
  simp_rw [← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => norm_nonneg _),
    ← ENNReal.ofReal_add (norm_nonneg _) (Finset.sum_nonneg fun i _ => norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have := norm_le_rzB_aux K y
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    norm_le_rzB_aux (∂_{eb i} K : 𝓢(R3, ℂ)) y
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hs
  nlinarith

/-- The weight profile in dyadic form. -/
theorem dyadic_weight_le {σ N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    N ^ (3 * σ) * N ^ 3 * ((1 + N * t) ^ 7)⁻¹ ≤
      t ^ (-(3 + 3 * σ)) * rzMin (3 + 3 * σ) (4 - 3 * σ) (N * t) := by
  set x := N * t with hx
  have hx0 : 0 < x := mul_pos hN ht
  set α := 3 + 3 * σ
  have hNα : N ^ (3 * σ) * N ^ 3 = N ^ α := by
    rw [show α = 3 * σ + (3 : ℕ) by push_cast; ring, Real.rpow_add hN, Real.rpow_natCast]
  have h1 : t ^ (-α) * x ^ α = N ^ α := by
    rw [hx, Real.mul_rpow hN.le ht.le, Real.rpow_neg ht.le]
    field_simp
  have h2 : x ^ (-(4 - 3 * σ)) = x ^ α * x ^ (-7 : ℝ) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hmin : t ^ (-α) * rzMin α (4 - 3 * σ) x = N ^ α * min 1 (x ^ (-7 : ℝ)) := by
    rw [rzMin, h2, mul_min_of_nonneg _ _ (Real.rpow_nonneg ht.le _), ← mul_assoc, h1,
      mul_min_of_nonneg _ _ (Real.rpow_nonneg hN.le _), mul_one]
  rw [hNα, hmin]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Real.rpow_nonneg hN.le _)
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
  · rw [Real.rpow_neg hx0.le, show ((7 : ℝ)) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact inv_anti₀ (pow_pos hx0 7) (pow_le_pow_left₀ hx0.le (by linarith) 7)

/-- The cut-off profile `min(1, N t)` split as `t^σ · profile · N^σ`. -/
theorem min_one_eq_profile {σ N t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    min 1 (N * t) = t ^ σ * rzMin (1 - σ) σ (N * t) * N ^ σ := by
  set x := N * t with hx
  have hx0 : 0 < x := mul_pos hN ht
  have e : t ^ σ * rzMin (1 - σ) σ x * N ^ σ = x ^ σ * rzMin (1 - σ) σ x := by
    rw [hx, Real.mul_rpow hN.le ht.le]; ring
  rw [e, rzMin, mul_min_of_nonneg _ _ (Real.rpow_nonneg hx0.le _), ← Real.rpow_add hx0,
    ← Real.rpow_add hx0, show σ + (1 - σ) = 1 by ring, show σ + -σ = 0 by ring, Real.rpow_one,
    Real.rpow_zero, min_comm]

theorem measurable_rzMin (α β : ℝ) : Measurable (rzMin α β) :=
  (measurable_id.pow_const _).min (measurable_id.pow_const _)

/-- The scale-invariant integral `∫ |u|⁻³ min(|u|^{1-σ}, |u|^{-σ}) du`. -/
def rzI (σ : ℝ) : ℝ≥0∞ := ∫⁻ u : R3, ENNReal.ofReal (‖u‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖u‖)

theorem measurable_rzI_integrand (σ : ℝ) :
    Measurable fun u : R3 => ENNReal.ofReal (‖u‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖u‖) :=
  ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const _).mul
    ((measurable_rzMin _ _).comp measurable_norm))

theorem rzI_ne_top {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : rzI σ ≠ ⊤ := by
  have hdim : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  have hle : ∀ u : R3, ENNReal.ofReal (‖u‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖u‖) ≤
      (Metric.ball (0 : R3) 1).indicator (fun u => ENNReal.ofReal (‖u‖ ^ (-(2 + σ)))) u +
        ENNReal.ofReal (2 ^ (3 + σ) * (1 + ‖u‖) ^ (-(3 + σ))) := by
    intro u
    rcases (norm_nonneg u).eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by norm_num), zero_mul, ENNReal.ofReal_zero]; exact bot_le
    by_cases hu : ‖u‖ < 1
    · rw [indicator_of_mem (mem_ball_zero_iff.2 hu)]
      refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
      calc ‖u‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖u‖ ≤ ‖u‖ ^ (-3 : ℝ) * ‖u‖ ^ (1 - σ) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.rpow_nonneg hpos.le _)
        _ = ‖u‖ ^ (-(2 + σ)) := by rw [← Real.rpow_add hpos]; congr 1; ring
    · push Not at hu
      rw [indicator_of_notMem (fun h => absurd (mem_ball_zero_iff.1 h) (not_lt.2 hu)), zero_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < 1 + ‖u‖ := by linarith
      calc ‖u‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖u‖ ≤ ‖u‖ ^ (-3 : ℝ) * ‖u‖ ^ (-σ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.rpow_nonneg hpos.le _)
        _ = ‖u‖ ^ (-(3 + σ)) := by rw [← Real.rpow_add hpos]; congr 1; ring
        _ ≤ (2⁻¹ * (1 + ‖u‖)) ^ (-(3 + σ)) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = 2 ^ (3 + σ) * (1 + ‖u‖) ^ (-(3 + σ)) := by
            rw [Real.mul_rpow (by norm_num) h1.le, Real.inv_rpow (by norm_num),
              Real.rpow_neg (by norm_num), inv_inv]
  refine ne_top_of_le_ne_top ?_ (lintegral_mono hle)
  rw [lintegral_add_left ((Measurable.indicator (by fun_prop) measurableSet_ball))]
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  · rw [lintegral_indicator measurableSet_ball]
    have hi : IntegrableOn (fun u : R3 => ‖u‖ ^ (-(2 + σ))) (Metric.ball 0 1) := by
      refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2 + σ) (by rw [hdim]; norm_num)
        (by rw [hdim]; push_cast; linarith) (Filter.Eventually.of_forall fun u => ?_)
        (measurable_norm.pow_const _).aestronglyMeasurable
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), one_mul]
    exact (hi.lintegral_lt_top).ne
  · have hfin := finite_integral_one_add_norm (μ := (volume : Measure R3)) (r := 3 + σ)
      (by rw [hdim]; push_cast; linarith)
    have e : ∀ u : R3, ENNReal.ofReal (2 ^ (3 + σ) * (1 + ‖u‖) ^ (-(3 + σ))) =
        ENNReal.ofReal (2 ^ (3 + σ)) * ENNReal.ofReal ((1 + ‖u‖) ^ (-(3 + σ))) := fun u => by
      rw [ENNReal.ofReal_mul (by positivity)]
    simp_rw [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne

/-- Scale invariance of `rzI`. -/
theorem lintegral_profile_scale (σ : ℝ) {N : ℝ} (hN : 0 < N) :
    ∫⁻ h : R3, ENNReal.ofReal (‖h‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ (N * ‖h‖)) = rzI σ := by
  have hc : ENNReal.ofReal (N ^ 3)⁻¹ ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hpt : ∀ h : R3, ENNReal.ofReal (‖N • h‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ‖N • h‖) =
      ENNReal.ofReal (N ^ 3)⁻¹ * ENNReal.ofReal (‖h‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ (N * ‖h‖)) := by
    intro h
    rw [norm_smul, Real.norm_of_nonneg hN.le, Real.mul_rpow hN.le (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.rpow_neg hN.le, show ((3 : ℝ)) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  have key := lintegral_comp_smul_eq (measurable_rzI_integrand σ) hN
  simp_rw [hpt] at key
  rw [lintegral_const_mul _ ?_] at key
  · exact (ENNReal.mul_right_inj hc ENNReal.ofReal_ne_top).1 key
  · exact ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const _).mul
      ((measurable_rzMin _ _).comp (measurable_const.mul measurable_norm)))

/-! ## 7. The dyadic sum -/

/-- The dyadic sum `T_S f = ∑_{k ∈ S} dil (2^k) K ∗ f`. -/
def rzT (K : 𝓢(R3, ℂ)) (S : Finset ℤ) (f : R3 → ℂ) (a : R3) : ℂ :=
  ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a

theorem trD_eq_eLpNorm {g : R3 → ℂ} (hg : Measurable g) (h : R3) :
    trD g h = eLpNorm (fun a => g (a - h) - g a) 3 volume ^ (3 : ℝ) := by
  have hm : AEStronglyMeasurable (fun a => g (a - h) - g a) volume :=
    ((hg.comp (measurable_id.sub measurable_const)).sub hg).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hm, ← ENNReal.rpow_mul]
  simp [trD]

/-- **Minkowski** for `trD` of a finite sum. -/
theorem trD_sum_le {ι : Type*} (S : Finset ι) {g : ι → R3 → ℂ} (hg : ∀ i, Measurable (g i))
    (h : R3) :
    trD (fun a => ∑ i ∈ S, g i a) h ≤ (∑ i ∈ S, trD (g i) h ^ (1 / 3 : ℝ)) ^ (3 : ℝ) := by
  rw [trD_eq_eLpNorm (Finset.measurable_fun_sum S fun i _ => hg i) h]
  have he : (fun a => ∑ i ∈ S, g i (a - h) - ∑ i ∈ S, g i a) =
      ∑ i ∈ S, (fun a => g i (a - h) - g i a) := by
    funext a; rw [Finset.sum_apply, ← Finset.sum_sub_distrib]
  rw [he]
  refine ENNReal.rpow_le_rpow ((eLpNorm_sum_le (by norm_num)).trans_eq
    (Finset.sum_congr rfl fun i _ => ?_)) (by norm_num)
  rw [trD_eq_eLpNorm (hg i), ← ENNReal.rpow_mul]; norm_num

/-- **Discrete Hölder**, cubed: `(∑ c d)³ ≤ (∑ c)² ∑ c d³`. -/
theorem finset_sum_mul_rpow_three_le {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [DiscreteMeasurableSpace ι] (S : Finset ι) (c d : ι → ℝ≥0∞) :
    (∑ i ∈ S, c i * d i) ^ (3 : ℝ) ≤ (∑ i ∈ S, c i) ^ (2 : ℝ) * ∑ i ∈ S, c i * d i ^ (3 : ℝ) := by
  set μ : Measure ι := ∑ i ∈ S, Measure.dirac i
  have hμ : ∀ F : ι → ℝ≥0∞, ∫⁻ i, F i ∂μ = ∑ i ∈ S, F i := fun F => by
    rw [lintegral_finsetSum_measure]
    exact Finset.sum_congr rfl fun i _ => lintegral_dirac i F
  have H := lintegral_mul_rpow_three_le_weighted μ (k := c) (g := d)
    (Measurable.of_discrete).aemeasurable (Measurable.of_discrete).aemeasurable
  rwa [hμ, hμ, hμ] at H

theorem real_comb {t σ r : ℝ} (ht : 0 < t) :
    (t ^ (3 + 3 * σ))⁻¹ * ((t ^ σ) ^ (2 : ℝ) * (t ^ σ * r)) = t ^ (-3 : ℝ) * r := by
  rw [← Real.rpow_neg ht.le, ← Real.rpow_mul ht.le, ← mul_assoc, ← mul_assoc,
    ← Real.rpow_add ht, ← Real.rpow_add ht]
  congr 2; ring

theorem trD_self_zero (g : R3 → ℂ) : trD g 0 = 0 := by simp [trD]

/-- The `k`-th coefficient `‖W‖₁² ∫ W_{2^k} trD f`. -/
def rzE (K : 𝓢(R3, ℂ)) (f : R3 → ℂ) (k : ℤ) : ℝ≥0∞ :=
  rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K ((2 : ℝ) ^ k) z * trD f z

theorem three_mul_rpow_third (m B : ℝ≥0∞) :
    (27 * m ^ (3 : ℝ) * B) ^ (1 / 3 : ℝ) = 3 * m * B ^ (1 / 3 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_mul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, ENNReal.rpow_one]
  congr 2
  rw [show (27 : ℝ≥0∞) = 3 ^ (3 : ℝ) by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num,
    ← ENNReal.rpow_mul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, ENNReal.rpow_one]

/-- **Pointwise in `h`**: the translation difference of the dyadic sum, over `|h|^{3+3σ}`. -/
theorem trD_rzT_div_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (h : R3) :
    trD (rzT K S f) h / ‖h‖ₑ ^ (3 + 3 * σ) ≤ 27 * rzMinC (1 - σ) σ ^ (2 : ℝ) *
      ∑ k ∈ S, ENNReal.ofReal (‖h‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ((2 : ℝ) ^ k * ‖h‖)) *
        (ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) * rzE K f k) := by
  rcases (norm_nonneg h).eq_or_lt with h0 | ht
  · rw [norm_eq_zero.1 h0.symm, trD_self_zero, ENNReal.zero_div]; exact bot_le
  set t := ‖h‖
  set N : ℤ → ℝ := fun k => (2 : ℝ) ^ k
  have hN : ∀ k, 0 < N k := fun k => zpow_pos (by norm_num) k
  set c : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (t ^ σ * rzMin (1 - σ) σ (N k * t))
  set d : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (N k ^ σ) * rzE K f k ^ (1 / 3 : ℝ)
  have hg : ∀ k : ℤ, Measurable (convK (dil (N k) K) f) := fun k =>
    (continuous_convK_dil K (hN k) hf).measurable
  -- step 1-3: each piece
  have hpiece : ∀ k, trD (convK (dil (N k) K) f) h ^ (1 / 3 : ℝ) ≤ 3 * (c k * d k) := by
    intro k
    refine (ENNReal.rpow_le_rpow (trD_convK_dil_le K hK0 (hN k) hf hfm h)
      (by norm_num)).trans_eq ?_
    rw [three_mul_rpow_third, min_one_eq_profile (σ := σ) (hN k) ht,
      ENNReal.ofReal_mul (by have := rzMin_nonneg (1 - σ) σ (mul_pos (hN k) ht).le; positivity)]
    simp only [c, d, rzE]
    ring
  have hsum : trD (rzT K S f) h ≤ 27 * (∑ k ∈ S, c k * d k) ^ (3 : ℝ) := by
    have h1 := trD_sum_le S hg h
    refine h1.trans ?_
    calc (∑ k ∈ S, trD (convK (dil (N k) K) f) h ^ (1 / 3 : ℝ)) ^ (3 : ℝ)
        ≤ (3 * ∑ k ∈ S, c k * d k) ^ (3 : ℝ) := by
          rw [Finset.mul_sum]
          exact ENNReal.rpow_le_rpow (Finset.sum_le_sum fun k _ => hpiece k) (by norm_num)
      _ = 27 * (∑ k ∈ S, c k * d k) ^ (3 : ℝ) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
          congr 1
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]; norm_num
  -- step 4: Hölder
  have hc : ∑ k ∈ S, c k ≤ ENNReal.ofReal (t ^ σ) * rzMinC (1 - σ) σ := by
    simp only [c]
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg ht.le σ)]
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (sum_rzMin_le (α := 1 - σ) (by linarith) hσ0.le ht S) _
  have hd : ∀ k, d k ^ (3 : ℝ) = ENNReal.ofReal (N k ^ σ) ^ (3 : ℝ) * rzE K f k := fun k => by
    simp only [d]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
  have hH := finset_sum_mul_rpow_three_le S c d
  -- step 5: divide by |h|^p
  have htp : ‖h‖ₑ ^ (3 + 3 * σ) = ENNReal.ofReal (t ^ (3 + 3 * σ)) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
  have htp0 : 0 < t ^ (3 + 3 * σ) := Real.rpow_pos_of_pos ht _
  have hcomb : ∀ k, ENNReal.ofReal (t ^ σ) ^ (2 : ℝ) * c k / ENNReal.ofReal (t ^ (3 + 3 * σ)) =
      ENNReal.ofReal (t ^ (-3 : ℝ) * rzMin (1 - σ) σ (N k * t)) := by
    intro k
    have hr := rzMin_nonneg (1 - σ) σ (mul_pos (hN k) ht).le
    simp only [c]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg ht.le _) (by norm_num),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.div_eq_inv_mul,
      ← ENNReal.ofReal_inv_of_pos htp0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    exact real_comb ht
  rw [htp]
  calc trD (rzT K S f) h / ENNReal.ofReal (t ^ (3 + 3 * σ))
      ≤ 27 * ((ENNReal.ofReal (t ^ σ) * rzMinC (1 - σ) σ) ^ (2 : ℝ) *
          ∑ k ∈ S, c k * d k ^ (3 : ℝ)) / ENNReal.ofReal (t ^ (3 + 3 * σ)) := by
        refine ENNReal.div_le_div_right ?_ _
        refine hsum.trans (mul_le_mul_right (hH.trans ?_) _)
        exact mul_le_mul_left (ENNReal.rpow_le_rpow hc (by norm_num)) _
    _ = 27 * rzMinC (1 - σ) σ ^ (2 : ℝ) * ∑ k ∈ S,
          (ENNReal.ofReal (t ^ σ) ^ (2 : ℝ) * c k / ENNReal.ofReal (t ^ (3 + 3 * σ))) *
            d k ^ (3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
        simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
    _ = _ := by
        refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
        rw [hcomb, hd]

theorem rzB_nonneg (K : 𝓢(R3, ℂ)) : 0 ≤ rzB K := by
  unfold rzB
  have := fun κ : 𝓢(R3, ℂ) => add_nonneg (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) κ)
    (apply_nonneg (SchwartzMap.seminorm ℝ 7 0) κ)
  exact add_nonneg (this K) (Finset.sum_nonneg fun i _ => this _)

/-- **The dyadic weight sum** `∑ₖ 2^{3kσ} W_{2^k}(z) ≲ |z|^{-3-3σ}`. -/
theorem sum_rzWd_le (K : 𝓢(R3, ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (S : Finset ℤ) {z : R3}
    (hz : z ≠ 0) :
    ∑ k ∈ S, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) * rzWd K ((2 : ℝ) ^ k) z ≤
      ENNReal.ofReal (2 ^ 7 * rzB K) * rzMinC (3 + 3 * σ) (4 - 3 * σ) *
        ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * σ))) := by
  have ht : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hB := rzB_nonneg K
  have hterm : ∀ k : ℤ, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) * rzWd K ((2 : ℝ) ^ k) z ≤
      ENNReal.ofReal (2 ^ 7 * rzB K) * (ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * σ))) *
        ENNReal.ofReal (rzMin (3 + 3 * σ) (4 - 3 * σ) ((2 : ℝ) ^ k * ‖z‖))) := by
    intro k
    set N : ℝ := (2 : ℝ) ^ k
    have hN : 0 < N := zpow_pos (by norm_num) k
    have hw := rzW_le K (N • z)
    rw [norm_smul, Real.norm_of_nonneg hN.le] at hw
    have hr := rzMin_nonneg (3 + 3 * σ) (4 - 3 * σ) (mul_pos hN ht).le
    calc ENNReal.ofReal (N ^ σ) ^ (3 : ℝ) * rzWd K N z
        ≤ ENNReal.ofReal (N ^ σ) ^ (3 : ℝ) * (ENNReal.ofReal (N ^ 3) *
            ENNReal.ofReal (2 ^ 7 * rzB K * ((1 + N * ‖z‖) ^ 7)⁻¹)) :=
          mul_le_mul_right (mul_le_mul_right hw _) _
      _ = ENNReal.ofReal (2 ^ 7 * rzB K * (N ^ (3 * σ) * N ^ 3 * ((1 + N * ‖z‖) ^ 7)⁻¹)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hN.le _) (by norm_num),
            ← Real.rpow_mul hN.le, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1; rw [mul_comm σ 3]; ring
      _ ≤ ENNReal.ofReal (2 ^ 7 * rzB K * (‖z‖ ^ (-(3 + 3 * σ)) *
            rzMin (3 + 3 * σ) (4 - 3 * σ) (N * ‖z‖))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (dyadic_weight_le hN ht)
            (by positivity))
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _)]
  refine (Finset.sum_le_sum fun k _ => hterm k).trans ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, mul_assoc, mul_comm (rzMinC _ _)]
  exact mul_le_mul_right (mul_le_mul_right
    (sum_rzMin_le (by linarith) (by linarith) ht S) _) _

/-- The constant of the kill test. -/
def rzC (K : 𝓢(R3, ℂ)) (σ : ℝ) : ℝ≥0∞ :=
  27 * rzMinC (1 - σ) σ ^ (2 : ℝ) * rzI σ *
    (rzM K ^ (2 : ℝ) * (ENNReal.ofReal (2 ^ 7 * rzB K) * rzMinC (3 + 3 * σ) (4 - 3 * σ)))

theorem rzC_ne_top (K : 𝓢(R3, ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : rzC K σ ≠ ⊤ := by
  unfold rzC
  have h1 := rzMinC_ne_top (α := 1 - σ) (β := σ) (by linarith) hσ0
  have h2 := rzMinC_ne_top (α := 3 + 3 * σ) (β := 4 - 3 * σ) (by linarith) (by linarith)
  have h3 := rzI_ne_top hσ0 hσ1
  have h4 := rzM_ne_top K
  have hr : ∀ x : ℝ≥0∞, x ≠ ⊤ → x ^ (2 : ℝ) ≠ ⊤ := fun x hx =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hx
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (hr _ h1)) h3)
    (ENNReal.mul_ne_top (hr _ h4) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2))

theorem measurable_rzT (K : 𝓢(R3, ℂ)) (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) :
    Measurable (rzT K S f) := by
  unfold rzT
  exact Finset.measurable_fun_sum S fun k _ =>
    (continuous_convK_dil K (zpow_pos (by norm_num) k) hf).measurable

/-- **MS8a-G0 (kill test).** For a Schwartz kernel `K` with `∫ K = 0` and `0 < σ < 1`, the dyadic
sums `∑_{k ∈ S} dil (2^k) K ∗ f` are bounded in the Slobodeckij seminorm, uniformly in the finite
set `S ⊆ ℤ` and in `f ∈ L¹`: `slobD σ (T_S f) ≤ rzC K σ · slobD σ f`, `rzC K σ < ∞`. -/
theorem slobD_rzT_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    slobD σ (rzT K S f) ≤ rzC K σ * slobD σ f := by
  set C1 := rzMinC (1 - σ) σ
  set C2 := ENNReal.ofReal (2 ^ 7 * rzB K) * rzMinC (3 + 3 * σ) (4 - 3 * σ)
  set D : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) * rzE K f k
  set F : ℤ → R3 → ℝ≥0∞ := fun k h =>
    ENNReal.ofReal (‖h‖ ^ (-3 : ℝ) * rzMin (1 - σ) σ ((2 : ℝ) ^ k * ‖h‖))
  have hFm : ∀ k, Measurable (F k) := fun k =>
    ENNReal.measurable_ofReal.comp ((measurable_norm.pow_const _).mul
      ((measurable_rzMin _ _).comp (measurable_const.mul measurable_norm)))
  have hF : ∀ k, ∫⁻ h, F k h = rzI σ := fun k =>
    lintegral_profile_scale σ (zpow_pos (by norm_num) k)
  -- the `h`-integral
  have step1 : slobD σ (rzT K S f) ≤ 27 * C1 ^ (2 : ℝ) * rzI σ * ∑ k ∈ S, D k := by
    rw [slobD_eq_lintegral_trD (measurable_rzT K S hf)]
    calc ∫⁻ h, trD (rzT K S f) h / ‖h‖ₑ ^ (3 + 3 * σ)
        ≤ ∫⁻ h, 27 * C1 ^ (2 : ℝ) * ∑ k ∈ S, F k h * D k :=
          lintegral_mono fun h => trD_rzT_div_le K hK0 hσ0 hσ1 S hf hfm h
      _ = 27 * C1 ^ (2 : ℝ) * ∑ k ∈ S, rzI σ * D k := by
          rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
            (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (rzMinC_ne_top (by linarith) hσ0))),
            lintegral_finsetSum _ fun k _ => (hFm k).mul_const _]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [lintegral_mul_const _ (hFm k), hF]
      _ = 27 * C1 ^ (2 : ℝ) * rzI σ * ∑ k ∈ S, D k := by rw [← Finset.mul_sum]; ring
  -- the `z`-integral
  have hWm : ∀ k : ℤ, Measurable fun z => rzWd K ((2 : ℝ) ^ k) z * trD f z := fun k =>
    (measurable_rzWd K _).mul (measurable_trD hfm)
  have step2 : ∑ k ∈ S, D k ≤ rzM K ^ (2 : ℝ) * (C2 * slobD σ f) := by
    have e : ∑ k ∈ S, D k = rzM K ^ (2 : ℝ) * ∫⁻ z, (∑ k ∈ S,
        ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) * rzWd K ((2 : ℝ) ^ k) z) * trD f z := by
      simp only [D, rzE]
      calc ∑ k ∈ S, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) *
            (rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K ((2 : ℝ) ^ k) z * trD f z)
          = rzM K ^ (2 : ℝ) * ∑ k ∈ S, ∫⁻ z, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) *
              (rzWd K ((2 : ℝ) ^ k) z * trD f z) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [lintegral_const_mul _ (hWm k)]; ring
        _ = rzM K ^ (2 : ℝ) * ∫⁻ z, ∑ k ∈ S, ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) *
              (rzWd K ((2 : ℝ) ^ k) z * trD f z) := by
            rw [lintegral_finsetSum (f := fun k z => ENNReal.ofReal (((2 : ℝ) ^ k) ^ σ) ^ (3 : ℝ) *
              (rzWd K ((2 : ℝ) ^ k) z * trD f z)) _ fun k _ => measurable_const.mul (hWm k)]
        _ = _ := by
            congr 1
            refine lintegral_congr fun z => ?_
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    refine mul_le_mul_right ?_ _
    rw [slobD_eq_lintegral_trD hfm, ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top
      ENNReal.ofReal_ne_top (rzMinC_ne_top (by linarith) (by linarith)))]
    refine lintegral_mono fun z => ?_
    rcases eq_or_ne z 0 with rfl | hz
    · rw [trD_self_zero]; simp
    have hzt : ‖z‖ₑ ^ (3 + 3 * σ) = ENNReal.ofReal (‖z‖ ^ (3 + 3 * σ)) := by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity)]
    have hzi : trD f z / ‖z‖ₑ ^ (3 + 3 * σ) = ENNReal.ofReal (‖z‖ ^ (-(3 + 3 * σ))) * trD f z := by
      rw [hzt, ENNReal.div_eq_inv_mul, ← ENNReal.ofReal_inv_of_pos
        (Real.rpow_pos_of_pos (norm_pos_iff.2 hz) _), Real.rpow_neg (norm_nonneg _)]
    rw [hzi, ← mul_assoc]
    exact mul_le_mul_left (sum_rzWd_le K hσ0 hσ1 S hz) _
  calc slobD σ (rzT K S f) ≤ 27 * C1 ^ (2 : ℝ) * rzI σ * ∑ k ∈ S, D k := step1
    _ ≤ 27 * C1 ^ (2 : ℝ) * rzI σ * (rzM K ^ (2 : ℝ) * (C2 * slobD σ f)) :=
        mul_le_mul_right step2 _
    _ = rzC K σ * slobD σ f := by simp only [rzC, C1, C2]; ring

/-- **MS8a-G0, existential form.** -/
theorem exists_slobD_rzT_le (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (f : R3 → ℂ), Integrable f → Measurable f →
      slobD σ (fun a => ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a) ≤ C * slobD σ f :=
  ⟨rzC K σ, rzC_ne_top K hσ0 hσ1, fun S _ hf hfm => slobD_rzT_le K hK0 hσ0 hσ1 S hf hfm⟩
