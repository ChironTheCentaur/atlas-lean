/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12RotationHaar3D

/-!
# The quantitative rotation step (CAL-STAB-ROUGH-W12-3D, rung SB2)

`W12RotationHaar3D.symbol_eq_zero_of_traceDecay` closes the rotation test of
Chen–Jiang–Liu–Tao (arXiv:2612.17170v3, Lemma 3.4) qualitatively: the Haar mean of the rotated
mean square `rotMeanSq k λ F e₃` vanishes, then continuity and full support of Haar measure give
`k ≡ 0`. For a stability estimate that last step has to become an inequality. This file replaces
it by an equality and a bound on low frequencies:

* `lintegral_ofReal_rotMeanSq`: the Haar mean of `rotMeanSq k λ F e₃` is the normalized sphere
  mean of `|k|²` on the sphere of radius `|λ|` (Fubini + Haberman's (20), `lintegral_rot_apply`).
* `lintegral_closedBall_eq`: polar coordinates,
  `∫_{‖ξ‖ ≤ ρ} G = 4π ∫_0^ρ t² ⨍_{S²} G(tω) dσ(ω) dt`.
* `lintegral_closedBall_sq_le_of_rotMean`: if every Haar mean with `0 < λ ≤ ρ` is `≤ S`, then
  `∫_{‖ξ‖ ≤ ρ} |k|² ≤ (4π/3) ρ³ S`. The constant is sharp (`lintegral_closedBall_one`, `k ≡ 1`).
* `lintegral_closedBall_sq_le_of_link` (**headline**): at one fixed `T`, with the tested-trace link
  and an `ε`-uniform kernel approximation on `[T, 2T]` for `0 < λ ≤ ρ`,
  `∫_{‖ξ‖ ≤ ρ} |k|² ≤ (4π/3) ρ³ (M · avgT T (dirAvg (Φ T ·)) + M ε)`, `M = sup_{‖ξ‖ ≤ ρ} |k|`.
  No limit is taken: this is the explicit form of the rotation step.
* `lintegral_closedBall_sq_eq_zero_of_traceDecay`: under RC1's limit hypotheses the ball integral
  vanishes for every `ρ` (the qualitative theorem, recovered from the headline without the
  continuity/full-support argument).

This is the Lean route of SB2 in `cal-stab-rough-w12/PAPER_STABILITY.md` §7.1; the skew-matrix
identity of the paper's §4.6 is not needed in Lean.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12RotationQuant3D

open MeasureTheory Filter Set Real Topology
open scoped ENNReal _root_.InnerProductSpace ComplexConjugate

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.W12SourceOps3D
open MathlibExt.Analysis.Scattering.W12RotationTest3D
open MathlibExt.Analysis.Scattering.W12RotationLimit3D
open MathlibExt.Analysis.Scattering.W12WindowLemma3D
open MathlibExt.Analysis.Scattering.W12RotationHaar3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ## Section 1: the Haar mean of the rotated mean square is a sphere mean -/

/-- `|k|²` as an `ℝ≥0∞`-valued function. -/
def sqG (k : R3 → ℂ) (ξ : R3) : ℝ≥0∞ := ENNReal.ofReal (‖k ξ‖ ^ 2)

theorem measurable_sqG {k : R3 → ℂ} (hk : Continuous k) : Measurable (sqG k) :=
  ENNReal.measurable_ofReal.comp (hk.norm.pow 2).measurable

theorem ofReal_rotMeanSq {k : R3 → ℂ} (hk : Continuous k) (lam : ℝ) (F : HabFrame) {e3 : R3}
    (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) (U : Rot) :
    ENNReal.ofReal (rotMeanSq k lam F e3 U) =
      ∫⁻ θ, sqG k ((rotU U).symm (lam • circB' F e3 θ)) ∂circleMeasure := by
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall (0 : R3) |lam|).exists_bound_of_continuousOn hk.continuousOn
  have hc := continuous_rot_integrand_θ hk lam F e3 U
  have hint : Integrable (fun θ => ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ^ 2)
      circleMeasure :=
    Integrable.of_bound hc.aestronglyMeasurable (M ^ 2) (Eventually.of_forall fun θ => by
      have hn : ‖k (lam • (rotU U).symm (circB' F e3 θ))‖ ≤ M := hM _ (by
        rw [mem_closedBall_zero_iff, norm_smul, LinearIsometryEquiv.norm_map,
          norm_circB' F he3 h23, mul_one, Real.norm_eq_abs])
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) hn 2)
  unfold rotMeanSq
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun θ => by positivity)]
  refine lintegral_congr fun θ => ?_
  simp only [sqG, LinearIsometryEquiv.map_smul]

theorem continuous_rot_smul_circB' (lam : ℝ) (F : HabFrame) (e3 : R3) :
    Continuous fun p : Rot × ℝ => (rotU p.1).symm (lam • circB' F e3 p.2) := by
  simp_rw [rotU_symm_apply]
  exact (continuous_subtype_val.comp (continuous_star.comp continuous_fst)).clm_apply
    (((continuous_circB' F e3).comp continuous_snd).const_smul lam)

/-- **Haar mean = sphere mean.** `∫_{O(3)} ∫_θ |k(λ U⁻¹ b'(θ))|² = ⨍_{S²} |k(|λ| ω)|² dσ(ω)`. -/
theorem lintegral_ofReal_rotMeanSq {k : R3 → ℂ} (hk : Continuous k) (lam : ℝ) (F : HabFrame)
    {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) :
    ∫⁻ U, ENNReal.ofReal (rotMeanSq k lam F e3 U) ∂rotRho = sphAvg (sqG k) |lam| := by
  simp_rw [ofReal_rotMeanSq hk lam F he3 h23]
  have hm : Measurable fun p : Rot × ℝ => sqG k ((rotU p.1).symm (lam • circB' F e3 p.2)) :=
    (measurable_sqG hk).comp (continuous_rot_smul_circB' lam F e3).measurable
  rw [lintegral_lintegral_swap (f := fun (U : Rot) (θ : ℝ) =>
      sqG k ((rotU U).symm (lam • circB' F e3 θ))) hm.aemeasurable]
  have hθ : ∀ θ : ℝ, ∫⁻ U, sqG k ((rotU U).symm (lam • circB' F e3 θ)) ∂rotRho =
      sphAvg (sqG k) |lam| := by
    intro θ
    rw [lintegral_rot_apply (sqG k) (measurable_sqG hk), norm_smul, norm_circB' F he3 h23,
      mul_one, Real.norm_eq_abs]
  simp_rw [hθ]
  rw [lintegral_const, measure_univ, mul_one]

/-! ## Section 2: polar coordinates on a ball -/

theorem sph_univ_mul_sphAvg (G : R3 → ℝ≥0∞) (t : ℝ) :
    ENNReal.ofReal (4 * π) * sphAvg G t = ∫⁻ ω, G (t • (ω : R3)) ∂sph := by
  unfold sphAvg
  rw [← sph_univ, ← mul_assoc, ENNReal.mul_inv_cancel sph_univ_ne_zero sph_univ_ne_top, one_mul]

/-- **Polar coordinates on a ball**: `∫_{‖ξ‖ ≤ ρ} G = 4π ∫_0^ρ t² ⨍_{S²} G(tω) dσ(ω) dt`. -/
theorem lintegral_closedBall_eq {G : R3 → ℝ≥0∞} (hG : Measurable G) (ρ : ℝ) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, G ξ =
      ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * sphAvg G t := by
  have hB : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_indicator hB, lintegral_eq_sphere_radial _ (hG.indicator hB)]
  have hpt : ∀ ω : Metric.sphere (0 : R3) 1,
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
          (Metric.closedBall (0 : R3) ρ).indicator G (t • (ω : R3)) =
        ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * G (t • (ω : R3)) := by
    intro ω
    have hω : ‖(ω : R3)‖ = 1 := by simp
    have h1 : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
          (Metric.closedBall (0 : R3) ρ).indicator G (t • (ω : R3)) =
        (Iic ρ).indicator (fun t => ENNReal.ofReal (t ^ 2) * G (t • (ω : R3))) t := by
      intro t ht
      have hn : ‖t • (ω : R3)‖ = t := by
        rw [norm_smul, hω, mul_one, Real.norm_of_nonneg (le_of_lt ht)]
      by_cases h : t ≤ ρ
      · rw [indicator_of_mem (show t • (ω : R3) ∈ Metric.closedBall (0 : R3) ρ by
            rw [mem_closedBall_zero_iff, hn]; exact h),
          indicator_of_mem (show t ∈ Iic ρ from h)]
      · rw [indicator_of_notMem (show t • (ω : R3) ∉ Metric.closedBall (0 : R3) ρ by
            rw [mem_closedBall_zero_iff, hn]; exact h),
          indicator_of_notMem (show t ∉ Iic ρ from h), mul_zero]
    rw [setLIntegral_congr_fun measurableSet_Ioi h1, lintegral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi]
  simp_rw [hpt]
  have hm : Measurable fun p : Metric.sphere (0 : R3) 1 × ℝ =>
      ENNReal.ofReal (p.2 ^ 2) * G (p.2 • (p.1 : R3)) :=
    (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const 2)).mul
      (hG.comp (measurable_snd.smul (measurable_subtype_coe.comp measurable_fst)))
  rw [lintegral_lintegral_swap (f := fun (ω : Metric.sphere (0 : R3) 1) (t : ℝ) =>
      ENNReal.ofReal (t ^ 2) * G (t • (ω : R3))) hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
  have hmt : Measurable fun ω : Metric.sphere (0 : R3) 1 => G (t • (ω : R3)) :=
    hG.comp (show Continuous fun ω : Metric.sphere (0 : R3) 1 => t • (ω : R3) by
      fun_prop).measurable
  rw [lintegral_const_mul _ hmt, ← sph_univ_mul_sphAvg]
  ring

/-! ## Section 3: the low-frequency bound -/

theorem lintegral_Ioc_sq {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) = ENNReal.ofReal (ρ ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((continuous_pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (Eventually.of_forall fun t => by positivity),
    ← intervalIntegral.integral_of_le hρ, integral_pow]
  norm_num

/-- If every sphere mean of `G` at radius `0 < t ≤ ρ` is `≤ S`, then `∫_{‖ξ‖ ≤ ρ} G ≤ (4π/3) ρ³ S`. -/
theorem lintegral_closedBall_le {G : R3 → ℝ≥0∞} (hG : Measurable G) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {S : ℝ≥0∞} (hS : ∀ t ∈ Ioc 0 ρ, sphAvg G t ≤ S) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, G ξ ≤ ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * S := by
  rw [lintegral_closedBall_eq hG]
  calc ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * sphAvg G t
      ≤ ENNReal.ofReal (4 * π) * ∫⁻ t in Ioc 0 ρ, ENNReal.ofReal (t ^ 2) * S := by
        gcongr ENNReal.ofReal (4 * π) * ?_
        exact setLIntegral_mono' measurableSet_Ioc fun t ht => mul_le_mul' le_rfl (hS t ht)
    _ = ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * S := by
        have hm : Measurable fun t : ℝ => ENNReal.ofReal (t ^ 2) :=
          ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2)
        rw [lintegral_mul_const _ hm,
          lintegral_Ioc_sq hρ, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring

/-- **Low frequencies from the Haar means**: if `∫_{O(3)} rotMeanSq k λ ≤ S` for every
`0 < λ ≤ ρ`, then `∫_{‖ξ‖ ≤ ρ} |k|² ≤ (4π/3) ρ³ S`. -/
theorem lintegral_closedBall_sq_le_of_rotMean {k : R3 → ℂ} (hk : Continuous k) (F : HabFrame)
    {e3 : R3} (he3 : ‖e3‖ = 1) (h23 : inner ℝ F.e2 e3 = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {S : ℝ≥0∞}
    (hS : ∀ lam ∈ Ioc 0 ρ, ∫⁻ U, ENNReal.ofReal (rotMeanSq k lam F e3 U) ∂rotRho ≤ S) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, ENNReal.ofReal (‖k ξ‖ ^ 2) ≤
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * S := by
  refine lintegral_closedBall_le (G := sqG k) (measurable_sqG hk) hρ fun t ht => ?_
  have := hS t ht
  rwa [lintegral_ofReal_rotMeanSq hk t F he3 h23, abs_of_pos ht.1] at this

/-- **Sharpness of `4π/3`**: for `k ≡ 1` every Haar mean is `1` and the ball integral is
exactly `(4π/3) ρ³`. -/
theorem lintegral_closedBall_one {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, ENNReal.ofReal (‖(fun _ : R3 => (1 : ℂ)) ξ‖ ^ 2) =
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) := by
  simp only [norm_one, one_pow, ENNReal.ofReal_one, setLIntegral_const, one_mul]
  rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow hρ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem rotMeanSq_one (lam : ℝ) (F : HabFrame) (e3 : R3) (U : Rot) :
    rotMeanSq (fun _ => (1 : ℂ)) lam F e3 U = 1 := by
  simp [rotMeanSq]

/-! ## Section 4: the quantitative Haar step -/

section Abstract

variable {k : R3 → ℂ} {K : ℝ → ℝ → HabFrame → R3 → ℝ → ℝ → ℂ}
  {Φ : ℝ → ℝ → HabFrame → R3 → ℝ≥0∞}

/-- **The quantitative rotation step (SB2 headline).** Fix `T > 0` and `ρ ≥ 0`. Suppose the
circle-tested traces are bounded by `Φ` (`hlink`, RC1's shape at this `T`) and the kernels are
`ε`-close to `k(λ b'(θ))` on the rotation graphs for all `τ ∈ [T, 2T]`, all frames and all
`0 < λ ≤ ρ` (`hK`). With `M` a bound for `|k|` on the ball of radius `ρ`,
`∫_{‖ξ‖ ≤ ρ} |k|² ≤ (4π/3) ρ³ (M · avgT T (dirAvg (Φ T ·)) + M ε)`. -/
theorem lintegral_closedBall_sq_le_of_link (hk : Continuous k) {T ρ M ε : ℝ} (hT : 0 < T)
    (hρ : 0 ≤ ρ) (hM : ∀ ξ : R3, ‖ξ‖ ≤ ρ → ‖k ξ‖ ≤ M)
    (hlink : ∀ (τ : ℝ) (F' : HabFrame) (e3' : R3), ‖e3'‖ = 1 → inner ℝ F'.e1 e3' = 0 →
      inner ℝ F'.e2 e3' = 0 → ∀ (m : ℝ → ℂ), Continuous m → (∀ θ, ‖m θ‖ ≤ M) →
      ∀ s : ℝ, Integrable (fun θ => m θ * K T τ F' e3' (circMap s θ) θ) circleMeasure ∧
        ‖∫ θ, m θ * K T τ F' e3' (circMap s θ) θ ∂circleMeasure‖ₑ ≤
          ENNReal.ofReal M * Φ T τ F' e3')
    (hK : ∀ lam ∈ Ioc 0 ρ, ∀ τ ∈ Icc T (2 * T), ∀ (F' : HabFrame) (e3' : R3), ‖e3'‖ = 1 →
      inner ℝ F'.e1 e3' = 0 → inner ℝ F'.e2 e3' = 0 → ∀ θ : ℝ,
        ‖K T τ F' e3' (circMap (lam / τ) θ) θ - k (lam • circB' F' e3' θ)‖ ≤ ε)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, ENNReal.ofReal (‖k ξ‖ ^ 2) ≤
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) *
        (ENNReal.ofReal M * avgT T (fun τ => dirAvg (Φ T τ) F e3) +
          ENNReal.ofReal (M * ε)) := by
  refine lintegral_closedBall_sq_le_of_rotMean hk F he3 h23 hρ fun lam hlam => ?_
  have hM' : ∀ ξ : R3, ‖ξ‖ ≤ |lam| → ‖k ξ‖ ≤ M := fun ξ hξ =>
    hM ξ (hξ.trans (by rw [abs_of_pos hlam.1]; exact hlam.2))
  refine le_avgT_of_forall hT ENNReal.ofReal_ne_top fun τ hτ => ?_
  have hU : ∀ U : Rot, ENNReal.ofReal (rotMeanSq k lam F e3 U) ≤
      ENNReal.ofReal M * Φ T τ (F.map (rotU U).symm) ((rotU U).symm e3) +
        ENNReal.ofReal (M * ε) := by
    intro U
    obtain ⟨n1, o1, o2⟩ := map_orth (rotU U).symm F he3 h13 h23
    have := integral_sq_le_of_link (K := K) (Φ := Φ) hk n1 o2 hM'
      (fun m hm hmb => hlink τ _ _ n1 o1 o2 m hm hmb (lam / τ))
      (hK lam hlam τ hτ _ _ n1 o1 o2)
    simpa only [rotMeanSq, circB'_map] using this
  calc ∫⁻ U, ENNReal.ofReal (rotMeanSq k lam F e3 U) ∂rotRho
      ≤ ∫⁻ U, (ENNReal.ofReal M * Φ T τ (F.map (rotU U).symm) ((rotU U).symm e3) +
          ENNReal.ofReal (M * ε)) ∂rotRho := lintegral_mono hU
    _ = ENNReal.ofReal M * dirAvg (Φ T τ) F e3 + ENNReal.ofReal (M * ε) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ,
          mul_one]
        rfl

/-- **The qualitative step from the quantitative one.** Under the hypotheses of
`symbol_eq_zero_of_traceDecay`, with the kernel limit uniform in `0 < λ ≤ ρ` (`hlimU`; RC1's
`hlim` is per `λ`, and the uniform form is what the explicit bound of SB3 supplies),
`∫_{‖ξ‖ ≤ ρ} |k|² = 0` for every `ρ ≥ 0`. -/
theorem lintegral_closedBall_sq_eq_zero_of_traceDecay (hk : Continuous k)
    (hlink : ∀ (T τ : ℝ) (F' : HabFrame) (e3' : R3), ‖e3'‖ = 1 → inner ℝ F'.e1 e3' = 0 →
      inner ℝ F'.e2 e3' = 0 → ∀ (m : ℝ → ℂ) (M : ℝ), Continuous m → (∀ θ, ‖m θ‖ ≤ M) →
      ∀ s : ℝ, Integrable (fun θ => m θ * K T τ F' e3' (circMap s θ) θ) circleMeasure ∧
        ‖∫ θ, m θ * K T τ F' e3' (circMap s θ) θ ∂circleMeasure‖ₑ ≤
          ENNReal.ofReal M * Φ T τ F' e3')
    (hlimU : ∀ (ρ ε : ℝ), 0 < ε → ∀ᶠ T in atTop, ∀ lam ∈ Ioc 0 ρ, ∀ τ ∈ Icc T (2 * T),
      ∀ (F' : HabFrame) (e3' : R3), ‖e3'‖ = 1 → inner ℝ F'.e1 e3' = 0 →
        inner ℝ F'.e2 e3' = 0 → ∀ θ : ℝ,
          ‖K T τ F' e3' (circMap (lam / τ) θ) θ - k (lam • circB' F' e3' θ)‖ ≤ ε)
    (F : HabFrame) {e3 : R3} (he3 : ‖e3‖ = 1) (h13 : inner ℝ F.e1 e3 = 0)
    (h23 : inner ℝ F.e2 e3 = 0)
    (hdecay : Tendsto (fun T => avgT T (fun τ => dirAvg (Φ T τ) F e3)) atTop (𝓝 0))
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, ENNReal.ofReal (‖k ξ‖ ^ 2) = 0 := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) ρ).exists_bound_of_continuousOn hk.continuousOn
  have hM' : ∀ ξ : R3, ‖ξ‖ ≤ ρ → ‖k ξ‖ ≤ M := fun ξ hξ => hM ξ (mem_closedBall_zero_iff.2 hξ)
  set c := ∫⁻ ξ in Metric.closedBall (0 : R3) ρ, ENNReal.ofReal (‖k ξ‖ ^ 2)
  set A := ENNReal.ofReal (4 * π / 3 * ρ ^ 3)
  refine eq_zero_of_le_mul_eps (M := 4 * π / 3 * ρ ^ 3 * M) fun ε hε => ?_
  have hev : ∀ᶠ T in atTop, c ≤ A * (ENNReal.ofReal M *
      avgT T (fun τ => dirAvg (Φ T τ) F e3) + ENNReal.ofReal (M * ε)) := by
    filter_upwards [hlimU ρ ε hε, eventually_gt_atTop 0] with T hT hT0
    exact lintegral_closedBall_sq_le_of_link hk hT0 hρ hM'
      (fun τ F' e3' n o1 o2 m hm hmb s => hlink T τ F' e3' n o1 o2 m M hm hmb s) hT F he3 h13 h23
  have hlim' : Tendsto (fun T => A * (ENNReal.ofReal M * avgT T (fun τ => dirAvg (Φ T τ) F e3) +
      ENNReal.ofReal (M * ε))) atTop (𝓝 (A * (ENNReal.ofReal M * 0 + ENNReal.ofReal (M * ε)))) :=
    ENNReal.Tendsto.const_mul
      ((ENNReal.Tendsto.const_mul hdecay (Or.inr ENNReal.ofReal_ne_top)).add tendsto_const_nhds)
      (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, zero_add] at hlim'
  refine (ge_of_tendsto hlim' hev).trans (le_of_eq ?_)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM' 0 (by simpa using hρ))
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end Abstract

end MathlibExt.Analysis.Scattering.W12RotationQuant3D
