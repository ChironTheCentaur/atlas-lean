/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Haberman's Lemma 3.3 on `ℝ³` without Stein–Tomas (AH81, rung 3) — PARTIAL

Third layer of B. Haberman, *Uniqueness in Calderón's problem for conductivities with unbounded
gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201), on top of
`HabermanLemma52Sphere3D` (rung 2, same namespace).

For `n = 3` Haberman's Lemma 3.3 uses the Stein–Tomas theorem for the circle at its endpoint
exponent `L⁶`. Its only use in the `n = 3` argument (Lemma 4.1 with `θ = 0`) needs the gain
`(λ/τ)^a` in (12) for some `a ∈ (1/6, 1/2)`, not the sharp `a = 1/3`. Plain Bernstein gives
exactly `a = 1/6`, which makes the sums in Lemma 4.1 diverge logarithmically. This file gets
`a = 5/24` with no restriction theory:

* `‖Ĝ‖₆⁶ = ‖G ⋆ G ⋆ G‖₂²` (Plancherel, since `6 = 2·3`), and Cauchy–Schwarz inside the
  convolution integral bounds this by `sup (1_S ⋆ 1_S ⋆ 1_S) · ‖G‖₂⁶` when `G` lives on `S`
  (`eLpNorm_fourier_six_pow_le`, `eLpNorm_fourierInv_six_pow_le`).
* (planned) Two slicing bounds on the thin cylinder-annulus `E_λ` give
  `sup 1_{E_λ}^{⋆3} ≲ λ^{17/4} τ^{7/4}`.

## Status: PARTIAL

Done: the `L⁶` triple-convolution bound (rung 3a).
Not yet done: the annulus geometry (3b), Lemma 3.3 (12) with exponent `5/24` (3c),
Lemma 3.3 (13) with Sobolev for the high-modulation part (3d).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set FourierTransform
open scoped ENNReal Convolution ContDiff

section TripleConvolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Triple self-convolution of a nonnegative function, `∫∫ φ(t) φ(u) φ(η - t - u)`. -/
def tripleConv (φ : E → ℝ≥0∞) (η : E) : ℝ≥0∞ :=
  ∫⁻ t, ∫⁻ u, φ t * φ u * φ (η - t - u)

theorem tripleConv_eq_prod {φ : E → ℝ≥0∞} (hφ : Measurable φ) (η : E) :
    tripleConv φ η = ∫⁻ p : E × E, φ p.1 * φ p.2 * φ (η - p.1 - p.2) ∂(volume.prod volume) := by
  rw [lintegral_prod _ (by fun_prop)]
  rfl

theorem lintegral_tripleConv {φ : E → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ η, tripleConv φ η = (∫⁻ x, φ x) ^ 3 := by
  unfold tripleConv
  rw [lintegral_lintegral_swap (by fun_prop)]
  have h1 : ∀ t, ∫⁻ η, ∫⁻ u, φ t * φ u * φ (η - t - u) = φ t * ∫⁻ u, φ u * ∫⁻ x, φ x := by
    intro t
    rw [lintegral_lintegral_swap (by fun_prop)]
    rw [← lintegral_const_mul _ (by fun_prop)]
    congr 1; funext u
    rw [lintegral_const_mul _ (by fun_prop), ← mul_assoc]
    congr 1
    have := lintegral_sub_right_eq_self (μ := (volume : Measure E)) (fun x => φ x) (t + u)
    simpa [sub_sub] using this
  simp_rw [h1]
  rw [lintegral_mul_const _ hφ, lintegral_mul_const _ hφ]
  ring


theorem lintegral_mul_sq_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  have hsq : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hp : ∀ y : ℝ≥0∞, y ^ (2 : ℝ) = y ^ 2 := fun y => by
    rw [← ENNReal.rpow_natCast]; norm_num
  simp only [hp] at h
  calc (∫⁻ x, f x * g x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ x, g x ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = _ := by rw [mul_pow, hsq, hsq]

/-- **Cauchy–Schwarz for the triple convolution.** -/
theorem tripleConv_indicator_mul_sq_le {S : Set E} (hS : MeasurableSet S) {ψ : E → ℝ≥0∞}
    (hψ : Measurable ψ) (η : E) :
    tripleConv (fun x => S.indicator 1 x * ψ x) η ^ 2 ≤
      tripleConv (S.indicator 1) η * tripleConv (fun x => ψ x ^ 2) η := by
  have hχ : Measurable (S.indicator (1 : E → ℝ≥0∞)) := measurable_one.indicator hS
  rw [tripleConv_eq_prod (by fun_prop) η, tripleConv_eq_prod hχ η,
    tripleConv_eq_prod (by fun_prop) η]
  have key := lintegral_mul_sq_le (volume.prod volume)
    (f := fun p : E × E => S.indicator 1 p.1 * S.indicator 1 p.2 * S.indicator 1 (η - p.1 - p.2))
    (g := fun p : E × E => ψ p.1 * ψ p.2 * ψ (η - p.1 - p.2)) (by fun_prop) (by fun_prop)
  have hind : ∀ x : E, S.indicator (1 : E → ℝ≥0∞) x ^ 2 = S.indicator 1 x := fun x => by
    by_cases hx : x ∈ S <;> simp [hx]
  convert key using 2
  · congr 1; funext p; ring
  · congr 1; funext p; simp only [mul_pow, hind]
  · congr 1; funext p; ring


/-- On integrable `L²` inputs the integral Fourier transform represents the `L²` one. Copied from
the private `fourier_ae_eq_L2` of `MathlibExt.Analysis.Fourier.HausdorffYoungSchwartz`. -/
theorem fourier_ae_eq_toLp_fourier {f : E → ℂ} (h₁ : Integrable f volume) (h₂ : MemLp f 2) :
    𝓕 f =ᵐ[volume] (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁
  apply ae_eq_of_integral_contDiff_smul_eq hcont.locallyIntegrable
    ((Lp.memLp _).locallyIntegrable (by norm_num))
  intro g hg hgc
  let φ := (hgc.comp_left (g := Complex.ofRealCLM) rfl).toSchwartzMap
    (show ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) by fun_prop)
  have hflip : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm x y
  have hswap : ∫ x, 𝓕 f x * φ x = ∫ x, f x * (𝓕 φ) x := by
    have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (μ := (volume : Measure E)) (ν := (volume : Measure E)) (L := innerₗ E)
      (ContinuousLinearMap.mul ℂ ℂ) Real.continuous_fourierChar
      (continuous_inner (𝕜 := ℝ)) h₁ φ.integrable
    rw [hflip] at h
    simp_rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    simpa only [ContinuousLinearMap.mul_apply', VectorFourier.fourierIntegral,
      innerₗ_apply_apply] using h
  have hd := congrArg (fun d : TemperedDistribution E ℂ => d φ)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul]
    at hd
  calc
    (∫ x, g x • 𝓕 f x) = ∫ x, 𝓕 f x * φ x := by
      congr with x
      rw [Complex.real_smul, mul_comm]
      rfl
    _ = ∫ x, f x * 𝓕 φ x := hswap
    _ = ∫ x, 𝓕 φ x * h₂.toLp f x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx, mul_comm]
    _ = ∫ x, g x • (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure E)) x := by
      rw [hd]
      simp only [Complex.real_smul]
      rfl

/-- **Plancherel for integrable `L²` functions**, in `eLpNorm` form. -/
theorem eLpNorm_fourier_two_eq {f : E → ℂ} (h₁ : Integrable f volume) (h₂ : MemLp f 2) :
    eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume := by
  rw [eLpNorm_congr_ae (fourier_ae_eq_toLp_fourier h₁ h₂), ← eLpNorm_congr_ae h₂.coeFn_toLp]
  set F := h₂.toLp f
  have hn : ‖𝓕 F‖ = ‖F‖ := Lp.norm_fourier_eq F
  rw [Lp.norm_def, Lp.norm_def] at hn
  exact (ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top _) (Lp.eLpNorm_ne_top _)).1 hn

/-- The triple convolution `G ⋆ (G ⋆ G)`. -/
def conv3 (G : E → ℂ) : E → ℂ :=
  G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (G ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] G)

theorem integrable_conv3 {G : E → ℂ} (hG : Integrable G) : Integrable (conv3 G) :=
  hG.integrable_convolution _ (hG.integrable_convolution _ hG)

theorem fourier_conv3 {G : E → ℂ} (hG : Integrable G) (x : E) :
    𝓕 (conv3 G) x = 𝓕 G x ^ 3 := by
  unfold conv3
  rw [Real.fourier_mul_convolution_eq hG (hG.integrable_convolution _ hG),
    Real.fourier_mul_convolution_eq hG hG]
  ring

theorem enorm_conv3_le {G : E → ℂ} (η : E) :
    ‖conv3 G η‖ₑ ≤ tripleConv (fun x => ‖G x‖ₑ) η := by
  unfold conv3 tripleConv
  rw [convolution_def]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun t => ?_)
  simp only [ContinuousLinearMap.mul_apply', eNorm_mul]
  rw [convolution_def]
  calc ‖G t‖ₑ * ‖∫ u, (ContinuousLinearMap.mul ℂ ℂ) (G u) (G (η - t - u))‖ₑ
      ≤ ‖G t‖ₑ * ∫⁻ u, ‖(ContinuousLinearMap.mul ℂ ℂ) (G u) (G (η - t - u))‖ₑ :=
        mul_le_mul' le_rfl (eNorm_integral_le_lintegral_eNorm _)
    _ = ∫⁻ u, ‖G t‖ₑ * ‖G u‖ₑ * ‖G (η - t - u)‖ₑ := by
        rw [← lintegral_const_mul' _ _ eNorm_ne_top]
        congr 1; funext u
        simp only [ContinuousLinearMap.mul_apply', eNorm_mul]
        ring


theorem eLpNorm_natCast_pow {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : AEStronglyMeasurable f μ) {n : ℕ}
    (hn : n ≠ 0) : eLpNorm f (n : ℝ≥0∞) μ ^ n = ∫⁻ x, ‖f x‖ₑ ^ n ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by exact_mod_cast hn) (ENNReal.natCast_ne_top n) hf]
  simp only [ENNReal.toReal_natCast, ENNReal.rpow_natCast]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  have : (1 / (n : ℝ)) * n = 1 := by field_simp
  rw [this, ENNReal.rpow_one]

theorem eLpNorm_two_pow {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 2 volume ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  simpa using eLpNorm_natCast_pow hf (n := 2) (by norm_num)

theorem eLpNorm_six_pow {f : E → ℂ} (hf : AEStronglyMeasurable f volume) :
    eLpNorm f 6 volume ^ 6 = ∫⁻ x, ‖f x‖ₑ ^ 6 := by
  simpa using eLpNorm_natCast_pow hf (n := 6) (by norm_num)

theorem continuous_fourier_of_integrable {f : E → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (continuous_inner (𝕜 := ℝ)) hf

/-- **The `L⁶` bound by triple convolution** (AH81 rung 3a). If `G ∈ L¹ ∩ L²` vanishes off `S`
and the triple self-convolution of `1_S` is at most `K` everywhere, then
`‖Ĝ‖₆⁶ ≤ K ‖G‖₂⁶`. This replaces Stein–Tomas in Haberman's Lemma 3.3: `‖Ĝ‖₆⁶ = ‖G ⋆ G ⋆ G‖₂²`
(Plancherel) and Cauchy–Schwarz in the convolution integral. -/
theorem eLpNorm_fourier_six_pow_le {G : E → ℂ} {S : Set E} (hS : MeasurableSet S)
    (hGm : Measurable G) (hG1 : Integrable G) (hG2 : MemLp G 2) (hGS : ∀ ξ, ξ ∉ S → G ξ = 0)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hKS : ∀ η, tripleConv (S.indicator 1) η ≤ K) :
    eLpNorm (𝓕 G) 6 volume ^ 6 ≤ K * eLpNorm G 2 volume ^ 6 := by
  set ψ : E → ℝ≥0∞ := fun x => ‖G x‖ₑ with hψdef
  have hψm : Measurable ψ := hGm.eNorm
  have hψS : ψ = fun x => S.indicator 1 x * ψ x := by
    funext x
    by_cases hx : x ∈ S
    · simp [hx]
    · simp [hx, hψdef, hGS x hx]
  have hpt : ∀ η, ‖conv3 G η‖ₑ ^ 2 ≤ K * tripleConv (fun x => ψ x ^ 2) η := by
    intro η
    calc ‖conv3 G η‖ₑ ^ 2 ≤ tripleConv ψ η ^ 2 := pow_le_pow_left₀ zero_le (enorm_conv3_le η) 2
      _ = tripleConv (fun x => S.indicator 1 x * ψ x) η ^ 2 := by rw [← hψS]
      _ ≤ tripleConv (S.indicator 1) η * tripleConv (fun x => ψ x ^ 2) η :=
        tripleConv_indicator_mul_sq_le hS hψm η
      _ ≤ K * tripleConv (fun x => ψ x ^ 2) η := mul_le_mul' (hKS η) le_rfl
  have hint : ∫⁻ η, ‖conv3 G η‖ₑ ^ 2 ≤ K * (∫⁻ x, ψ x ^ 2) ^ 3 := by
    calc ∫⁻ η, ‖conv3 G η‖ₑ ^ 2 ≤ ∫⁻ η, K * tripleConv (fun x => ψ x ^ 2) η := lintegral_mono hpt
      _ = K * ∫⁻ η, tripleConv (fun x => ψ x ^ 2) η := by
        rw [lintegral_const_mul' _ _ hK]
      _ = K * (∫⁻ x, ψ x ^ 2) ^ 3 := by rw [lintegral_tripleConv (by fun_prop)]
  have hG2' : eLpNorm G 2 volume ^ 2 = ∫⁻ x, ψ x ^ 2 := eLpNorm_two_pow hGm.aestronglyMeasurable
  have hfin : (∫⁻ x, ψ x ^ 2) ≠ ⊤ := by
    rw [← hG2']; exact ENNReal.pow_ne_top hG2.eLpNorm_ne_top
  have hH1 := integrable_conv3 hG1
  have hH2 : MemLp (conv3 G) 2 := by
    rw [memLp_iff]
    have h := (eLpNorm_two_pow hH1.aestronglyMeasurable).trans_le hint
    have hrhs : K * (∫⁻ x, ψ x ^ 2) ^ 3 ≠ ⊤ := ENNReal.mul_ne_top hK (ENNReal.pow_ne_top hfin)
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.top_pow (by norm_num), top_le_iff] at h
    exact hrhs h
  have hcF := (continuous_fourier_of_integrable hH1).aestronglyMeasurable (μ := volume)
  calc eLpNorm (𝓕 G) 6 volume ^ 6 = ∫⁻ x, ‖𝓕 G x‖ₑ ^ 6 :=
        eLpNorm_six_pow (continuous_fourier_of_integrable hG1).aestronglyMeasurable
    _ = ∫⁻ x, ‖𝓕 (conv3 G) x‖ₑ ^ 2 := by
      congr 1; funext x
      rw [fourier_conv3 hG1, eNorm_pow, ← pow_mul]
    _ = eLpNorm (𝓕 (conv3 G)) 2 volume ^ 2 := (eLpNorm_two_pow hcF).symm
    _ = eLpNorm (conv3 G) 2 volume ^ 2 := by rw [eLpNorm_fourier_two_eq hH1 hH2]
    _ = ∫⁻ η, ‖conv3 G η‖ₑ ^ 2 := eLpNorm_two_pow hH1.aestronglyMeasurable
    _ ≤ K * (∫⁻ x, ψ x ^ 2) ^ 3 := hint
    _ = K * eLpNorm G 2 volume ^ 6 := by rw [← hG2', ← pow_mul]


theorem tripleConv_comp_neg (φ : E → ℝ≥0∞) (η : E) :
    tripleConv (fun x => φ (-x)) η = tripleConv φ (-η) := by
  unfold tripleConv
  rw [← lintegral_neg_eq_self]
  congr 1; funext t
  rw [← lintegral_neg_eq_self]
  congr 1; funext u
  simp only [neg_neg]
  congr 2
  abel

/-- The inverse-Fourier form of `eLpNorm_fourier_six_pow_le`. -/
theorem eLpNorm_fourierInv_six_pow_le {G : E → ℂ} {S : Set E} (hS : MeasurableSet S)
    (hGm : Measurable G) (hG1 : Integrable G) (hG2 : MemLp G 2) (hGS : ∀ ξ, ξ ∉ S → G ξ = 0)
    {K : ℝ≥0∞} (hK : K ≠ ⊤) (hKS : ∀ η, tripleConv (S.indicator 1) η ≤ K) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ K * eLpNorm G 2 volume ^ 6 := by
  have hmp : MeasurePreserving (fun x : E => -x) volume volume := Measure.measurePreserving_neg _
  rw [Real.fourierInv_eq_fourier_comp_neg]
  have h := eLpNorm_fourier_six_pow_le (G := fun x => G (-x)) (S := Neg.neg ⁻¹' S)
    (measurable_neg hS) (hGm.comp measurable_neg) hG1.comp_neg
    (hG2.comp_measurePreserving hmp) (fun ξ hξ => hGS (-ξ) hξ) hK (fun η => by
      have : (Neg.neg ⁻¹' S).indicator (1 : E → ℝ≥0∞) = fun x => S.indicator 1 (-x) := by
        funext x; by_cases hx : -x ∈ S <;> simp [Set.indicator, hx]
      rw [this, tripleConv_comp_neg]; exact hKS _)
  have he : eLpNorm (fun x => G (-x)) 2 volume = eLpNorm G 2 volume :=
    eLpNorm_comp_measurePreserving (g := G) hGm.aestronglyMeasurable hmp
  rwa [he] at h

end TripleConvolution

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
