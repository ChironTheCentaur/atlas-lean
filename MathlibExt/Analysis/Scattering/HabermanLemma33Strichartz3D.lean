/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma52Sphere3D
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Haberman's Lemma 3.3 on `ℝ³` without Stein–Tomas (AH81, rung 3)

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
  (`eLpNorm_fourier_six_pow_le`, `eLpNorm_fourierInv_six_pow_le`; rung 3a).
* Two slicing bounds on the thin cylinder-annulus (`|A ∩ (w + A)| ≲ (aδ)^{3/2} δ / |w_⊥|` and
  `∫_A |p - s_⊥|^{-1/2} ≲ δ² √a`) give `sup 1_C^{⋆3} ≲ a^{7/4} δ^{17/4}`
  (`tripleConv_habCyl_le`; rung 3b).
* On the dyadic modulation shell `l/2 < m ≤ l` one has `|p_ζ| ≥ τ l / 2`, hence
  **(12)**: `‖g‖₆⁶ ≤ 16 (l/τ)^{5/4} ‖g‖⁶_{X^{1/2}_ζ}` (`habLemma33_12`; rung 3c).
* **(13)**: `‖u‖₆ ≤ C ‖u‖_{X^{1/2}_ζ}` for Schwartz `u`, `C` independent of `τ` and the frame
  (`habLemma33_13`; rung 3d). Low frequencies: a finite dyadic decomposition in the modulation,
  (12) on the shells, the weight `τ` on a thin bottom piece and `|p_ζ| ≥ τ²/5` away from the
  circle. High frequencies (`|2πξ| ≥ 4τ`, smooth radial cutoff): Mathlib's
  Gagliardo–Nirenberg–Sobolev inequality, extended from compact support to `C¹ ∩ L²` by a cutoff
  and Fatou (`eLpNorm_six_le_fderiv`), plus Plancherel for the gradient and `|2πξ|² ≤ 2|p_ζ|`.

The paper's (12) has the sharper gain `(λ/τ)^{1/3}`; `5/24` is what this route gives and what
Lemma 4.1 at `n = 3` needs. The modulation `habMod` is `max(|⟨e₁,k⟩|, |‖(k - τe₂)_⊥‖ - τ|)`,
comparable to the paper's `d(ξ, Σ_ζ)`.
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

section ThinAnnulus

open Real

/-! ### One-dimensional sections -/

theorem volume_abs_mem_Icc_le (c d : ℝ) :
    volume {t : ℝ | c ≤ |t| ∧ |t| ≤ d} ≤ ENNReal.ofReal (2 * (d - c)) := by
  have hsub : {t : ℝ | c ≤ |t| ∧ |t| ≤ d} ⊆ Icc c d ∪ Icc (-d) (-c) := by
    intro t ⟨h1, h2⟩
    rcases le_or_gt 0 t with ht | ht
    · left; rw [abs_of_nonneg ht] at h1 h2; exact ⟨h1, h2⟩
    · right; rw [abs_of_neg ht] at h1 h2; constructor <;> linarith
  calc volume {t : ℝ | c ≤ |t| ∧ |t| ≤ d} ≤ volume (Icc c d ∪ Icc (-d) (-c)) := measure_mono hsub
    _ ≤ volume (Icc c d) + volume (Icc (-d) (-c)) := measure_union_le _ _
    _ = ENNReal.ofReal (d - c) + ENNReal.ofReal (-c - -d) := by rw [volume_Icc, volume_Icc]
    _ = ENNReal.ofReal (2 * (d - c)) := by
      rw [show -c - -d = d - c by ring]
      rcases le_or_gt c d with h | h
      · rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
      · rw [ENNReal.ofReal_of_nonpos (by linarith), ENNReal.ofReal_of_nonpos (by linarith)]
        simp


/-- The set where `t²` lies in an interval of length `L` has measure at most `2√L`. -/
theorem volume_sq_mem_le (α L : ℝ) (hL : 0 ≤ L) :
    volume {t : ℝ | α ≤ t ^ 2 ∧ t ^ 2 ≤ α + L} ≤ ENNReal.ofReal (2 * √L) := by
  set c := √(max α 0)
  set d := √(α + L)
  have hsub : {t : ℝ | α ≤ t ^ 2 ∧ t ^ 2 ≤ α + L} ⊆ {t : ℝ | c ≤ |t| ∧ |t| ≤ d} := by
    intro t ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (max_le h1 (sq_nonneg t))
    · rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h2
  refine (measure_mono hsub).trans ((volume_abs_mem_Icc_le c d).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have : d ≤ c + √L := by
    calc d ≤ √(max α 0 + L) := Real.sqrt_le_sqrt (by linarith [le_max_left α 0])
      _ ≤ c + √L := by
        rw [Real.sqrt_le_left (by positivity)]
        nlinarith [Real.sq_sqrt (le_max_right α 0), Real.sq_sqrt hL, Real.sqrt_nonneg (max α 0),
          Real.sqrt_nonneg L]
  linarith

/-- On the "good" part of a thin annulus (`|y| ≤ 4a/5`) the section in `x` is short. -/
theorem volume_annulus_section_le {a b y : ℝ} (hb : 0 < b) (hab : 8 * b ≤ a)
    (hy : |y| ≤ 4 * a / 5) :
    volume {x : ℝ | (a - b) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (a + b) ^ 2} ≤
      ENNReal.ofReal (12 * b) := by
  set α := (a - b) ^ 2 - y ^ 2
  have ha : 0 < a := by linarith
  have hy2 : y ^ 2 ≤ (4 * a / 5) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have hα : a ^ 2 ≤ 9 * α := by nlinarith
  have hα0 : 0 ≤ α := by nlinarith
  set c := √α
  set d := √(α + 4 * a * b)
  have hsub : {x : ℝ | (a - b) ^ 2 ≤ x ^ 2 + y ^ 2 ∧ x ^ 2 + y ^ 2 ≤ (a + b) ^ 2} ⊆
      {t : ℝ | c ≤ |t| ∧ |t| ≤ d} := by
    intro t ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
    · rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  refine (measure_mono hsub).trans ((volume_abs_mem_Icc_le c d).trans ?_)
  apply ENNReal.ofReal_le_ofReal
  have hc : a ≤ 3 * c := by
    have : √(a ^ 2) ≤ √(9 * α) := Real.sqrt_le_sqrt hα
    rwa [Real.sqrt_sq ha.le, Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)] at this
  have hd : d ≤ c + 6 * b := by
    rw [Real.sqrt_le_left (by positivity)]
    have hcsq : c ^ 2 = α := Real.sq_sqrt hα0
    nlinarith [Real.sqrt_nonneg α]
  linarith


/-! ### Coordinates on `Fin 3 → ℝ` -/

/-- The point `(x, y, z)` of `Fin 3 → ℝ`, built so that Tonelli applies in this order. -/
def vec3 (x y z : ℝ) : Fin 3 → ℝ :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
    (x, (MeasurableEquiv.finTwoArrow (α := ℝ)).symm (y, z))

@[simp] theorem vec3_zero (x y z : ℝ) : vec3 x y z 0 = x := rfl
@[simp] theorem vec3_one (x y z : ℝ) : vec3 x y z 1 = y := rfl
@[simp] theorem vec3_two (x y z : ℝ) : vec3 x y z 2 = z := rfl

theorem vec3_sub (x y z x' y' z' : ℝ) :
    vec3 x y z - vec3 x' y' z' = vec3 (x - x') (y - y') (z - z') := by
  funext i; fin_cases i <;> rfl

theorem measurable_vec3 : Measurable (fun p : ℝ × ℝ × ℝ => vec3 p.1 p.2.1 p.2.2) := by
  unfold vec3
  fun_prop

theorem lintegral_fin3 {F : (Fin 3 → ℝ) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y, F y = ∫⁻ x, ∫⁻ y, ∫⁻ z, F (vec3 x y z) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  have he := volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  set e2 := MeasurableEquiv.finTwoArrow (α := ℝ)
  have he2 := volume_preserving_finTwoArrow ℝ
  rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
  rw [show (volume : Measure (ℝ × (Fin 2 → ℝ))) = volume.prod volume from rfl]
  rw [lintegral_prod (fun a => F (e.symm a)) (hF.comp e.symm.measurable).aemeasurable]
  congr 1; funext x
  rw [← he2.symm.lintegral_comp_emb e2.symm.measurableEmbedding]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl]
  rw [lintegral_prod (fun a => F (e.symm (x, e2.symm a))) ?_]
  · rfl
  · exact (hF.comp (e.symm.measurable.comp (measurable_const.prodMk
      e2.symm.measurable))).aemeasurable


/-! ### The thin cylinder-annulus in coordinates -/

/-- `{|y₀| ≤ b, (a-b)² ≤ y₁² + y₂² ≤ (a+b)²}`: the `b`-neighbourhood of a circle of radius `a`
(times an interval), centred at `0`. -/
def Ann3 (a b : ℝ) : Set (Fin 3 → ℝ) :=
  {y | |y 0| ≤ b ∧ (a - b) ^ 2 ≤ y 1 ^ 2 + y 2 ^ 2 ∧ y 1 ^ 2 + y 2 ^ 2 ≤ (a + b) ^ 2}

theorem measurableSet_Ann3 (a b : ℝ) : MeasurableSet (Ann3 a b) := by
  have hq : Measurable fun y : Fin 3 → ℝ => y 1 ^ 2 + y 2 ^ 2 := by fun_prop
  have h0 : Measurable fun y : Fin 3 → ℝ => |y 0| := by fun_prop
  exact (measurableSet_le h0 measurable_const).inter
    ((measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const))

theorem neg_mem_Ann3 {a b : ℝ} {y : Fin 3 → ℝ} : -y ∈ Ann3 a b ↔ y ∈ Ann3 a b := by
  simp [Ann3, abs_neg]

/-- **Two-annuli bound (P1).** Two thin annuli whose centres are `ρ > 0` apart (in the circle
plane) meet in a set of measure `≤ 2b · (4ab/ρ) · 4√(ab)`. -/
theorem lintegral_Ann3_inter_le {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) (s ρ : ℝ) (hρ : 0 < ρ) :
    ∫⁻ y, (Ann3 a b).indicator 1 y * (Ann3 a b).indicator 1 (y - vec3 s ρ 0) ≤
      ENNReal.ofReal (2 * b) * ENNReal.ofReal (4 * a * b / ρ) *
        ENNReal.ofReal (2 * √(4 * a * b)) := by
  have hm := measurableSet_Ann3 a b
  rw [lintegral_fin3 (by
    exact ((measurable_one.indicator hm).mul ((measurable_one.indicator hm).comp
      (measurable_id.sub_const _))))]
  set J := Icc (ρ / 2 - 2 * a * b / ρ) (ρ / 2 + 2 * a * b / ρ)
  set Q : ℝ → Set ℝ := fun y =>
    {z : ℝ | (a - b) ^ 2 - y ^ 2 ≤ z ^ 2 ∧ z ^ 2 ≤ (a - b) ^ 2 - y ^ 2 + 4 * a * b}
  have hQm : ∀ y, MeasurableSet (Q y) := fun y =>
    (measurableSet_le measurable_const (by fun_prop : Measurable fun z : ℝ => z ^ 2)).inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ => z ^ 2) measurable_const)
  have hind : ∀ (S : Set ℝ) (t : ℝ), S.indicator (1 : ℝ → ℝ≥0∞) t ≠ ⊤ := fun S t => by
    by_cases h : t ∈ S <;> simp [h]
  have hpt : ∀ x y z, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) *
      (Ann3 a b).indicator 1 (vec3 x y z - vec3 s ρ 0) ≤
      ((Icc (-b) b).indicator 1 x * J.indicator 1 y) * (Q y).indicator 1 z := by
    intro x y z
    rw [vec3_sub]
    by_cases h1 : vec3 x y z ∈ Ann3 a b
    · by_cases h2 : vec3 (x - s) (y - ρ) (z - 0) ∈ Ann3 a b
      · rw [indicator_of_mem h1, indicator_of_mem h2]
        obtain ⟨hx, hq1, hq2⟩ := h1
        obtain ⟨-, hr1, hr2⟩ := h2
        simp only [vec3_zero, vec3_one, vec3_two, sub_zero] at hx hq1 hq2 hr1 hr2
        have hxI : x ∈ Icc (-b) b := abs_le.mp hx
        have hyJ : y ∈ J := by
          have hlo : -(4 * a * b) ≤ 2 * ρ * y - ρ ^ 2 := by nlinarith
          have hhi : 2 * ρ * y - ρ ^ 2 ≤ 4 * a * b := by nlinarith
          have h1 : ρ / 2 - y ≤ 2 * a * b / ρ := by rw [le_div_iff₀ hρ]; nlinarith
          have h2 : y - ρ / 2 ≤ 2 * a * b / ρ := by rw [le_div_iff₀ hρ]; nlinarith
          constructor <;> linarith
        have hz : z ∈ Q y := ⟨by linarith, by nlinarith⟩
        rw [indicator_of_mem hxI, indicator_of_mem hyJ, indicator_of_mem hz]
        simp
      · rw [indicator_of_notMem h2, mul_zero]; exact zero_le
    · rw [indicator_of_notMem h1, zero_mul]; exact zero_le
  set K := ENNReal.ofReal (2 * √(4 * a * b))
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, (Ann3 a b).indicator 1 (vec3 x y z) *
          (Ann3 a b).indicator 1 (vec3 x y z - vec3 s ρ 0)
      ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, ((Icc (-b) b).indicator 1 x * J.indicator 1 y) *
          (Q y).indicator 1 z :=
        lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun z => hpt x y z
    _ ≤ ∫⁻ x, ∫⁻ y, ((Icc (-b) b).indicator 1 x * J.indicator 1 y) * K := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (hind _ _) (hind _ _)),
          lintegral_indicator_one (hQm y)]
        exact mul_le_mul' le_rfl (volume_sq_mem_le _ _ (by nlinarith))
    _ = ENNReal.ofReal (2 * b) * ENNReal.ofReal (4 * a * b / ρ) * K := by
        have hJ : ∀ x, ∫⁻ y, ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x * J.indicator 1 y) * K =
            (Icc (-b) b).indicator 1 x * ENNReal.ofReal (4 * a * b / ρ) * K := by
          intro x
          rw [lintegral_mul_const (f := fun y => (Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x *
              J.indicator 1 y) _ (measurable_const.mul
              (measurable_one.indicator measurableSet_Icc)), lintegral_const_mul' _ _ (hind _ _),
            lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
          congr 3; ring
        simp_rw [hJ]
        have hIm : Measurable ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞)) :=
          measurable_one.indicator measurableSet_Icc
        rw [lintegral_mul_const _ (hIm.mul_const _), lintegral_mul_const _ hIm,
          lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 3; ring


/-- One "good" half of the thin annulus: where `|y₁| ≤ 4a/5`, the `y₂`-sections are `≤ 12b`. -/
theorem lintegral_Ann3_good_le {a b : ℝ} (hb : 0 < b) (hab : 8 * b ≤ a)
    {Φ : ℝ → ℝ → ℝ≥0∞} {g : ℝ → ℝ≥0∞}
    (hg : Measurable g) (hΦg : ∀ y z, Φ y z ≤ g y) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, (Ann3 a b).indicator 1 (vec3 x y z) *
        (Icc (-(4 * a / 5)) (4 * a / 5)).indicator 1 y * Φ y z ≤
      ENNReal.ofReal (2 * b) * (∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5), g y) *
        ENNReal.ofReal (12 * b) := by
  set I := Icc (-(4 * a / 5)) (4 * a / 5)
  set Sec : ℝ → Set ℝ := fun y =>
    {z : ℝ | (a - b) ^ 2 ≤ z ^ 2 + y ^ 2 ∧ z ^ 2 + y ^ 2 ≤ (a + b) ^ 2}
  have hSm : ∀ y, MeasurableSet (Sec y) := fun y =>
    (measurableSet_le measurable_const (by fun_prop : Measurable fun z : ℝ => z ^ 2 + y ^ 2)).inter
      (measurableSet_le (by fun_prop : Measurable fun z : ℝ => z ^ 2 + y ^ 2) measurable_const)
  have hind : ∀ (S : Set ℝ) (t : ℝ), S.indicator (1 : ℝ → ℝ≥0∞) t ≠ ⊤ := fun S t => by
    by_cases h : t ∈ S <;> simp [h]
  have hpt : ∀ x y z, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) *
      I.indicator 1 y * Φ y z ≤
      ((Icc (-b) b).indicator 1 x * I.indicator g y) * (Sec y).indicator 1 z := by
    intro x y z
    by_cases h1 : vec3 x y z ∈ Ann3 a b
    · by_cases hy : y ∈ I
      · obtain ⟨hx, hq1, hq2⟩ := id h1
        simp only [vec3_zero, vec3_one, vec3_two] at hx hq1 hq2
        have hz : z ∈ Sec y := ⟨by linarith, by linarith⟩
        rw [indicator_of_mem h1, indicator_of_mem hy, indicator_of_mem hy,
          indicator_of_mem (abs_le.mp hx), indicator_of_mem hz]
        simpa using hΦg y z
      · rw [indicator_of_notMem hy, mul_zero, zero_mul]; exact zero_le
    · rw [indicator_of_notMem h1, zero_mul, zero_mul]; exact zero_le
  have hIg : Measurable (I.indicator g) := hg.indicator measurableSet_Icc
  have hIm : Measurable ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_Icc
  calc ∫⁻ x, ∫⁻ y, ∫⁻ z, (Ann3 a b).indicator 1 (vec3 x y z) * I.indicator 1 y * Φ y z
      ≤ ∫⁻ x, ∫⁻ y, ∫⁻ z, ((Icc (-b) b).indicator 1 x * I.indicator g y) *
          (Sec y).indicator 1 z :=
        lintegral_mono fun x => lintegral_mono fun y => lintegral_mono fun z => hpt x y z
    _ ≤ ∫⁻ x, ∫⁻ y, ((Icc (-b) b).indicator 1 x * I.indicator g y) * ENNReal.ofReal (12 * b) := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (hSm y)),
          lintegral_indicator_one (hSm y)]
        by_cases hy : y ∈ I
        · exact mul_le_mul' le_rfl (volume_annulus_section_le hb hab (abs_le.mpr hy))
        · rw [indicator_of_notMem hy (f := g), mul_zero, zero_mul, zero_mul]
    _ = ENNReal.ofReal (2 * b) * (∫⁻ y in I, g y) * ENNReal.ofReal (12 * b) := by
        have hJ : ∀ x, ∫⁻ y, ((Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x * I.indicator g y) *
            ENNReal.ofReal (12 * b) =
            (Icc (-b) b).indicator 1 x * (∫⁻ y in I, g y) * ENNReal.ofReal (12 * b) := by
          intro x
          rw [lintegral_mul_const (f := fun y => (Icc (-b) b).indicator (1 : ℝ → ℝ≥0∞) x *
              I.indicator g y) _ (measurable_const.mul hIg), lintegral_const_mul' _ _ (hind _ _),
            lintegral_indicator measurableSet_Icc]
        simp_rw [hJ]
        rw [lintegral_mul_const _ (hIm.mul_const _), lintegral_mul_const _ hIm,
          lintegral_indicator_one measurableSet_Icc, Real.volume_Icc]
        congr 3; ring


theorem vec3_mem_Ann3_swap {a b x y z : ℝ} : vec3 x y z ∈ Ann3 a b ↔ vec3 x z y ∈ Ann3 a b := by
  simp only [Ann3, mem_ofPred_eq, vec3_zero, vec3_one, vec3_two, add_comm (y ^ 2)]

/-- **Integrals over the thin annulus.** If `Φ(y₁, y₂) ≤ g₁(y₁)` and `Φ(y₁, y₂) ≤ g₂(y₂)`, the
integral of `Φ` over `Ann3 a b` is controlled by one-dimensional integrals of `g₁`, `g₂` over
`[-4a/5, 4a/5]` (the annulus is covered by its two good halves). -/
theorem lintegral_Ann3_le {a b : ℝ} (hb : 0 < b) (hab : 8 * b ≤ a)
    {Φ : ℝ → ℝ → ℝ≥0∞} (hΦ : Measurable (Function.uncurry Φ)) {g₁ g₂ : ℝ → ℝ≥0∞}
    (hg₁ : Measurable g₁) (hg₂ : Measurable g₂) (h₁ : ∀ y z, Φ y z ≤ g₁ y)
    (h₂ : ∀ y z, Φ y z ≤ g₂ z) :
    ∫⁻ v, (Ann3 a b).indicator 1 v * Φ (v 1) (v 2) ≤
      ENNReal.ofReal (2 * b) * (∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5), g₁ y) *
          ENNReal.ofReal (12 * b) +
        ENNReal.ofReal (2 * b) * (∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5), g₂ y) *
          ENNReal.ofReal (12 * b) := by
  set I := Icc (-(4 * a / 5)) (4 * a / 5)
  have hm := measurableSet_Ann3 a b
  have hA : Measurable ((Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator hm
  have hIm : Measurable (I.indicator (1 : ℝ → ℝ≥0∞)) := measurable_one.indicator measurableSet_Icc
  have hΦv : Measurable fun v : Fin 3 → ℝ => Φ (v 1) (v 2) :=
    hΦ.comp (f := fun v : Fin 3 → ℝ => (v 1, v 2)) (by fun_prop)
  have hpt : ∀ v, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) v * Φ (v 1) (v 2) ≤
      (Ann3 a b).indicator 1 v * I.indicator 1 (v 1) * Φ (v 1) (v 2) +
        (Ann3 a b).indicator 1 v * I.indicator 1 (v 2) * Φ (v 1) (v 2) := by
    intro v
    by_cases h : v ∈ Ann3 a b
    · rw [indicator_of_mem h]
      obtain ⟨-, -, hq⟩ := id h
      by_cases hy : v 1 ∈ I
      · rw [indicator_of_mem hy]; simp
      · by_cases hz : v 2 ∈ I
        · rw [indicator_of_mem hz]; simp
        · exfalso
          have hy' : 4 * a / 5 < |v 1| := lt_of_not_ge fun h => hy (abs_le.mp h)
          have hz' : 4 * a / 5 < |v 2| := lt_of_not_ge fun h => hz (abs_le.mp h)
          have ha : 0 < a := by linarith
          have h1 : (4 * a / 5) ^ 2 < v 1 ^ 2 := by
            rw [← sq_abs (v 1)]; exact pow_lt_pow_left₀ hy' (by positivity) (by norm_num)
          have h2 : (4 * a / 5) ^ 2 < v 2 ^ 2 := by
            rw [← sq_abs (v 2)]; exact pow_lt_pow_left₀ hz' (by positivity) (by norm_num)
          nlinarith
    · rw [indicator_of_notMem h, zero_mul]; exact zero_le
  have hT1 : Measurable fun v : Fin 3 → ℝ =>
      (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) v * I.indicator 1 (v 1) * Φ (v 1) (v 2) :=
    (hA.mul (hIm.comp (measurable_pi_apply 1))).mul hΦv
  have hT2 : Measurable fun v : Fin 3 → ℝ =>
      (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) v * I.indicator 1 (v 2) * Φ (v 1) (v 2) :=
    (hA.mul (hIm.comp (measurable_pi_apply 2))).mul hΦv
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left hT1]
  gcongr
  · rw [lintegral_fin3 hT1]
    exact lintegral_Ann3_good_le hb hab hg₁ h₁
  · rw [lintegral_fin3 hT2]
    have hsw : ∀ x, ∫⁻ y, ∫⁻ z, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) *
        I.indicator 1 (vec3 x y z 2) * Φ (vec3 x y z 1) (vec3 x y z 2) =
        ∫⁻ z, ∫⁻ y, (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x z y) *
          I.indicator 1 z * (fun z y => Φ y z) z y := by
      intro x
      have hm2 : Measurable (Function.uncurry fun y z =>
          (Ann3 a b).indicator (1 : (Fin 3 → ℝ) → ℝ≥0∞) (vec3 x y z) *
            I.indicator 1 (vec3 x y z 2) * Φ (vec3 x y z 1) (vec3 x y z 2)) :=
        hT2.comp (measurable_vec3.comp (measurable_const.prodMk measurable_id))
      rw [lintegral_lintegral_swap hm2.aemeasurable]
      congr 1; funext z; congr 1; funext y
      simp only [vec3_one, vec3_two]
      congr 2
      by_cases h : vec3 x y z ∈ Ann3 a b
      · rw [indicator_of_mem h, indicator_of_mem (vec3_mem_Ann3_swap.1 h)]; rfl
      · rw [indicator_of_notMem h,
          indicator_of_notMem (fun h' => h (vec3_mem_Ann3_swap.2 h'))]
    simp_rw [hsw]
    exact lintegral_Ann3_good_le (Φ := fun z y => Φ y z) hb hab hg₂ (fun z y => h₂ y z)


theorem rpow_neg_half_anti {x y : ℝ≥0∞} (h : x ≤ y) :
    y ^ (-(1 / 2) : ℝ) ≤ x ^ (-(1 / 2) : ℝ) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow h (by norm_num))

/-- **Volume of the thin annulus**, `≤ 2 · 2b · (8a/5) · 12b`. -/
theorem volume_Ann3_le {a b : ℝ} (hb : 0 < b) (hab : 8 * b ≤ a) :
    ∫⁻ v, (Ann3 a b).indicator 1 v ≤ ENNReal.ofReal (77 * a * b ^ 2) := by
  have h := lintegral_Ann3_le (Φ := fun _ _ => 1) hb hab measurable_const measurable_const
    measurable_const (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  simp only [mul_one, setLIntegral_const, one_mul, Real.volume_Icc] at h
  refine h.trans ?_
  have ha : 0 < a := by linarith
  have h1 : (0 : ℝ) ≤ 2 * b * (4 * a / 5 - -(4 * a / 5)) := by nlinarith
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul h1,
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- **The `|·|^{-1/2}` integral over the thin annulus (P2).** For any point `p`,
`∫_{Ann3} ((p₁ - y₁)² + (p₂ - y₂)²)^{-1/4} ≤ 2 · 2b · 2(12a/5)^{1/2}/(1/2) · 12b`. -/
theorem lintegral_Ann3_dist_le {a b : ℝ} (hb : 0 < b) (hab : 8 * b ≤ a) (p₁ p₂ : ℝ) :
    ∫⁻ v, (Ann3 a b).indicator 1 v *
        ENNReal.ofReal (√((p₁ - v 1) ^ 2 + (p₂ - v 2) ^ 2)) ^ (-(1 / 2) : ℝ) ≤
      ENNReal.ofReal (300 * b ^ 2 * √a) := by
  have ha : 0 < a := by linarith
  have hR : 0 < 4 * a / 5 := by positivity
  have h := lintegral_Ann3_le (a := a) (b := b)
    (Φ := fun y z => ENNReal.ofReal (√((p₁ - y) ^ 2 + (p₂ - z) ^ 2)) ^ (-(1 / 2) : ℝ))
    (g₁ := fun y => ENNReal.ofReal |y - p₁| ^ (-(1 / 2) : ℝ))
    (g₂ := fun z => ENNReal.ofReal |z - p₂| ^ (-(1 / 2) : ℝ)) hb hab (by fun_prop)
    (by fun_prop) (by fun_prop)
    (fun y z => rpow_neg_half_anti (ENNReal.ofReal_le_ofReal (by
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))))
    (fun y z => rpow_neg_half_anti (ENNReal.ofReal_le_ofReal (by
      rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith))))
  refine h.trans ?_
  have hI := lintegral_Icc_abs_sub_rpow_neg (α := 1 / 2) (by norm_num) (by norm_num) hR
  have hI₁ := hI p₁
  have hI₂ := hI p₂
  calc ENNReal.ofReal (2 * b) * (∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5),
          ENNReal.ofReal |y - p₁| ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (12 * b) +
        ENNReal.ofReal (2 * b) * (∫⁻ y in Icc (-(4 * a / 5)) (4 * a / 5),
          ENNReal.ofReal |y - p₂| ^ (-(1 / 2) : ℝ)) * ENNReal.ofReal (12 * b)
      ≤ ENNReal.ofReal (2 * b) * (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ (1 - 1 / 2 : ℝ) /
          (1 - 1 / 2 : ℝ))) * ENNReal.ofReal (12 * b) +
        ENNReal.ofReal (2 * b) * (2 * ENNReal.ofReal ((3 * (4 * a / 5)) ^ (1 - 1 / 2 : ℝ) /
          (1 - 1 / 2 : ℝ))) * ENNReal.ofReal (12 * b) := by
        gcongr
    _ = ENNReal.ofReal (2 * (2 * b * (2 * ((3 * (4 * a / 5)) ^ (1 - 1 / 2 : ℝ) /
          (1 - 1 / 2))) * (12 * b))) := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
        congr 1; ring
    _ ≤ ENNReal.ofReal (300 * b ^ 2 * √a) := by
        apply ENNReal.ofReal_le_ofReal
        have hs : (3 * (4 * a / 5)) ^ (1 - 1 / 2 : ℝ) = √(12 / 5) * √a := by
          rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
            show 3 * (4 * a / 5) = 12 / 5 * a by ring, Real.sqrt_mul (by norm_num)]
        have h125 : √(12 / 5) ≤ 31 / 20 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        rw [hs, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
        have := Real.sqrt_nonneg a
        have hb2 : 0 ≤ b ^ 2 * √a := by positivity
        nlinarith [mul_le_mul_of_nonneg_right h125 hb2]

end ThinAnnulus

section HabCylinder

open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `‖x‖² - ⟨e, x⟩²`, the squared length of the part of `x` orthogonal to `e` (for `‖e‖ = 1`). -/
def perpSq (e x : R3) : ℝ := ‖x‖ ^ 2 - inner ℝ e x ^ 2

/-- The thin cylinder-annulus around `0`: `|⟨e,k⟩| ≤ δ` and `(a-δ)² ≤ ‖k_⊥‖² ≤ (a+δ)²`. -/
def habCyl0 (e : R3) (a δ : ℝ) : Set R3 :=
  {k | |inner ℝ e k| ≤ δ ∧ (a - δ) ^ 2 ≤ perpSq e k ∧ perpSq e k ≤ (a + δ) ^ 2}

theorem exists_basis_01 {u₁ u₂ : R3} (h₁ : ‖u₁‖ = 1) (h₂ : ‖u₂‖ = 1)
    (h₁₂ : inner ℝ u₁ u₂ = 0) : ∃ B : OrthonormalBasis (Fin 3) ℝ R3, B 0 = u₁ ∧ B 1 = u₂ := by
  set v : Fin 3 → R3 := ![u₁, u₂, u₂]
  have hv : Orthonormal ℝ (({0, 1} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [Set.domRestrict, v, h₁, h₂, h₁₂, real_inner_comm u₁ u₂]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, hB 0 (by simp), hB 1 (by simp)⟩

theorem exists_basis_0 {e : R3} (he : ‖e‖ = 1) :
    ∃ B : OrthonormalBasis (Fin 3) ℝ R3, B 0 = e := by
  set v : Fin 3 → R3 := ![e, e, e]
  have hv : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj
    subst hi hj
    simp [Set.domRestrict, v, he]
  obtain ⟨B, hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨B, hB 0 (by simp)⟩

theorem coordEquiv_sub (B : OrthonormalBasis (Fin 3) ℝ R3) (k w : R3) :
    coordEquiv B (k - w) = coordEquiv B k - coordEquiv B w := by
  funext i
  simp [coordEquiv_apply, inner_sub_right]

theorem perpSq_eq_coord {e : R3} (B : OrthonormalBasis (Fin 3) ℝ R3) (hB : B 0 = e) (k : R3) :
    perpSq e k = coordEquiv B k 1 ^ 2 + coordEquiv B k 2 ^ 2 := by
  rw [perpSq, norm_sq_eq_coord B, coordEquiv_apply B k 0, hB]
  ring

theorem mem_habCyl0_iff {e : R3} {a δ : ℝ} (B : OrthonormalBasis (Fin 3) ℝ R3) (hB : B 0 = e)
    (k : R3) : k ∈ habCyl0 e a δ ↔ coordEquiv B k ∈ Ann3 a δ := by
  simp only [habCyl0, Ann3, mem_ofPred_eq, perpSq_eq_coord B hB, coordEquiv_apply B k 0, hB]

theorem indicator_habCyl0 {e : R3} {a δ : ℝ} (B : OrthonormalBasis (Fin 3) ℝ R3) (hB : B 0 = e)
    (k : R3) : (habCyl0 e a δ).indicator (1 : R3 → ℝ≥0∞) k =
      (Ann3 a δ).indicator 1 (coordEquiv B k) := by
  by_cases h : k ∈ habCyl0 e a δ
  · rw [indicator_of_mem h, indicator_of_mem ((mem_habCyl0_iff B hB k).1 h)]; rfl
  · rw [indicator_of_notMem h,
      indicator_of_notMem (fun h' => h ((mem_habCyl0_iff B hB k).2 h'))]

theorem lintegral_comp_coordEquiv (B : OrthonormalBasis (Fin 3) ℝ R3) (F : (Fin 3 → ℝ) → ℝ≥0∞) :
    ∫⁻ k, F (coordEquiv B k) = ∫⁻ y, F y :=
  (measurePreserving_coordEquiv B).lintegral_comp_emb (coordEquiv B).measurableEmbedding F


theorem measurableSet_habCyl0 (e : R3) (a δ : ℝ) : MeasurableSet (habCyl0 e a δ) := by
  have hq : Measurable fun k : R3 => perpSq e k := by unfold perpSq; fun_prop
  have h0 : Measurable fun k : R3 => |inner ℝ e k| := by fun_prop
  exact (measurableSet_le h0 measurable_const).inter
    ((measurableSet_le measurable_const hq).inter (measurableSet_le hq measurable_const))

/-- Volume of the thin cylinder-annulus in `ℝ³`. -/
theorem volume_habCyl0_le {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a) :
    ∫⁻ k, (habCyl0 e a δ).indicator 1 k ≤ ENNReal.ofReal (77 * a * δ ^ 2) := by
  obtain ⟨B, hB⟩ := exists_basis_0 he
  simp_rw [indicator_habCyl0 B hB]
  rw [lintegral_comp_coordEquiv B (fun y => (Ann3 a δ).indicator 1 y)]
  exact volume_Ann3_le hδ haδ

/-- **(P2) in `ℝ³`.** -/
theorem lintegral_habCyl0_perp_le {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ)
    (haδ : 8 * δ ≤ a) (p : R3) :
    ∫⁻ s, (habCyl0 e a δ).indicator 1 s * ENNReal.ofReal (√(perpSq e (p - s))) ^ (-(1 / 2) : ℝ) ≤
      ENNReal.ofReal (300 * δ ^ 2 * √a) := by
  obtain ⟨B, hB⟩ := exists_basis_0 he
  have h := lintegral_Ann3_dist_le hδ haδ (coordEquiv B p 1) (coordEquiv B p 2)
  rw [← lintegral_comp_coordEquiv B] at h
  refine le_of_eq_of_le ?_ h
  congr 1; funext s
  rw [indicator_habCyl0 B hB, perpSq_eq_coord B hB, coordEquiv_sub]
  rfl

/-- **(P1) in `ℝ³`.** -/
theorem lintegral_habCyl0_inter_le {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : δ ≤ a)
    (w : R3) (hw : 0 < perpSq e w) :
    ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) ≤
      ENNReal.ofReal (2 * δ) * ENNReal.ofReal (4 * a * δ / √(perpSq e w)) *
        ENNReal.ofReal (2 * √(4 * a * δ)) := by
  set ρ := √(perpSq e w) with hρdef
  have hρ : 0 < ρ := Real.sqrt_pos.2 hw
  set w' := w - inner ℝ e w • e
  have hee : inner ℝ e e = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hw'sq : ‖w'‖ ^ 2 = perpSq e w := by
    rw [perpSq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [w', inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hee,
      real_inner_comm e w, RCLike.conj_to_real]
    ring
  have hw'n : ‖w'‖ = ρ := by
    rw [hρdef, ← hw'sq, Real.sqrt_sq (norm_nonneg _)]
  set u := ρ⁻¹ • w'
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, hw'n, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_cancel₀ hρ.ne']
  have heu : inner ℝ e u = 0 := by
    simp only [u, w', inner_smul_right, inner_sub_right, hee]; ring
  obtain ⟨B, hB0, hB1⟩ := exists_basis_01 he hu heu
  have hwdec : w = inner ℝ e w • e + ρ • u := by
    simp only [u, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, w']; abel
  have hcw : coordEquiv B w = vec3 (inner ℝ e w) ρ 0 := by
    have h20 : inner ℝ (B 2) e = (0 : ℝ) := by
      rw [← hB0]; exact B.orthonormal.2 (by decide)
    have h21 : inner ℝ (B 2) u = (0 : ℝ) := by
      rw [← hB1]; exact B.orthonormal.2 (by decide)
    have huu : inner ℝ u u = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hu]; norm_num
    funext i
    fin_cases i
    · simp [coordEquiv_apply, hB0]
    · simp only [coordEquiv_apply, hB1, Fin.mk_one, vec3_one]
      conv_lhs => rw [hwdec]
      rw [inner_add_right, inner_smul_right, inner_smul_right, huu, real_inner_comm e u, heu]
      ring
    · simp only [coordEquiv_apply]
      change inner ℝ (B 2) w = 0
      rw [hwdec, inner_add_right, inner_smul_right, inner_smul_right, h20, h21]; ring
  have h := lintegral_Ann3_inter_le hδ haδ (inner ℝ e w) ρ hρ
  rw [← lintegral_comp_coordEquiv B] at h
  refine le_of_eq_of_le ?_ h
  congr 1; funext v
  rw [indicator_habCyl0 B hB0, indicator_habCyl0 B hB0, coordEquiv_sub, hcw]


theorem neg_mem_habCyl0 {e : R3} {a δ : ℝ} {k : R3} : -k ∈ habCyl0 e a δ ↔ k ∈ habCyl0 e a δ := by
  simp [habCyl0, perpSq, inner_neg_right]

theorem le_rpow_half_mul {x T N : ℝ≥0∞} (hT : x ≤ T) (hN : x ≤ N) :
    x ≤ (T * N) ^ (1 / 2 : ℝ) := by
  have hx : x = (x * x) ^ (1 / 2 : ℝ) := by
    rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  rw [hx]
  exact ENNReal.rpow_le_rpow (mul_le_mul' hT hN) (by norm_num)

/-- The pointwise bound on the inner convolution `∫ 1_{C₀}(v) 1_{C₀}(v - w) dv`. -/
theorem lintegral_habCyl0_inter_le_rpow {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ)
    (haδ : 8 * δ ≤ a) (w : R3) :
    ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) ≤
      (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) * ENNReal.ofReal (4 * a * δ) *
        ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (√(perpSq e w)) ^ (-(1 / 2) : ℝ) := by
  have ha : 0 < a := by linarith
  set T := ENNReal.ofReal (77 * a * δ ^ 2)
  set M := ENNReal.ofReal (2 * δ) * ENNReal.ofReal (4 * a * δ) *
    ENNReal.ofReal (2 * √(4 * a * δ))
  have hT0 : T ≠ 0 := by simp only [T, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hM0 : M ≠ 0 := by
    simp only [M, mul_ne_zero_iff, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    refine ⟨⟨by positivity, by positivity⟩, by positivity⟩
  rcases le_or_gt (perpSq e w) 0 with hw | hw
  · rw [Real.sqrt_eq_zero'.2 hw, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (by norm_num), ENNReal.mul_top]
    · exact le_top
    · exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 (mul_ne_zero hT0 hM0))
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
          ENNReal.ofReal_ne_top))).ne'
  · have hρ : 0 < √(perpSq e w) := Real.sqrt_pos.2 hw
    have hI1 : ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) ≤ T := by
      refine (lintegral_mono fun v => ?_).trans (volume_habCyl0_le he hδ haδ)
      by_cases h : v - w ∈ habCyl0 e a δ
      · rw [indicator_of_mem h]; simp
      · rw [indicator_of_notMem h]; simp
    have hI2 := lintegral_habCyl0_inter_le he hδ (show δ ≤ a by linarith) w hw
    rw [ENNReal.ofReal_div_of_pos hρ] at hI2
    have hI2' : ∫⁻ v, (habCyl0 e a δ).indicator 1 v * (habCyl0 e a δ).indicator 1 (v - w) ≤
        M * (ENNReal.ofReal (√(perpSq e w)))⁻¹ := by
      refine hI2.trans_eq ?_
      simp only [M, div_eq_mul_inv]; ring
    refine (le_rpow_half_mul hI1 hI2').trans_eq ?_
    rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.inv_rpow,
      ← ENNReal.rpow_neg]

/-- **Triple self-convolution of the thin cylinder-annulus (rung 3b).** For any centre `c`,
`sup_η (1_C ⋆ 1_C ⋆ 1_C)(η) ≤ (T M)^{1/2} · 300 δ² √a`, with `T = 77 a δ²` (volume) and
`M = 2δ · 4aδ · 2√(4aδ)` (two-annuli bound). -/
theorem tripleConv_habCyl_le {e : R3} (he : ‖e‖ = 1) {a δ : ℝ} (hδ : 0 < δ) (haδ : 8 * δ ≤ a)
    (c η : R3) :
    tripleConv ({k | k - c ∈ habCyl0 e a δ}.indicator 1) η ≤
      (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) * ENNReal.ofReal (4 * a * δ) *
        ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (300 * δ ^ 2 * √a) := by
  set C0 := habCyl0 e a δ
  set Kc := (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) *
    ENNReal.ofReal (4 * a * δ) * ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ)
  have hC : ∀ k, {k | k - c ∈ C0}.indicator (1 : R3 → ℝ≥0∞) k = C0.indicator 1 (k - c) := by
    intro k
    by_cases h : k - c ∈ C0
    · rw [indicator_of_mem (show k ∈ {k | k - c ∈ C0} from h), indicator_of_mem h]; rfl
    · rw [indicator_of_notMem (show k ∉ {k | k - c ∈ C0} from h), indicator_of_notMem h]
  have hneg : ∀ k, C0.indicator (1 : R3 → ℝ≥0∞) (-k) = C0.indicator 1 k := by
    intro k
    by_cases h : k ∈ C0
    · rw [indicator_of_mem h, indicator_of_mem (neg_mem_habCyl0.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (neg_mem_habCyl0.1 h'))]
  have hind : ∀ k, C0.indicator (1 : R3 → ℝ≥0∞) k ≠ ⊤ := fun k => by
    by_cases h : k ∈ C0 <;> simp [h]
  unfold tripleConv
  simp_rw [hC]
  have hinner : ∀ t, ∫⁻ u, C0.indicator 1 (t - c) * C0.indicator 1 (u - c) *
      C0.indicator 1 (η - t - u - c) ≤
      C0.indicator 1 (t - c) * (Kc * ENNReal.ofReal (√(perpSq e (η - t - 2 • c))) ^
        (-(1 / 2) : ℝ)) := by
    intro t
    simp_rw [mul_assoc]
    rw [lintegral_const_mul' _ _ (hind _)]
    refine mul_le_mul' le_rfl ?_
    rw [← lintegral_add_right_eq_self (μ := (volume : Measure R3)) _ c]
    refine le_of_eq_of_le ?_ (lintegral_habCyl0_inter_le_rpow he hδ haδ (η - t - 2 • c))
    congr 1; funext v
    rw [add_sub_cancel_right, ← hneg (v - (η - t - 2 • c))]
    congr 3
    rw [two_smul]; abel
  refine (lintegral_mono hinner).trans ?_
  rw [← lintegral_add_right_eq_self (μ := (volume : Measure R3)) _ c]
  simp_rw [add_sub_cancel_right]
  have hrw : ∀ s, C0.indicator (1 : R3 → ℝ≥0∞) s * (Kc * ENNReal.ofReal
      (√(perpSq e (η - (s + c) - 2 • c))) ^ (-(1 / 2) : ℝ)) =
      Kc * (C0.indicator 1 s * ENNReal.ofReal (√(perpSq e ((η - 3 • c) - s))) ^
        (-(1 / 2) : ℝ)) := by
    intro s
    rw [show η - (s + c) - 2 • c = (η - 3 • c) - s by
      rw [succ_nsmul c 2, two_smul]; abel]
    ring
  simp_rw [hrw]
  rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)))]
  exact mul_le_mul' le_rfl (lintegral_habCyl0_perp_le he hδ haδ _)

end HabCylinder

section HabLemma33Shell

open Real

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem perpSq_nonneg {e : R3} (he : ‖e‖ = 1) (x : R3) : 0 ≤ perpSq e x := by
  have h := abs_real_inner_le_norm e x
  rw [he, one_mul] at h
  have h2 : inner ℝ e x ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold perpSq; linarith

theorem perpSq_smul (e : R3) (c : ℝ) (x : R3) : perpSq e (c • x) = c ^ 2 * perpSq e x := by
  simp only [perpSq, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem mem_habCyl0_of_smul {e : R3} {a δ c : ℝ} (hc : 0 < c) {x : R3}
    (h : c • x ∈ habCyl0 e a δ) : x ∈ habCyl0 e (a / c) (δ / c) := by
  obtain ⟨h1, h2, h3⟩ := h
  rw [inner_smul_right, abs_mul, abs_of_pos hc] at h1
  rw [perpSq_smul] at h2 h3
  have hc2 : 0 < c ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hc]; linarith
  · rw [show (a / c - δ / c) ^ 2 = (a - δ) ^ 2 / c ^ 2 by field_simp, div_le_iff₀ hc2]
    linarith
  · rw [show (a / c + δ / c) ^ 2 = (a + δ) ^ 2 / c ^ 2 by field_simp, le_div_iff₀ hc2]
    linarith

/-- The modulation `m(k) = max (|⟨e₁,k⟩|, |‖(k - τ e₂)_⊥‖ - τ|)`, comparable to the distance
from `k` to the characteristic circle `Σ_ζ = {⟨e₁,k⟩ = 0, ‖k - τ e₂‖ = τ}`. -/
def habMod (τ : ℝ) (F : HabFrame) (k : R3) : ℝ :=
  max |inner ℝ F.e1 k| |√(perpSq F.e1 (k - τ • F.e2)) - τ|

theorem habSym_re (τ : ℝ) (F : HabFrame) (k : R3) :
    (habSym τ F k).re = τ ^ 2 - perpSq F.e1 (k - τ • F.e2) - inner ℝ F.e1 k ^ 2 := by
  have h1 : inner ℝ F.e1 (k - τ • F.e2) = inner ℝ F.e1 k := by
    rw [inner_sub_right, inner_smul_right, F.inner_e1_e2]; ring
  have h2 : ‖k - τ • F.e2‖ ^ 2 = ‖k‖ ^ 2 - 2 * τ * inner ℝ F.e2 k + τ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, F.norm_e2, Real.norm_eq_abs,
      real_inner_comm]
    rw [mul_one, sq_abs]; ring
  simp only [habSym, perpSq, h1, h2, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

theorem habSym_im (τ : ℝ) (F : HabFrame) (k : R3) :
    (habSym τ F k).im = 2 * τ * inner ℝ F.e1 k := by
  rw [habSym]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im]
  ring

/-- On the dyadic modulation shell `l/2 < m ≤ l` (with `8 l ≤ τ`), `|p_ζ| ≥ τ l / 2`. -/
theorem habSym_norm_ge {τ l : ℝ} (hτ : 0 < τ) (hl : 0 < l) (h8 : 8 * l ≤ τ) (F : HabFrame)
    {k : R3} (h1 : l / 2 < habMod τ F k) (h2 : habMod τ F k ≤ l) :
    τ * l / 2 ≤ ‖habSym τ F k‖ := by
  set k1 := inner ℝ F.e1 k
  set P := perpSq F.e1 (k - τ • F.e2)
  have hP : 0 ≤ P := perpSq_nonneg F.norm_e1 _
  set r := √P
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = P := Real.sq_sqrt hP
  have hk1 : |k1| ≤ l := (le_max_left _ _).trans h2
  have hrt : |r - τ| ≤ l := (le_max_right _ _).trans h2
  by_cases hc : l / 2 < |k1|
  · have := Complex.abs_im_le_norm (habSym τ F k)
    rw [habSym_im, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)] at this
    nlinarith
  · replace hc := not_lt.1 hc
    have hm : l / 2 < |r - τ| := by
      rcases lt_max_iff.1 h1 with h | h
      · linarith
      · exact h
    have := Complex.abs_re_le_norm (habSym τ F k)
    rw [habSym_re] at this
    have hk1sq : k1 ^ 2 ≤ l ^ 2 / 4 := by
      have := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc); nlinarith
    rcases le_or_gt τ r with hrτ | hrτ
    · rw [abs_of_nonneg (by linarith)] at hm
      rw [abs_of_nonpos (by nlinarith)] at this
      nlinarith
    · rw [abs_of_neg (by linarith)] at hm
      rw [abs_of_neg (by linarith)] at hrt
      rw [abs_of_nonneg (by nlinarith)] at this
      nlinarith

theorem sub_mem_habCyl0_of_habMod_le {τ l : ℝ} (h8 : 8 * l ≤ τ) (hl : 0 < l)
    (F : HabFrame) {k : R3} (h : habMod τ F k ≤ l) :
    k - τ • F.e2 ∈ habCyl0 F.e1 τ l := by
  have hP : 0 ≤ perpSq F.e1 (k - τ • F.e2) := perpSq_nonneg F.norm_e1 _
  have hrr := Real.sq_sqrt hP
  have hr := Real.sqrt_nonneg (perpSq F.e1 (k - τ • F.e2))
  have hk1 : |inner ℝ F.e1 k| ≤ l := (le_max_left _ _).trans h
  have hrt := abs_le.1 ((le_max_right _ _).trans h :
    |√(perpSq F.e1 (k - τ • F.e2)) - τ| ≤ l)
  refine ⟨?_, ?_, ?_⟩
  · rwa [inner_sub_right, inner_smul_right, F.inner_e1_e2, mul_zero, sub_zero]
  · rw [← hrr]; exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  · rw [← hrr]; exact pow_le_pow_left₀ hr (by linarith) 2


/-- The numerical constant of (12): with `a = x⁴/2π`, `δ = y⁴/2π`, the triple-convolution bound
times `(2/(τ l))³` is at most `16 (y/x)⁵ = 16 (l/τ)^{5/4}`. -/
theorem habConst_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    √(77 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)) ^ 2 * (2 * (y ^ 4 / (2 * π)) *
        (4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π))) *
        (2 * √(4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)))))) *
      (300 * (y ^ 4 / (2 * π)) ^ 2 * √(x ^ 4 / (2 * π))) * (2 / (x ^ 4 * y ^ 4)) ^ 3 ≤
      16 * (y / x) ^ 5 := by
  set s := 2 * π with hs
  have hs6 : 6 < s := by have := Real.pi_gt_three; linarith
  have hs0 : 0 < s := by linarith
  have h4 : √(4 * (x ^ 4 / s) * (y ^ 4 / s)) = 2 * x ^ 2 * y ^ 2 / s := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; ring
  rw [h4]
  have hTM : √(77 * (x ^ 4 / s) * (y ^ 4 / s) ^ 2 * (2 * (y ^ 4 / s) *
      (4 * (x ^ 4 / s) * (y ^ 4 / s)) * (2 * (2 * x ^ 2 * y ^ 2 / s)))) ≤
      50 * x ^ 5 * y ^ 9 / s ^ 3 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [show 77 * (x ^ 4 / s) * (y ^ 4 / s) ^ 2 * (2 * (y ^ 4 / s) *
      (4 * (x ^ 4 / s) * (y ^ 4 / s)) * (2 * (2 * x ^ 2 * y ^ 2 / s))) =
      2464 * x ^ 10 * y ^ 18 / s ^ 7 by field_simp; ring,
      show (50 * x ^ 5 * y ^ 9 / s ^ 3) ^ 2 = 2500 * x ^ 10 * y ^ 18 / s ^ 6 by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < x ^ 10 * y ^ 18 * s ^ 6 := by positivity
    nlinarith
  have ha : √(x ^ 4 / s) ≤ x ^ 2 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [← pow_mul]
    exact div_le_self (by positivity) (by linarith)
  calc _ ≤ (50 * x ^ 5 * y ^ 9 / s ^ 3) * (300 * (y ^ 4 / s) ^ 2 * x ^ 2) *
        (2 / (x ^ 4 * y ^ 4)) ^ 3 := by gcongr
    _ = 120000 / s ^ 5 * (y / x) ^ 5 := by field_simp; ring
    _ ≤ 16 * (y / x) ^ 5 := by
        gcongr
        rw [div_le_iff₀ (by positivity)]
        have : (6 : ℝ) ^ 5 ≤ s ^ 5 := pow_le_pow_left₀ (by norm_num) hs6.le 5
        nlinarith


theorem freq_sub_smul (τ : ℝ) (v ξ : R3) :
    freq ξ - τ • v = (2 * π) • (ξ - (τ / (2 * π)) • v) := by
  rw [freq, smul_sub, smul_smul, mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]

/-- **Haberman's Lemma 3.3 (12) in 3D, with gain `(l/τ)^{5/24}`** (AH81 rung 3c). If the
Fourier transform `G = ĝ` lives on the dyadic modulation shell `l/2 < m(2πξ) ≤ l`
(`8 l ≤ τ`), then `‖g‖₆⁶ ≤ 16 (l/τ)^{5/4} ‖g‖⁶_{X^{1/2}_ζ}`. The paper's gain is `(l/τ)^{1/3}`
via endpoint Stein–Tomas; any gain above `1/6` suffices for Lemma 4.1, and `5/24` comes from
the triple-convolution bound `tripleConv_habCyl_le`. -/
theorem habLemma33_12 {τ l : ℝ} (hτ : 0 < τ) (hl : 0 < l) (h8 : 8 * l ≤ τ) (F : HabFrame)
    {G : R3 → ℂ} (hGm : Measurable G) (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGE : ∀ ξ, G ξ ≠ 0 → l / 2 < habMod τ F (freq ξ) ∧ habMod τ F (freq ξ) ≤ l) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      ENNReal.ofReal (16 * (l / τ) ^ (5 / 4 : ℝ)) * habXHat τ F (1 / 2) G ^ 3 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a := τ / (2 * π) with ha_def
  set δ := l / (2 * π) with hδ_def
  have hδ : 0 < δ := by positivity
  have haδ : 8 * δ ≤ a := by
    rw [hδ_def, ha_def, mul_div_assoc']; exact div_le_div_of_nonneg_right h8 h2π.le
  set S := {ξ : R3 | ξ - a • F.e2 ∈ habCyl0 F.e1 a δ}
  have hS : MeasurableSet S :=
    (measurableSet_habCyl0 _ _ _).preimage (by fun_prop : Measurable fun ξ : R3 => ξ - a • F.e2)
  have hGS : ∀ ξ, ξ ∉ S → G ξ = 0 := by
    intro ξ hξ
    by_contra h0
    apply hξ
    have hm := sub_mem_habCyl0_of_habMod_le h8 hl F (hGE ξ h0).2
    rw [freq_sub_smul] at hm
    have hm' := mem_habCyl0_of_smul h2π hm
    change ξ - a • F.e2 ∈ habCyl0 F.e1 a δ
    exact hm'
  set Kc := (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) *
    ENNReal.ofReal (4 * a * δ) * ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ)
  set K := Kc * ENNReal.ofReal (300 * δ ^ 2 * √a)
  have hK : K ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top))) ENNReal.ofReal_ne_top
  have step1 := eLpNorm_fourierInv_six_pow_le hS hGm hG1 hG2 hGS hK
    (fun η => tripleConv_habCyl_le F.norm_e1 hδ haδ (a • F.e2) η)
  -- `‖G‖₂² ≤ (2/(τ l)) ‖G‖²_X` on the shell
  have hL2 : ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (2 / (τ * l)) * habXHat τ F (1 / 2) G := by
    rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    by_cases h0 : G ξ = 0
    · simp [h0]
    obtain ⟨h1, h2⟩ := hGE ξ h0
    have hp := habSym_norm_ge hτ hl h8 F h1 h2
    have h1le : 1 ≤ ENNReal.ofReal (2 / (τ * l)) *
        (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
      rw [ENNReal.rpow_one]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (2 / (τ * l) * ‖habSym τ F (freq ξ)‖) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
        _ = ENNReal.ofReal (2 / (τ * l)) * ‖habSym τ F (freq ξ)‖ₑ := by
            rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
        _ ≤ _ := mul_le_mul' le_rfl le_self_add
    calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
  have step2 : eLpNorm G 2 volume ^ 6 ≤
      ENNReal.ofReal (2 / (τ * l)) ^ 3 * habXHat τ F (1 / 2) G ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, eLpNorm_two_pow hGm.aestronglyMeasurable,
      ← mul_pow]
    exact pow_le_pow_left₀ zero_le hL2 3
  -- the constant
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ τ = x ^ 4 :=
    ⟨τ ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ l = y ^ 4 :=
    ⟨l ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hl.le]; norm_num⟩
  have hgain : (y ^ 4 / x ^ 4) ^ (5 / 4 : ℝ) = (y / x) ^ 5 := by
    rw [← div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hKr : K * ENNReal.ofReal (2 / (x ^ 4 * y ^ 4)) ^ 3 ≤
      ENNReal.ofReal (16 * (y ^ 4 / x ^ 4) ^ (5 / 4 : ℝ)) := by
    rw [hgain]
    simp only [K, Kc]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (habConst_le hx hy)
  calc eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ K * eLpNorm G 2 volume ^ 6 := step1
    _ ≤ K * (ENNReal.ofReal (2 / (x ^ 4 * y ^ 4)) ^ 3 * habXHat (x ^ 4) F (1 / 2) G ^ 3) :=
        mul_le_mul' le_rfl step2
    _ = (K * ENNReal.ofReal (2 / (x ^ 4 * y ^ 4)) ^ 3) * habXHat (x ^ 4) F (1 / 2) G ^ 3 :=
        (mul_assoc _ _ _).symm
    _ ≤ _ := mul_le_mul' hKr le_rfl

end HabLemma33Shell

section HabLemma33Full

open Real Metric LineDeriv
open scoped SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The generic `L⁶` bound against the `X^{1/2}_ζ` norm: support in `S`, a triple-convolution
bound `K` for `1_S`, and a lower bound `w` for the weight `|p_ζ| + τ` on the support. -/
theorem eLpNorm_fourierInv_six_pow_le_habXHat {τ : ℝ} (F : HabFrame) {S : Set R3}
    (hS : MeasurableSet S) {G : R3 → ℂ} (hGm : Measurable G) (hG1 : Integrable G)
    (hG2 : MemLp G 2) (hGS : ∀ ξ, ξ ∉ S → G ξ = 0) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (hKS : ∀ η, tripleConv (S.indicator 1) η ≤ K) {w : ℝ} (hw : 0 < w)
    (hpw : ∀ ξ, G ξ ≠ 0 → w ≤ ‖habSym τ F (freq ξ)‖ + τ) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤
      K * ENNReal.ofReal (1 / w) ^ 3 * habXHat τ F (1 / 2) G ^ 3 := by
  have step1 := eLpNorm_fourierInv_six_pow_le hS hGm hG1 hG2 hGS hK hKS
  have hL2 : ∫⁻ ξ, ‖G ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (1 / w) * habXHat τ F (1 / 2) G := by
    rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun ξ => ?_
    by_cases h0 : G ξ = 0
    · simp [h0]
    have hp := hpw ξ h0
    have h1le : 1 ≤ ENNReal.ofReal (1 / w) *
        (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) ^ (1 : ℝ) := by
      rw [ENNReal.rpow_one]
      calc (1 : ℝ≥0∞) = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
        _ ≤ ENNReal.ofReal (1 / w * (‖habSym τ F (freq ξ)‖ + τ)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_mul_eq_mul_div, le_div_iff₀ hw]; linarith
        _ ≤ ENNReal.ofReal (1 / w) * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) := by
            rw [ENNReal.ofReal_mul (by positivity)]
            refine mul_le_mul' le_rfl ?_
            rw [← ofReal_norm]
            exact ENNReal.ofReal_add_le
    calc ‖G ξ‖ₑ ^ 2 = 1 * ‖G ξ‖ₑ ^ 2 := (one_mul _).symm
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul' h1le le_rfl
  have step2 : eLpNorm G 2 volume ^ 6 ≤
      ENNReal.ofReal (1 / w) ^ 3 * habXHat τ F (1 / 2) G ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, eLpNorm_two_pow hGm.aestronglyMeasurable,
      ← mul_pow]
    exact pow_le_pow_left₀ zero_le hL2 3
  calc eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ K * eLpNorm G 2 volume ^ 6 := step1
    _ ≤ K * (ENNReal.ofReal (1 / w) ^ 3 * habXHat τ F (1 / 2) G ^ 3) :=
        mul_le_mul' le_rfl step2
    _ = _ := (mul_assoc _ _ _).symm

/-- Away from the characteristic circle (`m > τ/8`), `|p_ζ| ≥ τ²/5`. -/
theorem habSym_norm_ge_far {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {k : R3}
    (h : τ / 8 < habMod τ F k) : τ ^ 2 / 5 ≤ ‖habSym τ F k‖ := by
  set k1 := inner ℝ F.e1 k
  set P := perpSq F.e1 (k - τ • F.e2)
  have hP : 0 ≤ P := perpSq_nonneg F.norm_e1 _
  set r := √P
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = P := Real.sq_sqrt hP
  by_cases hc : τ / 8 < |k1|
  · have := Complex.abs_im_le_norm (habSym τ F k)
    rw [habSym_im, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * τ)] at this
    nlinarith
  · replace hc := not_lt.1 hc
    have hm : τ / 8 < |r - τ| := by
      rcases lt_max_iff.1 h with h | h
      · linarith
      · exact h
    have := Complex.abs_re_le_norm (habSym τ F k)
    rw [habSym_re] at this
    have hk1sq : k1 ^ 2 ≤ τ ^ 2 / 64 := by
      have := sq_le_sq' (neg_le_of_abs_le hc) (le_of_abs_le hc); nlinarith
    rcases le_or_gt τ r with hrτ | hrτ
    · rw [abs_of_nonneg (by linarith)] at hm
      rw [abs_of_nonpos (by nlinarith)] at this
      nlinarith
    · rw [abs_of_neg (by linarith)] at hm
      rw [abs_of_nonneg (by nlinarith)] at this
      nlinarith

/-- `1_S ⋆ 1_S ⋆ 1_S ≤ |S|²`. -/
theorem tripleConv_indicator_le_volume_sq {S : Set R3} (hS : MeasurableSet S) (η : R3) :
    tripleConv (S.indicator 1) η ≤ volume S ^ 2 := by
  have h1 : ∀ x : R3, S.indicator (1 : R3 → ℝ≥0∞) x ≤ 1 := fun x => by
    by_cases h : x ∈ S <;> simp [h]
  unfold tripleConv
  calc ∫⁻ t, ∫⁻ u, S.indicator 1 t * S.indicator 1 u * S.indicator 1 (η - t - u)
      ≤ ∫⁻ t, ∫⁻ u, S.indicator 1 t * S.indicator (1 : R3 → ℝ≥0∞) u := by
        refine lintegral_mono fun t => lintegral_mono fun u => ?_
        calc _ ≤ S.indicator 1 t * S.indicator 1 u * 1 := mul_le_mul' le_rfl (h1 _)
          _ = _ := mul_one _
    _ = volume S ^ 2 := by
        simp_rw [lintegral_const_mul' _ _ (ne_top_of_le_ne_top ENNReal.one_ne_top (h1 _))]
        rw [lintegral_mul_const _ (measurable_one.indicator hS), lintegral_indicator_one hS, sq]


open Filter Topology in
/-- **Sobolev `Ḣ¹ ⊂ L⁶` in `ℝ³` without compact support.** Mathlib's Gagliardo–Nirenberg–Sobolev
inequality is stated for compactly supported `C¹` functions; a cutoff `χ(x/(n+1))` and Fatou
extend it to `C¹` functions with `v, ∇v ∈ L²`, with the same constant. -/
theorem eLpNorm_six_le_fderiv {v : R3 → ℂ} (hv : ContDiff ℝ 1 v) (hv2 : MemLp v 2) :
    eLpNorm v 6 volume ≤
      SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2 * eLpNorm (fderiv ℝ v) 2 volume := by
  set C := SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2
  let χ : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 1 (⇑χ) := χ.contDiff
  have hχcs : HasCompactSupport (⇑χ) := χ.hasCompactSupport
  obtain ⟨M, hM⟩ := (hχcs.fderiv (𝕜 := ℝ)).exists_bound_of_continuous
    (hχ.continuous_fderiv one_ne_zero)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set c : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hc0 : ∀ n, 0 < c n := fun n => by positivity
  set g : ℕ → R3 → ℝ := fun n x => χ (c n • x)
  set w : ℕ → R3 → ℂ := fun n x => g n x • v x
  have hg : ∀ n, ContDiff ℝ 1 (g n) := fun n => hχ.comp (contDiff_const_smul _)
  have hgcs : ∀ n, HasCompactSupport (g n) := fun n =>
    hχcs.comp_isClosedEmbedding (Homeomorph.smulOfNeZero (c n) (hc0 n).ne').isClosedEmbedding
  have hw : ∀ n, ContDiff ℝ 1 (w n) := fun n => (hg n).smul hv
  have hwcs : ∀ n, HasCompactSupport (w n) := fun n => (hgcs n).smul_right
  have hGNS : ∀ n, eLpNorm (w n) 6 volume ≤ C * eLpNorm (fderiv ℝ (w n)) 2 volume := by
    intro n
    have := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℂ) volume (hw n) (hwcs n)
      (p := 2) (p' := 6) (by norm_num) (by simp) (by simp; norm_num)
    exact_mod_cast this
  -- the derivative of the cutoff product
  have hDg : ∀ n x, ‖fderiv ℝ (g n) x‖ ≤ c n * M := by
    intro n x
    have : fderiv ℝ (g n) x = c n • fderiv ℝ (⇑χ) (c n • x) := fderiv_comp_smul _
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 n)]
    exact mul_le_mul_of_nonneg_left (hM _) (hc0 n).le
  have hg1 : ∀ n x, ‖g n x‖ ≤ 1 := fun n x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (χ.nonneg)]; exact χ.le_one
  have hDw : ∀ n x, ‖fderiv ℝ (w n) x‖ ≤ ‖fderiv ℝ v x‖ + c n * M * ‖v x‖ := by
    intro n x
    have hd : fderiv ℝ (w n) x = g n x • fderiv ℝ v x + (fderiv ℝ (g n) x).smulRight (v x) :=
      fderiv_smul (((hg n).differentiable one_ne_zero) x) ((hv.differentiable one_ne_zero) x)
    rw [hd]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      calc ‖g n x‖ * ‖fderiv ℝ v x‖ ≤ 1 * ‖fderiv ℝ v x‖ :=
            mul_le_mul_of_nonneg_right (hg1 n x) (norm_nonneg _)
        _ = _ := one_mul _
    · rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul_of_nonneg_right (hDg n x) (norm_nonneg _)
  have hDvm : AEStronglyMeasurable (fderiv ℝ v) volume :=
    (hv.continuous_fderiv one_ne_zero).aestronglyMeasurable
  have hvm : AEStronglyMeasurable v volume := hv.continuous.aestronglyMeasurable
  have hbound : ∀ n, eLpNorm (fderiv ℝ (w n)) 2 volume ≤
      eLpNorm (fderiv ℝ v) 2 volume + ENNReal.ofReal (c n * M) * eLpNorm v 2 volume := by
    intro n
    calc eLpNorm (fderiv ℝ (w n)) 2 volume
        ≤ eLpNorm (fun x => ‖fderiv ℝ v x‖ + c n * M * ‖v x‖) 2 volume := by
          exact eLpNorm_mono ((hw n).continuous_fderiv one_ne_zero).aestronglyMeasurable
            fun x => ((hDw n x).trans (le_abs_self _)).trans_eq
            (Real.norm_eq_abs _).symm
      _ ≤ eLpNorm (fun x => ‖fderiv ℝ v x‖) 2 volume +
            eLpNorm (fun x => c n * M * ‖v x‖) 2 volume :=
          eLpNorm_add_le (f := fun x => ‖fderiv ℝ v x‖) (g := fun x => c n * M * ‖v x‖)
            (by norm_num)
      _ = _ := by
          rw [eLpNorm_norm _ hDvm]
          congr 1
          rw [show (fun x => c n * M * ‖v x‖) = (c n * M) • (fun x => ‖v x‖) by
            funext x; simp [smul_eq_mul]]
          rw [eLpNorm_const_smul, eLpNorm_norm _ hvm, Real.eNorm_eq_ofReal (by positivity)]
  -- Fatou
  have hlim : ∀ x, Tendsto (fun n => w n x) atTop (𝓝 (v x)) := by
    intro x
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
    filter_upwards [eventually_ge_atTop N] with n hn
    have hcx : c n • x ∈ closedBall (0 : R3) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hc0 n)]
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    simp only [w, g, χ.one_of_mem_closedBall hcx, one_smul]
  have hF := Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 6)
    (fun n => (hw n).continuous.aestronglyMeasurable) v hvm (ae_of_all _ hlim)
  have hc_t : Tendsto (fun n => ENNReal.ofReal (c n * M)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.congr
      (fun n => by simp [c, one_div])
    simpa using this.mul_const M
  have hv2' : eLpNorm v 2 volume ≠ ⊤ := hv2.eLpNorm_ne_top
  have hT : Tendsto (fun n => C * (eLpNorm (fderiv ℝ v) 2 volume +
      ENNReal.ofReal (c n * M) * eLpNorm v 2 volume)) atTop
      (𝓝 (C * (eLpNorm (fderiv ℝ v) 2 volume + 0 * eLpNorm v 2 volume))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.coe_ne_top)
    exact tendsto_const_nhds.add (ENNReal.Tendsto.mul_const hc_t (Or.inr hv2'))
  rw [zero_mul, add_zero] at hT
  calc eLpNorm v 6 volume ≤ atTop.liminf fun n => eLpNorm (w n) 6 volume := hF
    _ ≤ atTop.liminf fun n => C * (eLpNorm (fderiv ℝ v) 2 volume +
          ENNReal.ofReal (c n * M) * eLpNorm v 2 volume) :=
        liminf_le_liminf (Eventually.of_forall fun n =>
          (hGNS n).trans (mul_le_mul' le_rfl (hbound n)))
    _ = _ := hT.liminf_eq


theorem eLpNorm_two_pow_gen {α Fs : Type*} [MeasurableSpace α] [NormedAddCommGroup Fs]
    {μ : Measure α} {f : α → Fs} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num

/-- `‖L‖² ≤ Σᵢ ‖L eᵢ‖²` for a linear map out of `ℝ³` (standard basis). -/
theorem norm_sq_clm_le_sum (L : R3 →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ ∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2 := by
  set A := √(∑ i, ‖L (EuclideanSpace.single i 1)‖ ^ 2)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hL : ‖L‖ ≤ A := by
    refine ContinuousLinearMap.opNorm_le_bound _ hA fun h => ?_
    have hh : h = ∑ i, h i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    have hLh : L h = ∑ i, h i • L (EuclideanSpace.single i 1) := by
      conv_lhs => rw [hh]
      simp [map_sum]
    rw [hLh]
    calc ‖∑ i, h i • L (EuclideanSpace.single i 1)‖
        ≤ ∑ i, |h i| * ‖L (EuclideanSpace.single i 1)‖ := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          simp
      _ ≤ √(∑ i, |h i| ^ 2) * A := by
          have := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => |h i|)
            (fun i => ‖L (EuclideanSpace.single i 1)‖)
          exact this
      _ = A * ‖h‖ := by
          rw [mul_comm, EuclideanSpace.norm_eq]
          simp [sq_abs]
  calc ‖L‖ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hL 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- **Plancherel for the gradient**: `‖∇v‖₂² ≤ ∫ |2πξ|² |v̂(ξ)|²`. -/
theorem eLpNorm_fderiv_sq_le (v : 𝓢(R3, ℂ)) :
    eLpNorm (fderiv ℝ ⇑v) 2 volume ^ 2 ≤
      ∫⁻ ξ, ‖freq ξ‖ₑ ^ 2 * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
  set b : Fin 3 → R3 := fun i => EuclideanSpace.single i 1
  have hDv : Continuous (fderiv ℝ ⇑v) := (v.smooth ⊤).continuous_fderiv (by simp)
  rw [eLpNorm_two_pow_gen hDv.aestronglyMeasurable]
  have hpt : ∀ x, ‖fderiv ℝ (⇑v) x‖ₑ ^ 2 ≤ ∑ i, ‖(∂_{b i} v : 𝓢(R3, ℂ)) x‖ₑ ^ 2 := by
    intro x
    have := norm_sq_clm_le_sum (fderiv ℝ (⇑v) x)
    simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal this
  have hd : ∀ i ξ, (𝓕 (∂_{b i} v) : 𝓢(R3, ℂ)) ξ =
      (2 * π * Complex.I) • ((inner ℝ ξ (b i) : ℝ) • (𝓕 v : 𝓢(R3, ℂ)) ξ) := by
    intro i ξ
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply (Function.hasTemperateGrowth_inner_left (b i)),
      Complex.real_smul]
  have hPl : ∀ i, ∫⁻ x, ‖(∂_{b i} v : 𝓢(R3, ℂ)) x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖(𝓕 (∂_{b i} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by
    intro i
    set w : 𝓢(R3, ℂ) := ∂_{b i} v
    rw [← eLpNorm_two_pow w.continuous.aestronglyMeasurable,
      ← eLpNorm_two_pow (𝓕 w).continuous.aestronglyMeasurable,
      SchwartzMap.fourier_coe, eLpNorm_fourier_two_eq w.integrable (w.memLp 2)]
  calc ∫⁻ x, ‖fderiv ℝ (⇑v) x‖ₑ ^ 2 ≤ ∫⁻ x, ∑ i, ‖(∂_{b i} v : 𝓢(R3, ℂ)) x‖ₑ ^ 2 :=
        lintegral_mono hpt
    _ = ∑ i, ∫⁻ x, ‖(∂_{b i} v : 𝓢(R3, ℂ)) x‖ₑ ^ 2 :=
        lintegral_finsetSum _ fun i _ => ((SchwartzMap.continuous _).eNorm.measurable.pow_const 2)
    _ = ∑ i, ∫⁻ ξ, ‖(𝓕 (∂_{b i} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 := by simp_rw [hPl]
    _ = ∫⁻ ξ, ∑ i, ‖(𝓕 (∂_{b i} v) : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 :=
        (lintegral_finsetSum _ fun i _ =>
          ((SchwartzMap.continuous _).eNorm.measurable.pow_const 2)).symm
    _ = _ := by
        refine lintegral_congr fun ξ => ?_
        simp_rw [hd]
        have hn : ‖freq ξ‖ ^ 2 = ∑ i, (2 * π * ξ i) ^ 2 := by
          rw [norm_sq_eq_sum]; simp [freq]
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), hn,
          ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hib : inner ℝ ξ (b i) = ξ i := by simp [b, EuclideanSpace.inner_single_right]
        rw [hib, eNorm_smul, eNorm_smul, mul_pow, mul_pow, ← mul_assoc]
        congr 1
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp [abs_of_pos Real.pi_pos, mul_pow]


theorem fourierInv_add_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g) :
    𝓕⁻ (f + g) = 𝓕⁻ f + 𝓕⁻ g := by
  have hL : Continuous fun p : R3 × R3 => (-innerₗ R3) p.1 p.2 := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]; exact continuous_inner.neg
  exact VectorFourier.fourierIntegral_add Real.continuous_fourierChar hL hf hg

theorem fourierInv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → R3 → ℂ)
    (hf : ∀ i ∈ s, Integrable (f i)) : 𝓕⁻ (∑ i ∈ s, f i) = ∑ i ∈ s, 𝓕⁻ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => funext w; simp [Real.fourierInv_eq]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      fourierInv_add_of_integrable (hf i (Finset.mem_insert_self _ _))
        (integrable_finsetSum' _ fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem continuous_fourierInv_of_integrable {f : R3 → ℂ} (hf : Integrable f) :
    Continuous (𝓕⁻ f) := by
  rw [Real.fourierInv_eq_fourier_comp_neg]
  exact continuous_fourier_of_integrable (hf.comp_neg)

theorem le_of_pow_six_le {a B X : ℝ≥0∞} (h : a ^ 6 ≤ B * X ^ 3) :
    a ≤ B ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
  have := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ← ENNReal.rpow_natCast X, ← ENNReal.rpow_mul] at this
  norm_num at this
  exact this

theorem shell_const_le (j : ℕ) :
    (16 * (1 / (8 * 2 ^ j)) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) ≤
      2 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ j := by
  have h1 : (1 / (8 * 2 ^ j) : ℝ) ≤ (1 / 2) ^ j := by
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) (by
      have : (1 : ℝ) ≤ 8 := by norm_num
      nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) j])
  calc (16 * (1 / (8 * 2 ^ j)) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ)
      ≤ (16 * ((1 / 2 : ℝ) ^ j) ^ (5 / 4 : ℝ)) ^ (1 / 6 : ℝ) := by gcongr
    _ = 16 ^ (1 / 6 : ℝ) * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ j := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        congr 2; ring
    _ ≤ 2 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ j := by
        gcongr
        rw [show (2 : ℝ) = (2 ^ (6 : ℝ)) ^ (1 / 6 : ℝ) by
          rw [← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)

theorem shell_sum_le (N : ℕ) :
    ∑ j ∈ Finset.range N, 2 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ j ≤
      2 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹ := by
  set r : ℝ := (1 / 2 : ℝ) ^ (5 / 24 : ℝ)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
  rw [← Finset.mul_sum, ← tsum_geometric_of_lt_one hr0 hr1]
  gcongr
  exact (summable_geometric_of_lt_one hr0 hr1).sum_le_tsum _ (fun j _ => by positivity)


/-- The bottom piece `m ≤ μ` (weight only `τ`), for `μ` small against `τ`. -/
theorem habLemma33_bottom {τ μ : ℝ} (hτ : 0 < τ) (hμ : 0 < μ) (h8 : 8 * μ ≤ τ) (hμ1 : μ ≤ 1)
    (hμτ : μ ≤ τ ^ 5 / 16) (F : HabFrame) {G : R3 → ℂ} (hGm : Measurable G)
    (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGE : ∀ ξ, G ξ ≠ 0 → habMod τ F (freq ξ) ≤ μ) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ ENNReal.ofReal 2 * habXHat τ F (1 / 2) G ^ 3 := by
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set a := τ / (2 * π) with ha_def
  set δ := μ / (2 * π) with hδ_def
  have hδ : 0 < δ := by positivity
  have haδ : 8 * δ ≤ a := by
    rw [hδ_def, ha_def, mul_div_assoc']; exact div_le_div_of_nonneg_right h8 h2π.le
  set S := {ξ : R3 | ξ - a • F.e2 ∈ habCyl0 F.e1 a δ}
  have hS : MeasurableSet S :=
    (measurableSet_habCyl0 _ _ _).preimage (by fun_prop : Measurable fun ξ : R3 => ξ - a • F.e2)
  have hGS : ∀ ξ, ξ ∉ S → G ξ = 0 := by
    intro ξ hξ
    by_contra h0
    apply hξ
    have hm := sub_mem_habCyl0_of_habMod_le h8 hμ F (hGE ξ h0)
    rw [freq_sub_smul] at hm
    have hm' := mem_habCyl0_of_smul h2π hm
    change ξ - a • F.e2 ∈ habCyl0 F.e1 a δ
    exact hm'
  set K := (ENNReal.ofReal (77 * a * δ ^ 2) * (ENNReal.ofReal (2 * δ) *
    ENNReal.ofReal (4 * a * δ) * ENNReal.ofReal (2 * √(4 * a * δ)))) ^ (1 / 2 : ℝ) *
    ENNReal.ofReal (300 * δ ^ 2 * √a)
  have hKr : K = ENNReal.ofReal (√(77 * a * δ ^ 2 * (2 * δ * (4 * a * δ) *
      (2 * √(4 * a * δ)))) * (300 * δ ^ 2 * √a)) := by
    simp only [K]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      ← ENNReal.ofReal_mul (by positivity)]
  have hK : K ≠ ⊤ := by rw [hKr]; exact ENNReal.ofReal_ne_top
  have step := eLpNorm_fourierInv_six_pow_le_habXHat F hS hGm hG1 hG2 hGS hK
    (fun η => tripleConv_habCyl_le F.norm_e1 hδ haδ (a • F.e2) η) hτ
    (fun ξ _ => le_add_of_nonneg_left (norm_nonneg _))
  refine step.trans (mul_le_mul' ?_ le_rfl)
  obtain ⟨x, hx, rfl⟩ : ∃ x, 0 < x ∧ τ = x ^ 4 :=
    ⟨τ ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num⟩
  obtain ⟨y, hy, rfl⟩ : ∃ y, 0 < y ∧ μ = y ^ 4 :=
    ⟨μ ^ (1 / 4 : ℝ), by positivity, by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hμ.le]; norm_num⟩
  have hc := habConst_le hx hy
  have hy1 : y ≤ 1 := by
    by_contra h; push Not at h
    have : 1 < y ^ 4 := one_lt_pow₀ h (by norm_num)
    linarith
  have hyx : y ≤ x ^ 5 / 2 := by
    have : y ^ 4 ≤ (x ^ 5 / 2) ^ 4 := by
      rw [div_pow, ← pow_mul]; norm_num; linarith [hμτ, show (x ^ 4) ^ 5 = x ^ 20 by ring]
    exact (pow_le_pow_iff_left₀ hy.le (by positivity) (by norm_num)).1 this
  have hy17 : y ^ 17 ≤ x ^ 5 := by
    have : y ^ 17 ≤ y := pow_le_of_le_one hy.le hy1 (by norm_num)
    nlinarith [pow_pos hx 5]
  rw [hKr, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set Kr := √(77 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)) ^ 2 * (2 * (y ^ 4 / (2 * π)) *
        (4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π))) *
        (2 * √(4 * (x ^ 4 / (2 * π)) * (y ^ 4 / (2 * π)))))) *
      (300 * (y ^ 4 / (2 * π)) ^ 2 * √(x ^ 4 / (2 * π)))
  have hKr0 : 0 ≤ Kr := by positivity
  have e1 : Kr * (1 / x ^ 4) ^ 3 = Kr * (2 / (x ^ 4 * y ^ 4)) ^ 3 * (y ^ 12 / 8) := by
    field_simp; ring
  have e2 : 16 * (y / x) ^ 5 * (y ^ 12 / 8) = 2 * (y ^ 17 / x ^ 5) := by field_simp; ring
  calc Kr * (1 / x ^ 4) ^ 3 = Kr * (2 / (x ^ 4 * y ^ 4)) ^ 3 * (y ^ 12 / 8) := e1
    _ ≤ 16 * (y / x) ^ 5 * (y ^ 12 / 8) := by gcongr
    _ = 2 * (y ^ 17 / x ^ 5) := e2
    _ ≤ 2 * 1 := by gcongr; rw [div_le_one (by positivity)]; exact hy17
    _ = 2 := mul_one _

/-- The middle piece: frequencies in the ball `‖2πξ‖ ≤ 8τ`, away from the circle (`m > τ/8`). -/
theorem habLemma33_mid {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G : R3 → ℂ} (hGm : Measurable G)
    (hG1 : Integrable G) (hG2 : MemLp G 2)
    (hGE : ∀ ξ, G ξ ≠ 0 → ξ ∈ closedBall (0 : R3) (4 * τ / π) ∧ τ / 8 < habMod τ F (freq ξ)) :
    eLpNorm (𝓕⁻ G) 6 volume ^ 6 ≤ ENNReal.ofReal 20000 * habXHat τ F (1 / 2) G ^ 3 := by
  have hS : MeasurableSet (closedBall (0 : R3) (4 * τ / π)) := measurableSet_closedBall
  have hK : volume (closedBall (0 : R3) (4 * τ / π)) ^ 2 ≠ ⊤ := by
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.pow_ne_top (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
      ENNReal.ofReal_ne_top)
  have step := eLpNorm_fourierInv_six_pow_le_habXHat F hS hGm hG1 hG2
    (fun ξ hξ => by by_contra h0; exact hξ (hGE ξ h0).1) hK
    (tripleConv_indicator_le_volume_sq hS) (by positivity : (0 : ℝ) < τ ^ 2 / 5)
    (fun ξ h0 => (habSym_norm_ge_far hτ F (hGE ξ h0).2).trans (le_add_of_nonneg_right hτ.le))
  refine step.trans (mul_le_mul' ?_ le_rfl)
  rw [EuclideanSpace.volume_closedBall_fin_three, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hπ : 3 < π := Real.pi_gt_three
  have hπ0 : 0 < π := Real.pi_pos
  rw [show ((4 * τ / π) ^ 3 * (π * 4 / 3)) ^ 2 * (1 / (τ ^ 2 / 5)) ^ 3 =
      8192000 / (9 * π ^ 4) by field_simp; ring, div_le_iff₀ (by positivity)]
  have : (81 : ℝ) ≤ π ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) hπ.le 4; norm_num at this; linarith
  nlinarith


theorem continuous_habMod (τ : ℝ) (F : HabFrame) :
    Continuous fun ξ : R3 => habMod τ F (freq ξ) := by
  unfold habMod perpSq freq
  fun_prop

/-- Peeling dyadic shells off the bottom piece. -/
theorem indicator_low_eq_sum {m : R3 → ℝ} (G : R3 → ℂ) (L : ℕ → ℝ)
    (hL : ∀ j, L (j + 1) = L j / 2) (hL0 : ∀ j, 0 ≤ L j) (n : ℕ) :
    {ξ | m ξ ≤ L 0}.indicator G = {ξ | m ξ ≤ L n}.indicator G +
      ∑ j ∈ Finset.range n, {ξ | L j / 2 < m ξ ∧ m ξ ≤ L j}.indicator G := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : {ξ | m ξ ≤ L n}.indicator G = {ξ | m ξ ≤ L (n + 1)}.indicator G +
        {ξ | L n / 2 < m ξ ∧ m ξ ≤ L n}.indicator G := by
      funext ξ
      simp only [Pi.add_apply, Set.indicator_apply, mem_ofPred_eq, hL n]
      by_cases h1 : m ξ ≤ L n / 2
      · have h2 : m ξ ≤ L n := by linarith [hL0 n]
        simp [h1, h2, not_lt.2 h1]
      · simp [h1, lt_of_not_ge h1]
    rw [ih, Finset.sum_range_succ, key]
    abel


theorem habXHat_mono {τ : ℝ} (F : HabFrame) {b : ℝ} {G H : R3 → ℂ} (h : ∀ ξ, ‖G ξ‖ ≤ ‖H ξ‖) :
    habXHat τ F b G ≤ habXHat τ F b H := by
  refine lintegral_mono fun ξ => mul_le_mul' le_rfl ?_
  have : ‖G ξ‖ₑ ≤ ‖H ξ‖ₑ := by
    rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (h ξ)
  exact pow_le_pow_left₀ zero_le this 2

/-- The constant of the low-frequency part of (13). -/
def habLowConst : ℝ≥0∞ :=
  ENNReal.ofReal 2 ^ (1 / 6 : ℝ) + ENNReal.ofReal (2 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹) +
    ENNReal.ofReal 20000 ^ (1 / 6 : ℝ)

/-- **(13), low frequencies.** If `G` lives in the ball `‖2πξ‖ ≤ 8τ` and `|G| ≤ |H|`, then
`‖𝓕⁻ G‖₆ ≤ C ‖H‖_{X^{1/2}_ζ}`, by a finite dyadic decomposition in the modulation: (12) on the
shells, the weight `τ` on a thin bottom piece, and `|p_ζ| ≥ τ²/5` away from the circle. -/
theorem habLemma33_low_of_measurable {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G H : R3 → ℂ}
    (hGm : Measurable G) (hG1 : Integrable G) (hG2 : MemLp G 2) (hGH : ∀ ξ, ‖G ξ‖ ≤ ‖H ξ‖)
    (hGB : ∀ ξ, G ξ ≠ 0 → ξ ∈ closedBall (0 : R3) (4 * τ / π)) :
    eLpNorm (𝓕⁻ G) 6 volume ≤ habLowConst * habXHat τ F (1 / 2) H ^ (1 / 2 : ℝ) := by
  set X := habXHat τ F (1 / 2) H
  set m : R3 → ℝ := fun ξ => habMod τ F (freq ξ)
  have hmc : Continuous m := continuous_habMod τ F
  set L : ℕ → ℝ := fun j => τ / (8 * 2 ^ j)
  have hL : ∀ j, L (j + 1) = L j / 2 := fun j => by simp only [L]; field_simp; ring
  have hL0 : ∀ j, 0 < L j := fun j => by positivity
  have hL8 : ∀ j, 8 * L j ≤ τ := fun j => by
    simp only [L]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    nlinarith
  -- choose the bottom level
  set M : ℝ := min 1 (τ ^ 5 / 16)
  have hM : 0 < M := lt_min one_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < 8 * M / τ)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hLN : L N ≤ M := by
    simp only [L]
    have : τ / (8 * 2 ^ N) = τ / 8 * (1 / 2) ^ N := by rw [one_div_pow]; field_simp
    rw [this]
    rw [lt_div_iff₀ hτ] at hN
    nlinarith
  set Sb := {ξ | m ξ ≤ L N}
  set Sh : ℕ → Set R3 := fun j => {ξ | L j / 2 < m ξ ∧ m ξ ≤ L j}
  set Sl := {ξ | m ξ ≤ L 0}
  have hSb : MeasurableSet Sb := measurableSet_le hmc.measurable measurable_const
  have hSh : ∀ j, MeasurableSet (Sh j) := fun j =>
    (measurableSet_lt measurable_const hmc.measurable).inter
      (measurableSet_le hmc.measurable measurable_const)
  have hSl : MeasurableSet Sl := measurableSet_le hmc.measurable measurable_const
  have hdec : G = Sb.indicator G + ∑ j ∈ Finset.range N, (Sh j).indicator G + Slᶜ.indicator G := by
    rw [← indicator_low_eq_sum G L hL (fun j => (hL0 j).le) N, indicator_self_add_compl]
  have hint : ∀ S : Set R3, MeasurableSet S → Integrable (S.indicator G) :=
    fun S hS => hG1.indicator hS
  have hFI : 𝓕⁻ G = 𝓕⁻ (Sb.indicator G) + ∑ j ∈ Finset.range N, 𝓕⁻ ((Sh j).indicator G) +
      𝓕⁻ (Slᶜ.indicator G) := by
    conv_lhs => rw [hdec]
    rw [fourierInv_add_of_integrable ((hint _ hSb).add
        (integrable_finsetSum' _ fun j _ => hint _ (hSh j))) (hint _ hSl.compl),
      fourierInv_add_of_integrable (hint _ hSb)
        (integrable_finsetSum' _ fun j _ => hint _ (hSh j)),
      fourierInv_finset_sum _ _ fun j _ => hint _ (hSh j)]
  have hXP : ∀ S : Set R3, habXHat τ F (1 / 2) (S.indicator G) ≤ X := fun S =>
    habXHat_mono F fun ξ => (norm_indicator_le_norm_self G ξ).trans (hGH ξ)
  have hmeas : ∀ S : Set R3, MeasurableSet S → AEStronglyMeasurable (𝓕⁻ (S.indicator G)) volume :=
    fun S hS => (continuous_fourierInv_of_integrable (hint S hS)).aestronglyMeasurable
  -- the three kinds of pieces
  have hbot : eLpNorm (𝓕⁻ (Sb.indicator G)) 6 volume ≤
      ENNReal.ofReal 2 ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
    have := habLemma33_bottom hτ (hL0 N) (hL8 N) (hLN.trans (min_le_left _ _))
      (hLN.trans (min_le_right _ _)) F (hGm.indicator hSb) (hint _ hSb)
      (hG2.indicator hSb.nullMeasurableSet)
      (fun ξ h => by
        by_contra hc
        exact h (indicator_of_notMem (show ξ ∉ Sb from hc) G))
    refine (le_of_pow_six_le this).trans (mul_le_mul' le_rfl ?_)
    exact ENNReal.rpow_le_rpow (hXP Sb) (by norm_num)
  have hshell : ∀ j, eLpNorm (𝓕⁻ ((Sh j).indicator G)) 6 volume ≤
      ENNReal.ofReal (2 * ((1 / 2 : ℝ) ^ (5 / 24 : ℝ)) ^ j) * X ^ (1 / 2 : ℝ) := by
    intro j
    have := habLemma33_12 hτ (hL0 j) (hL8 j) F (hGm.indicator (hSh j)) (hint _ (hSh j))
      (hG2.indicator (hSh j).nullMeasurableSet) (fun ξ h => by
        by_contra hc
        exact h (indicator_of_notMem (show ξ ∉ Sh j from hc) G))
    refine (le_of_pow_six_le this).trans (mul_le_mul' ?_ ?_)
    · rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hLj : L j / τ = 1 / (8 * 2 ^ j) := by simp only [L]; field_simp
      rw [hLj]
      exact shell_const_le j
    · exact ENNReal.rpow_le_rpow (hXP _) (by norm_num)
  have hmid : eLpNorm (𝓕⁻ (Slᶜ.indicator G)) 6 volume ≤
      ENNReal.ofReal 20000 ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) := by
    have := habLemma33_mid hτ F (hGm.indicator hSl.compl) (hint _ hSl.compl)
      (hG2.indicator hSl.compl.nullMeasurableSet) (fun ξ h => by
        have hξ : ξ ∈ Slᶜ := by
          by_contra hc; exact h (indicator_of_notMem hc G)
        rw [indicator_of_mem hξ] at h
        refine ⟨hGB ξ h, ?_⟩
        have : ¬ m ξ ≤ L 0 := hξ
        have hL00 : L 0 = τ / 8 := by simp [L]
        rw [hL00] at this
        exact lt_of_not_ge this)
    refine (le_of_pow_six_le this).trans (mul_le_mul' le_rfl ?_)
    exact ENNReal.rpow_le_rpow (hXP _) (by norm_num)
  -- sum up
  rw [hFI]
  have hsum : ∑ j ∈ Finset.range N, eLpNorm (𝓕⁻ ((Sh j).indicator G)) 6 volume ≤
      ENNReal.ofReal (2 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹) * X ^ (1 / 2 : ℝ) := by
    refine (Finset.sum_le_sum fun j _ => hshell j).trans ?_
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (shell_sum_le N)) le_rfl
  calc eLpNorm (𝓕⁻ (Sb.indicator G) + ∑ j ∈ Finset.range N, 𝓕⁻ ((Sh j).indicator G) +
        𝓕⁻ (Slᶜ.indicator G)) 6 volume
      ≤ eLpNorm (𝓕⁻ (Sb.indicator G)) 6 volume +
          ∑ j ∈ Finset.range N, eLpNorm (𝓕⁻ ((Sh j).indicator G)) 6 volume +
          eLpNorm (𝓕⁻ (Slᶜ.indicator G)) 6 volume := by
        refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ le_rfl)
        exact (eLpNorm_add_le (by norm_num)).trans
          (add_le_add le_rfl (eLpNorm_sum_le (by norm_num)))
    _ ≤ ENNReal.ofReal 2 ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) +
          ENNReal.ofReal (2 * (1 - (1 / 2 : ℝ) ^ (5 / 24 : ℝ))⁻¹) * X ^ (1 / 2 : ℝ) +
          ENNReal.ofReal 20000 ^ (1 / 6 : ℝ) * X ^ (1 / 2 : ℝ) :=
        add_le_add (add_le_add hbot hsum) hmid
    _ = habLowConst * X ^ (1 / 2 : ℝ) := by simp only [habLowConst]; ring

/-- `habLemma33_low` for continuous `G` (the form used in `habLemma33_13`). -/
theorem habLemma33_low {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {G H : R3 → ℂ} (hGc : Continuous G)
    (hG1 : Integrable G) (hG2 : MemLp G 2) (hGH : ∀ ξ, ‖G ξ‖ ≤ ‖H ξ‖)
    (hGB : ∀ ξ, G ξ ≠ 0 → ξ ∈ closedBall (0 : R3) (4 * τ / π)) :
    eLpNorm (𝓕⁻ G) 6 volume ≤ habLowConst * habXHat τ F (1 / 2) H ^ (1 / 2 : ℝ) :=
  habLemma33_low_of_measurable hτ F hGc.measurable hG1 hG2 hGH hGB
/-- **(13), high frequencies.** If `v̂` vanishes on `‖2πξ‖ < 4τ` and `|v̂| ≤ |H|`, then
`‖v‖₆ ≤ C_GNS (2 ‖H‖²_{X^{1/2}_ζ})^{1/2}`: Sobolev, Plancherel for `∇v`, and `|2πξ|² ≤ 2|p_ζ|`. -/
theorem habLemma33_high {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (v : 𝓢(R3, ℂ)) {H : R3 → ℂ}
    (hvH : ∀ ξ, ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ ≤ ‖H ξ‖)
    (hv0 : ∀ ξ, ‖freq ξ‖ < 4 * τ → (𝓕 v : 𝓢(R3, ℂ)) ξ = 0) :
    eLpNorm (⇑v) 6 volume ≤ SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2 *
      (2 * habXHat τ F (1 / 2) H) ^ (1 / 2 : ℝ) := by
  refine (eLpNorm_six_le_fderiv ((v.smooth ⊤).of_le (by simp)) (v.memLp 2)).trans
    (mul_le_mul' le_rfl ?_)
  have hD := eLpNorm_fderiv_sq_le v
  have hI : ∫⁻ ξ, ‖freq ξ‖ₑ ^ 2 * ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤ 2 * habXHat τ F (1 / 2) H := by
    rw [habXHat, two_mul_half, ← lintegral_const_mul' _ _ (by norm_num)]
    refine lintegral_mono fun ξ => ?_
    rw [ENNReal.rpow_one]
    by_cases hk : ‖freq ξ‖ < 4 * τ
    · simp [hv0 ξ hk]
    · have hp := half_norm_sq_le_norm_habSym hτ.le F (not_lt.1 hk)
      have h1 : ‖freq ξ‖ₑ ^ 2 ≤ 2 * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) := by
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_add (norm_nonneg _) hτ.le]
        calc ENNReal.ofReal (‖freq ξ‖ ^ 2)
            ≤ ENNReal.ofReal (2 * (‖habSym τ F (freq ξ)‖ + τ)) :=
              ENNReal.ofReal_le_ofReal (by linarith)
          _ = _ := by rw [ENNReal.ofReal_mul (by norm_num)]; simp
      have h2 : ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ^ 2 ≤ ‖H ξ‖ₑ ^ 2 := by
        have : ‖(𝓕 v : 𝓢(R3, ℂ)) ξ‖ₑ ≤ ‖H ξ‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hvH ξ)
        exact pow_le_pow_left₀ zero_le this 2
      calc _ ≤ 2 * (‖habSym τ F (freq ξ)‖ₑ + ENNReal.ofReal τ) * ‖H ξ‖ₑ ^ 2 :=
            mul_le_mul' h1 h2
        _ = _ := by ring
  have h := hD.trans hI
  calc eLpNorm (fderiv ℝ ⇑v) 2 volume = (eLpNorm (fderiv ℝ ⇑v) 2 volume ^ 2) ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow h (by norm_num)

/-- **Haberman's Lemma 3.3 (13) in 3D** (AH81 rung 3d): `‖u‖₆ ≤ C ‖u‖_{X^{1/2}_ζ}` for Schwartz
`u`, with `C` independent of `τ`, the frame and `u`. -/
theorem habLemma33_13 : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 0 < τ → ∀ (F : HabFrame)
    (u : 𝓢(R3, ℂ)), eLpNorm (⇑u) 6 volume ≤ C * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) := by
  set CG : ℝ≥0∞ := (SNormLESNormFDerivOfEqConst ℂ (volume : Measure R3) 2 : ℝ≥0∞)
  refine ⟨CG * 2 ^ (1 / 2 : ℝ) + habLowConst, ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by norm_num)), ?_⟩
    simp only [habLowConst]
    refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨?_, ENNReal.ofReal_ne_top⟩, ?_⟩ <;>
      exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
  intro τ hτ F u
  set X := habX τ F (1 / 2) u
  set H : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  have hπ := Real.pi_pos
  let χ : ContDiffBump (0 : R3) := ⟨2 * τ / π, 4 * τ / π, by positivity, by
    apply div_lt_div_of_pos_right _ hπ; linarith⟩
  set g : R3 → ℂ := fun ξ => ((χ ξ : ℝ) : ℂ)
  have hgs : ContDiff ℝ (⊤ : ℕ∞) g := Complex.ofRealCLM.contDiff.comp χ.contDiff
  have hgcs : HasCompactSupport g := χ.hasCompactSupport.comp_left Complex.ofReal_zero
  have hg : g.HasTemperateGrowth := hgcs.hasTemperateGrowth hgs
  set Gh : 𝓢(R3, ℂ) := SchwartzMap.smulLeftCLM ℂ g (𝓕 u)
  have hGh : ∀ ξ, Gh ξ = g ξ • H ξ := fun ξ => SchwartzMap.smulLeftCLM_apply_apply hg _ ξ
  have hg1 : ∀ ξ, ‖g ξ‖ ≤ 1 := fun ξ => by
    simp only [g, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg χ.nonneg]; exact χ.le_one
  set ul : 𝓢(R3, ℂ) := 𝓕⁻ Gh
  set uh : 𝓢(R3, ℂ) := u - ul
  have hsplit : ⇑u = ⇑uh + ⇑ul := by simp [uh]
  -- high part
  have hFuh : ∀ ξ, (𝓕 uh : 𝓢(R3, ℂ)) ξ = (1 - g ξ) • H ξ := by
    intro ξ
    simp only [uh, FourierTransform.fourier_sub, ul, FourierInvPair.fourier_fourierInv_eq]
    rw [sub_apply, hGh, sub_smul, one_smul]
  have hhigh := habLemma33_high hτ F uh (H := H)
    (fun ξ => by
      rw [hFuh, norm_smul]
      have : ‖1 - g ξ‖ ≤ 1 := by
        simp only [g, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs]
        rw [abs_of_nonneg (by linarith [χ.le_one (x := ξ)])]; linarith [χ.nonneg (x := ξ)]
      calc _ ≤ 1 * ‖H ξ‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
        _ = _ := one_mul _)
    (fun ξ hξ => by
      rw [hFuh]
      have hb : ξ ∈ closedBall (0 : R3) χ.rIn := by
        rw [mem_closedBall_zero_iff]
        change ‖ξ‖ ≤ 2 * τ / π
        rw [le_div_iff₀ hπ]
        have : ‖freq ξ‖ = 2 * π * ‖ξ‖ := by
          rw [freq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        nlinarith
      simp [g, χ.one_of_mem_closedBall hb])
  -- low part
  have hlow := habLemma33_low hτ F (G := ⇑Gh) (H := H) Gh.continuous Gh.integrable (Gh.memLp 2)
    (fun ξ => by
      rw [hGh, norm_smul]
      calc _ ≤ 1 * ‖H ξ‖ := mul_le_mul_of_nonneg_right (hg1 ξ) (norm_nonneg _)
        _ = _ := one_mul _)
    (fun ξ h => by
      rw [hGh] at h
      have hχ : χ ξ ≠ 0 := fun h0 => h (by simp [g, h0])
      have : ξ ∈ Function.support (⇑χ) := hχ
      rw [χ.support_eq] at this
      exact ball_subset_closedBall this)
  have hul : ⇑ul = 𝓕⁻ ⇑Gh := SchwartzMap.fourierInv_coe Gh
  calc eLpNorm (⇑u) 6 volume ≤ eLpNorm (⇑uh) 6 volume + eLpNorm (⇑ul) 6 volume := by
        rw [hsplit]; exact eLpNorm_add_le (by norm_num)
    _ ≤ CG * (2 * X) ^ (1 / 2 : ℝ) + habLowConst * X ^ (1 / 2 : ℝ) := by
        rw [hul]; exact add_le_add hhigh hlow
    _ = (CG * 2 ^ (1 / 2 : ℝ) + habLowConst) * X ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]; ring

end HabLemma33Full

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
