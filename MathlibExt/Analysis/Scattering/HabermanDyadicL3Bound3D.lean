/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanBernstein3D
public import MathlibExt.Analysis.Scattering.HabermanMarcinkiewicz3D

/-!
# The `L²` convolution theorem and the `ℓ³(L³)` dyadic bound on `ℝ³` (AH81, Q1 + Q3)

Inputs for the averaged bound (23) in B. Haberman, *Uniqueness in Calderón's problem for
conductivities with unbounded gradient*, Forum Math. Sigma **3** (2015) e2 (arXiv:1410.2201).

## Q1: the convolution theorem on `L²`

* `fourier_toLp_of_integrable`: for `u ∈ L¹ ∩ L²` with `𝓕 u ∈ L²`, the `L²` Fourier transform
  (`MeasureTheory.Lp.fourierTransformₗᵢ`) of `u` is the integral Fourier transform `𝓕 u`.
* `fourier_toLp_convolution` (**Q1**): for `K ∈ L¹ ∩ L²` and `f ∈ L²`,
  `𝓕 (K ∗ f) = 𝓕 K · 𝓕 f` almost everywhere, with `𝓕` the `L²` transform on the `L²` side.
  Proved on Schwartz functions (Mathlib's `L¹` convolution theorem) and extended by density
  (Young's inequality on the left, `|𝓕 K| ≤ ‖K‖₁` on the right).
* `lintegral_convolution_sq_eq`: `∫ |K ∗ f|² = ∫ |𝓕 K|² |𝓕 f|²`.

## Q3: interpolation on `ι × ℝ³`

* `lintegral_convolution_three_le` (**Q3, general form**): for a σ-finite index measure `ρ` on `ι`
  (counting measure on `ℕ` for the dyadic sum, or `rotRho ⊗ count` on `Rot × ℕ`) and kernels
  `K i ∈ L¹ ∩ L²`, jointly measurable, with `∫ ρ |𝓕 K_i(ξ)|² ≤ M₂²` for every `ξ`
  (almost orthogonality) and `‖K_i‖₁ ≤ M∞`,
  `∫ ρ ∫ |K_i ∗ f|³ ≤ 27 M₂² M∞ ∫ |f|³` for `f ∈ L³`. Interpolation between the `L² → L²(ρ ⊗ dx)`
  bound (Q1 + Plancherel + Tonelli) and the `L^∞` bound (`|K_i ∗ f| ≤ ‖K_i‖₁ ‖f‖_∞`), via
  `eLpNorm_three_le_of_two_top`. No Littlewood–Paley square function.
* `habDyadicKer k`: the dyadic piece `𝓕 (habDyadicKer k) ξ = ψ(ξ / 2^k)`,
  `ψ = habBump - habBump (2 ·)` (supported in `1/2 ≤ ‖ξ‖ ≤ 2`).
* `lintegral_dyadic_three_le` (**Q3, dyadic form**): `∑_k ‖P_k f‖₃³ ≤ C ‖f‖₃³` for `f ∈ L³`,
  `P_k f = habDyadicKer k ∗ f`, `C = 27 · 3 ‖ψ̌‖₁² · ‖ψ̌‖₁`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform ContinuousLinearMap
open scoped ENNReal ComplexInnerProductSpace Convolution SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### `L²` classes are determined by inner products against Schwartz functions -/

theorem Lp_eq_of_inner_schwartz (A B : Lp ℂ 2 (volume : Measure R3))
    (h : ∀ φ : 𝓢(R3, ℂ), ⟪A, φ.toLp 2 volume⟫ = ⟪B, φ.toLp 2 volume⟫) : A = B := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  have hz : ∀ v, ⟪A - B, v⟫ = 0 := by
    intro v
    refine hd.induction_on (p := fun v => ⟪A - B, v⟫ = 0) v ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
    · intro φ
      simp [SchwartzMap.toLpCLM_apply, inner_sub_left, h]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 (hz _))

/-- **The `L²` Fourier transform of an `L¹ ∩ L²` function** is its integral Fourier transform,
whenever the latter is in `L²`. -/
theorem fourier_toLp_of_integrable {u : R3 → ℂ} (hu1 : Integrable u) (hu2 : MemLp u 2)
    (hFu : MemLp (𝓕 u) 2) : 𝓕 (hu2.toLp u) = hFu.toLp (𝓕 u) := by
  refine Lp_eq_of_inner_schwartz _ _ fun φ => ?_
  have e1 : ⟪𝓕 (hu2.toLp u), φ.toLp 2 volume⟫ =
      ⟪hu2.toLp u, (𝓕⁻ φ : 𝓢(R3, ℂ)).toLp 2 volume⟫ := by
    rw [← SchwartzMap.toLp_fourierInv_eq]
    have hff : (𝓕 (𝓕⁻ (φ.toLp 2 volume : Lp ℂ 2 (volume : Measure R3))) :
        Lp ℂ 2 (volume : Measure R3)) = φ.toLp 2 volume := FourierTransform.fourier_fourierInv_eq _
    conv_lhs => rw [← hff]
    exact Lp.inner_fourier_eq _ _
  rw [e1, L2.inner_def, L2.inner_def]
  have hφi : Integrable (φ : R3 → ℂ) := φ.integrable
  have l1 : ∫ x, ⟪(hu2.toLp u) x, ((𝓕⁻ φ : 𝓢(R3, ℂ)).toLp 2 volume) x⟫ =
      ∫ x, (starRingEnd ℂ) (u x) * 𝓕⁻ (φ : R3 → ℂ) x := by
    refine integral_congr_ae ?_
    filter_upwards [hu2.coeFn_toLp, (𝓕⁻ φ : 𝓢(R3, ℂ)).coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, SchwartzMap.fourierInv_coe, RCLike.inner_apply']
  have r1 : ∫ ξ, ⟪(hFu.toLp (𝓕 u)) ξ, (φ.toLp 2 volume) ξ⟫ =
      ∫ ξ, (starRingEnd ℂ) (𝓕 u ξ) * φ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [hFu.coeFn_toLp, φ.coeFn_toLp 2 volume] with x h1 h2
    rw [h1, h2, RCLike.inner_apply']
  rw [l1, r1]
  have hint : Integrable (fun p : R3 × R3 =>
      (starRingEnd ℂ) (u p.1) * ((𝐞 (inner ℝ p.2 p.1) : ℂ) * φ p.2)) (volume.prod volume) := by
    refine (hu1.norm.mul_prod hφi.norm).mono ?_ (Filter.Eventually.of_forall fun p => by simp)
    have h1 : Continuous (fun p : R3 × R3 => (𝐞 (inner ℝ p.2 p.1) : ℂ)) := by
      have := Real.continuous_fourierChar; fun_prop
    have hA : AEStronglyMeasurable (fun p : R3 × R3 => u p.1) (volume.prod volume) :=
      hu1.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst
    have hB : AEStronglyMeasurable (fun p : R3 × R3 => φ p.2) (volume.prod volume) :=
      hφi.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => (starRingEnd ℂ) (u p.1) * φ p.2)
        (volume.prod volume) := (Complex.continuous_conj.comp_aestronglyMeasurable hA).mul hB
    have := h1.aestronglyMeasurable.mul h2
    refine this.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  calc ∫ x, (starRingEnd ℂ) (u x) * 𝓕⁻ (φ : R3 → ℂ) x
      = ∫ x, ∫ ξ, (starRingEnd ℂ) (u x) * ((𝐞 (inner ℝ ξ x) : ℂ) * φ ξ) := by
        congr 1; ext x
        rw [Real.fourierInv_eq, ← integral_const_mul]
        simp_rw [Circle.smul_def, smul_eq_mul]
    _ = ∫ ξ, ∫ x, (starRingEnd ℂ) (u x) * ((𝐞 (inner ℝ ξ x) : ℂ) * φ ξ) :=
        integral_integral_swap (f := fun x ξ =>
          (starRingEnd ℂ) (u x) * ((𝐞 (inner ℝ ξ x) : ℂ) * φ ξ)) hint
    _ = ∫ ξ, (starRingEnd ℂ) (𝓕 u ξ) * φ ξ := by
        congr 1; ext ξ
        rw [Real.fourier_eq, ← integral_conj, ← integral_mul_const]
        congr 1; ext x
        simp only [Circle.smul_def, smul_eq_mul, map_mul, real_inner_comm x ξ]
        rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv, neg_neg]
        ring

/-! ### Convolution with an `L¹ ∩ L²` kernel -/

/-- `(K ⋆ f)(x) = ∫ K t f(x - t) dt`, Mathlib's convolution with the product pairing. -/
abbrev habConv (K f : R3 → ℂ) : R3 → ℂ := K ⋆[mul ℂ ℂ] f

theorem habConv_apply (K f : R3 → ℂ) (x : R3) : habConv K f x = ∫ t, K t * f (x - t) := by
  simp [habConv, convolution_def]

theorem ae_comp_sub_left {f g : R3 → ℂ} (h : f =ᵐ[volume] g) (x : R3) :
    (fun t => f (x - t)) =ᵐ[volume] fun t => g (x - t) :=
  (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae_eq_comp h

/-- Convolution only sees the a.e. class of `f`. -/
theorem habConv_congr_ae (K : R3 → ℂ) {f g : R3 → ℂ} (h : f =ᵐ[volume] g) :
    habConv K f = habConv K g := by
  funext x
  simp only [habConv_apply]
  refine integral_congr_ae ?_
  filter_upwards [ae_comp_sub_left h x] with t ht
  rw [ht]

theorem memLp_comp_sub_left {f : R3 → ℂ} {p : ℝ≥0∞} (hf : MemLp f p) (x : R3) :
    MemLp (fun t => f (x - t)) p :=
  hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)

theorem integrable_conv_two {K f : R3 → ℂ} (hK2 : MemLp K 2) (hf : MemLp f 2) (x : R3) :
    Integrable (fun t => K t * f (x - t)) :=
  hK2.integrable_mul (memLp_comp_sub_left hf x)

theorem integrable_conv_top {K g : R3 → ℂ} (hK1 : Integrable K) (hg : MemLp g ⊤) (x : R3) :
    Integrable (fun t => K t * g (x - t)) :=
  (memLp_one_iff_integrable.2 hK1).integrable_mul (memLp_comp_sub_left hg x)

theorem habConv_add {K f g : R3 → ℂ} {x : R3} (hf : Integrable (fun t => K t * f (x - t)))
    (hg : Integrable (fun t => K t * g (x - t))) :
    habConv K (f + g) x = habConv K f x + habConv K g x := by
  simp only [habConv_apply, Pi.add_apply, mul_add]
  exact integral_add hf hg

theorem habConv_sub {K f g : R3 → ℂ} {x : R3} (hf : Integrable (fun t => K t * f (x - t)))
    (hg : Integrable (fun t => K t * g (x - t))) :
    habConv K (f - g) x = habConv K f x - habConv K g x := by
  simp only [habConv_apply, Pi.sub_apply, mul_sub]
  exact integral_sub hf hg

/-- Joint strong measurability of a measurable family of convolutions. -/
theorem stronglyMeasurable_habConv_param {ι : Type*} [MeasurableSpace ι] {K : ι → R3 → ℂ}
    (hK : Measurable (Function.uncurry K)) {f : R3 → ℂ} (hf : Measurable f) :
    StronglyMeasurable (fun p : ι × R3 => habConv (K p.1) f p.2) := by
  simp_rw [habConv_apply]
  have h1 : Measurable (fun q : (ι × R3) × R3 => K q.1.1 q.2) :=
    hK.comp (measurable_fst.fst.prodMk measurable_snd)
  have h2 : Measurable (fun q : (ι × R3) × R3 => f (q.1.2 - q.2)) :=
    hf.comp (measurable_fst.snd.sub measurable_snd)
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'

theorem stronglyMeasurable_habConv {K f : R3 → ℂ} (hK : Measurable K) (hf : Measurable f) :
    StronglyMeasurable (habConv K f) := by
  have := stronglyMeasurable_habConv_param (ι := Unit) (K := fun _ => K)
    (hK.comp measurable_snd) hf
  have hm : Measurable fun x : R3 => ((), x) := measurable_const.prodMk measurable_id
  exact this.comp_measurable hm

/-- **Young** `L¹ ⋆ L^p → L^p` for an a.e.-measurable `f`. -/
theorem eLpNorm_habConv_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {K f : R3 → ℂ}
    (hK : Measurable K) (hf : AEStronglyMeasurable f) :
    eLpNorm (habConv K f) p volume ≤ eLpNorm K 1 volume * eLpNorm f p volume := by
  rw [habConv_congr_ae K hf.ae_eq_mk, eLpNorm_congr_ae hf.ae_eq_mk]
  have e : habConv K (hf.mk f) = fun x => ∫ t, K t * hf.mk f (x - t) :=
    funext fun x => habConv_apply _ _ x
  rw [e]
  exact eLpNorm_convolution_le hp1 hp hK hf.stronglyMeasurable_mk.measurable

theorem memLp_habConv {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {K f : R3 → ℂ}
    (hK : Measurable K) (hK1 : Integrable K) (hf : MemLp f p) : MemLp (habConv K f) p := by
  refine memLp_iff.2 ((eLpNorm_habConv_le hp1 hp hK hf.aestronglyMeasurable).trans_lt ?_)
  exact ENNReal.mul_lt_top (memLp_one_iff_integrable.2 hK1).eLpNorm_lt_top hf.eLpNorm_lt_top

/-- `|𝓕 K| ≤ ‖K‖₁`. -/
theorem enorm_fourier_le (K : R3 → ℂ) (ξ : R3) : ‖𝓕 K ξ‖ₑ ≤ ∫⁻ t, ‖K t‖ₑ := by
  rw [Real.fourier_eq]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
  congr 1; ext t
  simp [Circle.smul_def]

theorem eLpNorm_fourier_mul_le (K : R3 → ℂ) {g : R3 → ℂ} {p : ℝ≥0∞}
    (hm : AEStronglyMeasurable (fun ξ => 𝓕 K ξ * g ξ)) :
    eLpNorm (fun ξ => 𝓕 K ξ * g ξ) p volume ≤ (∫⁻ t, ‖K t‖ₑ) * eLpNorm g p volume :=
  eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p hm (Filter.Eventually.of_forall fun ξ => by
    rw [eNorm_mul]; exact mul_le_mul' (enorm_fourier_le K ξ) le_rfl)

theorem memLp_fourier_mul {K g : R3 → ℂ} (hK1 : Integrable K) (hg : MemLp g 2) :
    MemLp (fun ξ => 𝓕 K ξ * g ξ) 2 := by
  have hm : AEStronglyMeasurable (fun ξ => 𝓕 K ξ * g ξ) :=
    (continuous_fourier_of_integrable hK1).aestronglyMeasurable.mul hg.aestronglyMeasurable
  refine memLp_iff.2 ((eLpNorm_fourier_mul_le K hm).trans_lt (ENNReal.mul_lt_top ?_ hg.eLpNorm_lt_top))
  exact hK1.hasFiniteIntegral

/-! ### Q1: the convolution theorem on `L²` -/

/-- The convolution `K ⋆ f` of `f ∈ L²` as an element of `L²`. -/
def habConvL2 {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (f : Lp ℂ 2 (volume : Measure R3)) : Lp ℂ 2 (volume : Measure R3) :=
  (memLp_habConv one_le_two ENNReal.ofNat_ne_top hK hK1 (Lp.memLp f)).toLp (habConv K f)

theorem coeFn_habConvL2 {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (f : Lp ℂ 2 (volume : Measure R3)) : habConvL2 hK hK1 f =ᵐ[volume] habConv K f :=
  MemLp.coeFn_toLp _

/-- The Schwartz case of Q1, from Mathlib's `L¹` convolution theorem. -/
theorem fourier_habConvL2_schwartz {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (φ : 𝓢(R3, ℂ)) :
    ⇑(𝓕 (habConvL2 hK hK1 (φ.toLp 2 volume)) : Lp ℂ 2 (volume : Measure R3)) =ᵐ[volume]
      fun ξ => 𝓕 K ξ * ⇑(𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure R3)) ξ := by
  have hc : habConv K (φ.toLp 2 volume) = habConv K φ := habConv_congr_ae K (φ.coeFn_toLp 2 volume)
  have hu1 : Integrable (habConv K φ) := hK1.integrable_convolution (mul ℂ ℂ) φ.integrable
  have hu2 : MemLp (habConv K φ) 2 :=
    memLp_habConv one_le_two ENNReal.ofNat_ne_top hK hK1 (φ.memLp 2 volume)
  have hF : 𝓕 (habConv K φ) = fun ξ => 𝓕 K ξ * 𝓕 (φ : R3 → ℂ) ξ :=
    funext fun ξ => Real.fourier_mul_convolution_eq hK1 φ.integrable ξ
  have hFu : MemLp (𝓕 (habConv K φ)) 2 := by
    rw [hF, ← SchwartzMap.fourier_coe]; exact memLp_fourier_mul hK1 ((𝓕 φ).memLp 2 volume)
  have e : habConvL2 hK hK1 (φ.toLp 2 volume) = hu2.toLp (habConv K φ) := by
    unfold habConvL2; congr 1
  rw [e, fourier_toLp_of_integrable hu1 hu2 hFu, SchwartzMap.toLp_fourier_eq]
  filter_upwards [hFu.coeFn_toLp, (𝓕 φ).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, hF, SchwartzMap.fourier_coe]

/-- The multiplier `g ↦ 𝓕 K · g` on `L²`. -/
def habMulL2 {K : R3 → ℂ} (hK1 : Integrable K) (g : Lp ℂ 2 (volume : Measure R3)) :
    Lp ℂ 2 (volume : Measure R3) :=
  (memLp_fourier_mul hK1 (Lp.memLp g)).toLp (fun ξ => 𝓕 K ξ * g ξ)

theorem eLpNorm_one_ne_top {K : R3 → ℂ} (hK1 : Integrable K) : eLpNorm K 1 volume ≠ ⊤ :=
  (memLp_one_iff_integrable.2 hK1).eLpNorm_ne_top

theorem lipschitz_habConvL2 {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (hK2 : MemLp K 2) : LipschitzWith (eLpNorm K 1 volume).toNNReal (habConvL2 hK hK1) := by
  intro f g
  rw [ENNReal.coe_toNNReal (eLpNorm_one_ne_top hK1), Lp.edist_def, Lp.edist_def]
  have hae : ⇑(habConvL2 hK hK1 f) - ⇑(habConvL2 hK hK1 g) =ᵐ[volume]
      habConv K (⇑f - ⇑g) := by
    filter_upwards [coeFn_habConvL2 hK hK1 f, coeFn_habConvL2 hK hK1 g] with x h1 h2
    rw [Pi.sub_apply, h1, h2, habConv_sub (integrable_conv_two hK2 (Lp.memLp f) x)
      (integrable_conv_two hK2 (Lp.memLp g) x)]
  rw [eLpNorm_congr_ae hae]
  exact eLpNorm_habConv_le one_le_two ENNReal.ofNat_ne_top hK
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g))

theorem lipschitz_habMulL2 {K : R3 → ℂ} (hK1 : Integrable K) :
    LipschitzWith (eLpNorm K 1 volume).toNNReal (habMulL2 hK1) := by
  intro f g
  rw [ENNReal.coe_toNNReal (eLpNorm_one_ne_top hK1), Lp.edist_def, Lp.edist_def]
  have hae : ⇑(habMulL2 hK1 f) - ⇑(habMulL2 hK1 g) =ᵐ[volume]
      fun ξ => 𝓕 K ξ * (⇑f - ⇑g) ξ := by
    filter_upwards [(memLp_fourier_mul hK1 (Lp.memLp f)).coeFn_toLp,
      (memLp_fourier_mul hK1 (Lp.memLp g)).coeFn_toLp] with x h1 h2
    simp only [habMulL2, Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2, mul_sub]
  rw [eLpNorm_congr_ae hae, eLpNorm_one_eq_lintegral_eNorm hK1.aestronglyMeasurable]
  exact eLpNorm_fourier_mul_le K ((continuous_fourier_of_integrable hK1).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable f).sub (Lp.aestronglyMeasurable g)))

/-- **Q1: the convolution theorem on `L²`.** For a measurable kernel `K ∈ L¹ ∩ L²` and `f ∈ L²`,
`𝓕 (K ⋆ f) = 𝓕 K · 𝓕 f` in `L²`, `𝓕` the `L²` Fourier transform. -/
theorem fourier_habConvL2_eq {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (hK2 : MemLp K 2) (f : Lp ℂ 2 (volume : Measure R3)) :
    (𝓕 (habConvL2 hK hK1 f) : Lp ℂ 2 (volume : Measure R3)) = habMulL2 hK1 (𝓕 f) := by
  have hd := SchwartzMap.denseRange_toLpCLM (E := R3) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  refine hd.induction_on (p := fun f =>
    (𝓕 (habConvL2 hK hK1 f) : Lp ℂ 2 (volume : Measure R3)) = habMulL2 hK1 (𝓕 f)) f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ R3 ℂ).continuous.comp
        (lipschitz_habConvL2 hK hK1 hK2).continuous
    · exact (lipschitz_habMulL2 hK1).continuous.comp (Lp.fourierTransformₗᵢ R3 ℂ).continuous
  · intro φ
    simp only [SchwartzMap.toLpCLM_apply]
    refine Lp.ext ?_
    filter_upwards [fourier_habConvL2_schwartz hK hK1 φ,
      (memLp_fourier_mul hK1 (Lp.memLp (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure R3)))).coeFn_toLp]
      with ξ h1 h2
    rw [h1]; exact h2.symm

/-- **Q1, a.e. form**: `𝓕 (K ⋆ f) = 𝓕 K · 𝓕 f` almost everywhere. -/
theorem fourier_habConvL2 {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (hK2 : MemLp K 2) (f : Lp ℂ 2 (volume : Measure R3)) :
    ⇑(𝓕 (habConvL2 hK hK1 f) : Lp ℂ 2 (volume : Measure R3)) =ᵐ[volume]
      fun ξ => 𝓕 K ξ * ⇑(𝓕 f : Lp ℂ 2 (volume : Measure R3)) ξ := by
  rw [fourier_habConvL2_eq hK hK1 hK2 f]
  exact (memLp_fourier_mul hK1 (Lp.memLp _)).coeFn_toLp

/-- `‖F‖₂² = ∫ |F|²` for an `L²` class. -/
theorem enorm_sq_Lp_eq (F : Lp ℂ 2 (volume : Measure R3)) :
    ‖F‖ₑ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  rw [Lp.eNorm_def, eLpNorm_two_sq_eq (Lp.aestronglyMeasurable F)]

/-- **Plancherel** in `lintegral` form: `∫ |𝓕 F|² = ∫ |F|²`. -/
theorem lintegral_fourier_sq_eq (F : Lp ℂ 2 (volume : Measure R3)) :
    ∫⁻ ξ, ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 = ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  rw [← enorm_sq_Lp_eq, ← enorm_sq_Lp_eq]
  congr 1
  exact (Lp.fourierTransformₗᵢ R3 ℂ).eNorm_map F

/-- **Q1, norm form**: for `f ∈ L²`, `∫ |K ⋆ f|² = ∫ |𝓕 K|² |𝓕 f|²`
(`𝓕 f` the `L²` Fourier transform of the class of `f`). -/
theorem lintegral_habConv_sq_eq {K : R3 → ℂ} (hK : Measurable K) (hK1 : Integrable K)
    (hK2 : MemLp K 2) {f : R3 → ℂ} (hf : MemLp f 2) :
    ∫⁻ x, ‖habConv K f x‖ₑ ^ 2 =
      ∫⁻ ξ, ‖𝓕 K ξ‖ₑ ^ 2 * ‖(𝓕 (hf.toLp f) : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 := by
  set F := hf.toLp f
  have hc : habConv K f = habConv K F := habConv_congr_ae K hf.coeFn_toLp.symm
  have h1 : ∫⁻ x, ‖habConv K f x‖ₑ ^ 2 = ∫⁻ x, ‖habConvL2 hK hK1 F x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_habConvL2 hK hK1 F] with x hx
    rw [hx, hc]
  rw [h1, ← enorm_sq_Lp_eq, ← (Lp.fourierTransformₗᵢ R3 ℂ).eNorm_map, enorm_sq_Lp_eq]
  refine lintegral_congr_ae ?_
  filter_upwards [fourier_habConvL2 hK hK1 hK2 F] with ξ hξ
  rw [show (Lp.fourierTransformₗᵢ R3 ℂ) (habConvL2 hK hK1 F) =
    (𝓕 (habConvL2 hK hK1 F) : Lp ℂ 2 (volume : Measure R3)) from rfl, hξ, eNorm_mul, mul_pow]

/-! ### Q3: interpolation on `ι × ℝ³` -/

/-- `|K ⋆ g| ≤ ‖K‖₁ ‖g‖_∞` everywhere. -/
theorem enorm_habConv_le_top {K g : R3 → ℂ} (hK : AEStronglyMeasurable K)
    (x : R3) :
    ‖habConv K g x‖ₑ ≤ eLpNorm K 1 volume * eLpNorm g ⊤ volume := by
  rw [habConv_apply]
  have hae : ∀ᵐ t ∂(volume : Measure R3), ‖g (x - t)‖ₑ ≤ eLpNormEssSup g volume :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).ae
      (ae_le_eLpNormEssSup (f := g))
  calc ‖∫ t, K t * g (x - t)‖ₑ ≤ ∫⁻ t, ‖K t * g (x - t)‖ₑ := eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ t, ‖K t‖ₑ * eLpNormEssSup g volume := by
        refine lintegral_mono_ae ?_
        filter_upwards [hae] with t ht
        rw [eNorm_mul]; exact mul_le_mul' le_rfl ht
    _ ≤ eLpNorm K 1 volume * eLpNorm g ⊤ volume := by
        rw [lintegral_mul_const'' _ hK.aemeasurable.eNorm, eLpNorm_one_eq_lintegral_eNorm hK]
        exact mul_le_mul' le_rfl eLpNormEssSup_le_eLpNorm_top

section Interpolation

variable {ι : Type*} [MeasurableSpace ι]

theorem aestronglyMeasurable_habConv_param (ρ : Measure ι) {K : ι → R3 → ℂ}
    (hK : Measurable (Function.uncurry K)) {f : R3 → ℂ} (hf : AEStronglyMeasurable f) :
    AEStronglyMeasurable (fun p : ι × R3 => habConv (K p.1) f p.2) (ρ.prod volume) := by
  have e : (fun p : ι × R3 => habConv (K p.1) f p.2) =
      fun p => habConv (K p.1) (hf.mk f) p.2 :=
    funext fun p => by rw [habConv_congr_ae _ hf.ae_eq_mk]
  rw [e]
  exact (stronglyMeasurable_habConv_param hK hf.stronglyMeasurable_mk.measurable).aestronglyMeasurable

theorem measurable_fourier_param {K : ι → R3 → ℂ} (hK : Measurable (Function.uncurry K)) :
    Measurable (fun p : ι × R3 => 𝓕 (K p.1) p.2) := by
  have e : (fun p : ι × R3 => 𝓕 (K p.1) p.2) =
      fun p => ∫ t, (𝐞 (-inner ℝ t p.2) : ℂ) * K p.1 t :=
    funext fun p => by rw [Real.fourier_eq]; simp [Circle.smul_def]
  rw [e]
  have hc : Continuous fun y : ℝ => (𝐞 y : ℂ) := by
    have := Real.continuous_fourierChar; fun_prop
  have h1 : Measurable (fun q : (ι × R3) × R3 => (𝐞 (-inner ℝ q.2 q.1.2) : ℂ)) :=
    hc.measurable.comp ((continuous_inner (𝕜 := ℝ) (E := R3)).measurable.comp
      (measurable_snd.prodMk measurable_fst.snd)).neg
  have h2 : Measurable (fun q : (ι × R3) × R3 => K q.1.1 q.2) :=
    hK.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (h1.mul h2).stronglyMeasurable.integral_prod_right'.measurable

/-- **The `L²` endpoint**: almost orthogonality `∫ ρ |𝓕 K_i(ξ)|² ≤ M₂²` gives
`∫ ρ ∫ |K_i ⋆ f|² ≤ M₂² ∫ |f|²` for `f ∈ L²` (Q1 + Plancherel + Tonelli). -/
theorem lintegral_habConv_sq_le {ρ : Measure ι} [SFinite ρ] {K : ι → R3 → ℂ}
    (hK : Measurable (Function.uncurry K)) (hK1 : ∀ i, Integrable (K i))
    (hK2 : ∀ i, MemLp (K i) 2) {M₂ : ℝ≥0∞} (hM₂ : M₂ ≠ ⊤)
    (horth : ∀ ξ, ∫⁻ i, ‖𝓕 (K i) ξ‖ₑ ^ 2 ∂ρ ≤ M₂ ^ 2) {f : R3 → ℂ} (hf : MemLp f 2) :
    ∫⁻ i, ∫⁻ x, ‖habConv (K i) f x‖ₑ ^ 2 ∂volume ∂ρ ≤ M₂ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
  set F := hf.toLp f
  have hKi : ∀ i, Measurable (K i) := fun i =>
    hK.comp measurable_prodMk_left
  have hF := measurable_fourier_param hK
  have hG : AEMeasurable (fun ξ => ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).aemeasurable.eNorm.pow_const 2
  calc ∫⁻ i, ∫⁻ x, ‖habConv (K i) f x‖ₑ ^ 2 ∂volume ∂ρ
      = ∫⁻ i, ∫⁻ ξ, ‖𝓕 (K i) ξ‖ₑ ^ 2 *
          ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 ∂volume ∂ρ :=
        lintegral_congr fun i => lintegral_habConv_sq_eq (hKi i) (hK1 i) (hK2 i) hf
    _ = ∫⁻ ξ, ∫⁻ i, ‖𝓕 (K i) ξ‖ₑ ^ 2 *
          ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 ∂ρ ∂volume := by
        refine lintegral_lintegral_swap ?_
        exact (hF.eNorm.pow_const 2).aemeasurable.mul hG.comp_snd
    _ = ∫⁻ ξ, (∫⁻ i, ‖𝓕 (K i) ξ‖ₑ ^ 2 ∂ρ) *
          ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 := by
        refine lintegral_congr fun ξ => ?_
        refine lintegral_mul_const _ ?_
        exact (hF.comp (measurable_id.prodMk measurable_const)).eNorm.pow_const 2
    _ ≤ ∫⁻ ξ, M₂ ^ 2 * ‖(𝓕 F : Lp ℂ 2 (volume : Measure R3)) ξ‖ₑ ^ 2 :=
        lintegral_mono fun ξ => mul_le_mul' (horth ξ) le_rfl
    _ = M₂ ^ 2 * ∫⁻ x, ‖f x‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hM₂), lintegral_fourier_sq_eq]
        congr 1
        refine lintegral_congr_ae ?_
        filter_upwards [hf.coeFn_toLp] with x hx
        rw [hx]

/-- **Q3, general form.** Interpolation on `ι × ℝ³` (index measure `ρ`, Lebesgue on `ℝ³`): for a
jointly measurable family of kernels `K i ∈ L¹ ∩ L²` with the almost-orthogonality bound
`∫ ρ |𝓕 K_i(ξ)|² ≤ M₂²` for every `ξ` and the uniform bound `‖K_i‖₁ ≤ M∞`,
`∫ ρ ∫ |K_i ⋆ f|³ ≤ 27 M₂² M∞ ∫ |f|³` for every `f ∈ L³`. -/
theorem lintegral_habConv_three_le {ρ : Measure ι} [SigmaFinite ρ] {K : ι → R3 → ℂ}
    (hK : Measurable (Function.uncurry K)) (hK1 : ∀ i, Integrable (K i))
    (hK2 : ∀ i, MemLp (K i) 2) {M₂ Minf : ℝ≥0∞} (hM₂ : M₂ ≠ ⊤) (hMinf : Minf ≠ ⊤)
    (horth : ∀ ξ, ∫⁻ i, ‖𝓕 (K i) ξ‖ₑ ^ 2 ∂ρ ≤ M₂ ^ 2)
    (hL1 : ∀ i, eLpNorm (K i) 1 volume ≤ Minf) {f : R3 → ℂ} (hf : MemLp f 3) :
    ∫⁻ i, ∫⁻ x, ‖habConv (K i) f x‖ₑ ^ 3 ∂volume ∂ρ ≤
      27 * M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  set T' : (R3 → ℂ) → ι × R3 → ℂ := fun f p => habConv (K p.1) f p.2
  have hmeas : ∀ g : R3 → ℂ, AEStronglyMeasurable g →
      AEStronglyMeasurable (T' g) (ρ.prod volume) := fun g hg =>
    aestronglyMeasurable_habConv_param ρ hK hg
  have hprod : ∀ g, AEStronglyMeasurable g (volume : Measure R3) → ∀ n : ℕ,
      ∫⁻ p, ‖T' g p‖ₑ ^ n ∂(ρ.prod volume) =
        ∫⁻ i, ∫⁻ x, ‖habConv (K i) g x‖ₑ ^ n ∂volume ∂ρ :=
    fun g hg n => lintegral_prod _ ((hmeas g hg).aemeasurable.eNorm.pow_const n)
  have hKi : ∀ i, Measurable (K i) := fun i =>
    hK.comp measurable_prodMk_left
  have key := eLpNorm_three_le_of_two_top (μ := (volume : Measure R3))
    (ν := ρ.prod (volume : Measure R3)) T'
    (fun g h hg hh => Filter.Eventually.of_forall fun p => by
      simp only [T']
      rw [habConv_add (integrable_conv_two (hK2 p.1) hg p.2)
        (integrable_conv_top (hK1 p.1) hh p.2)]
      exact norm_add_le _ _)
    (fun g hg => hmeas g hg.aestronglyMeasurable) hM₂ hMinf
    (fun g hg => by
      rw [← ENNReal.pow_le_pow_left_iff two_ne_zero, eLpNorm_two_sq_eq
        (hmeas g hg.aestronglyMeasurable), mul_pow, eLpNorm_two_sq_eq hg.aestronglyMeasurable,
        hprod g hg.aestronglyMeasurable 2]
      exact lintegral_habConv_sq_le hK hK1 hK2 hM₂ horth hg)
    (fun g hg => by
      rw [eLpNorm_exponent_top (hmeas g hg.aestronglyMeasurable)]
      refine essSup_le_of_ae_le _ (Filter.Eventually.of_forall fun p => ?_)
      exact (enorm_habConv_le_top (hKi p.1).aestronglyMeasurable p.2).trans
        (mul_le_mul' (hL1 p.1) le_rfl))
    f hf
  have key3 := pow_le_pow_left₀ bot_le key 3
  rw [eLpNorm_three_eq (hmeas f hf.aestronglyMeasurable), eLpNorm_three_eq hf.aestronglyMeasurable,
    hprod f hf.aestronglyMeasurable 3] at key3
  have hc : ∀ X : ℝ≥0∞, (X ^ (1 / 3 : ℝ)) ^ 3 = X := fun X => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have hc2 : (M₂ ^ (2 / 3 : ℝ)) ^ 3 = M₂ ^ 2 := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_natCast]; norm_num
  rw [mul_pow, mul_pow, mul_pow, hc, hc, hc, hc2] at key3
  calc _ ≤ _ := key3
    _ = 27 * M₂ ^ 2 * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3 := by norm_num

end Interpolation

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
