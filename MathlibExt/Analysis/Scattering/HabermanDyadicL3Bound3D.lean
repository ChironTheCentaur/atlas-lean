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
* `habConv K f = K ⋆[mul ℂ ℂ] f` (`habConv_apply`: `∫ K t f(x - t) dt`), `habConvL2` its class in
  `L²` for `f ∈ L²`, `habMulL2` the multiplier `g ↦ 𝓕 K · g` on `L²`.
* `fourier_habConvL2_eq` (**Q1**): for a measurable kernel `K ∈ L¹ ∩ L²` and `f ∈ L²`,
  `𝓕 (K ⋆ f) = 𝓕 K · 𝓕 f` in `L²` (`fourier_habConvL2`: the a.e. form). Proved on Schwartz
  functions from Mathlib's `L¹` convolution theorem, then extended by density: both sides are
  `‖K‖₁`-Lipschitz on `L²` (Young on the left, `|𝓕 K| ≤ ‖K‖₁` on the right).
* `lintegral_habConv_sq_eq` (**Q1, norm form**): `∫ |K ⋆ f|² = ∫ |𝓕 K|² |𝓕 f|²`.

## Q3: interpolation on `ι × ℝ³`

* `lintegral_habConv_sq_le`: almost orthogonality `∫ ρ |𝓕 K_i(ξ)|² ≤ M₂²` for every `ξ` gives
  `∫ ρ ∫ |K_i ⋆ f|² ≤ M₂² ∫ |f|²` (Q1 + Plancherel + Tonelli).
* `lintegral_habConv_three_le` (**Q3, general form**): for a σ-finite index measure `ρ` on `ι`
  (counting measure on `ℕ` for the dyadic sum, or `rotRho.prod count` on `Rot × ℕ`) and a jointly
  measurable family `K i ∈ L¹ ∩ L²` with that orthogonality bound and `‖K_i‖₁ ≤ M∞`,
  `∫ ρ ∫ |K_i ⋆ f|³ ≤ 27 M₂² M∞ ∫ |f|³` for `f ∈ L³`, by `eLpNorm_three_le_of_two_top` between the
  `L² → L²(ρ ⊗ dx)` bound and the `L^∞` bound `|K_i ⋆ f| ≤ ‖K_i‖₁ ‖f‖_∞`
  (`enorm_habConv_le_top`). No Littlewood–Paley square function.
* `habLPKer0` (`𝓕 habLPKer0 = habBump - habBump (2 ·)`, vanishing off `1/2 < ‖ξ‖ < 2`) and
  `habDyadicKer k x = 2^{3k} habLPKer0 (2^k x)`, so `𝓕 (habDyadicKer k) ξ = 𝓕 habLPKer0 (ξ / 2^k)`.
* `tsum_fourier_habDyadicKer_sq_le`: `∑_k |𝓕 (habDyadicKer k) ξ|² ≤ 2` (at most two `k` see `ξ`).
* `lintegral_dyadic_three_le` (**Q3, dyadic form**): `∑_k ‖P_k f‖₃³ ≤ 54 ‖habLPKer0‖₁ ‖f‖₃³` for
  `f ∈ L³`, `P_k f = habDyadicKer k ⋆ f`.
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
  refine memLp_iff.2 ((eLpNorm_fourier_mul_le K hm).trans_lt
    (ENNReal.mul_lt_top ?_ hg.eLpNorm_lt_top))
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
      (memLp_fourier_mul hK1
        (Lp.memLp (𝓕 (φ.toLp 2 volume) : Lp ℂ 2 (volume : Measure R3)))).coeFn_toLp]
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
  exact (stronglyMeasurable_habConv_param hK
    hf.stronglyMeasurable_mk.measurable).aestronglyMeasurable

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

/-! ### Q3, dyadic form -/

theorem fourier_sub_of_integrable {f g : R3 → ℂ} (hf : Integrable f) (hg : Integrable g)
    (ξ : R3) : 𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  rw [Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_sub
    ((Real.fourierIntegral_convergent_iff ξ).2 hf) ((Real.fourierIntegral_convergent_iff ξ).2 hg)]
  simp_rw [smul_sub]

/-- `∫ |c k(R x)|² = |c|² R⁻³ ∫ |k|²`, so dilates of `L²` functions are in `L²`. -/
theorem memLp_two_dilate (c : ℂ) {R : ℝ} (hR : 0 < R) {k : R3 → ℂ} (hk : Measurable k)
    (hk2 : MemLp k 2) : MemLp (fun x => c * k (R • x)) 2 := by
  have hm : Measurable (fun x : R3 => c * k (R • x)) :=
    measurable_const.mul (hk.comp (measurable_const_smul R))
  refine memLp_iff.2 ?_
  have h : eLpNorm (fun x => c * k (R • x)) 2 volume ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq_eq hm.aestronglyMeasurable]
    simp_rw [eNorm_mul, mul_pow]
    rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
      lintegral_comp_smul_R3 (fun y => ‖k y‖ₑ ^ 2) (hk.eNorm.pow_const 2) hR,
      ← eLpNorm_two_sq_eq hk.aestronglyMeasurable]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top eNorm_ne_top.lt_top)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top hk2.eLpNorm_lt_top))
  by_contra hc
  rw [not_lt, top_le_iff] at hc
  rw [hc] at h
  simp at h

/-- The inverse transform `ψ̌` of the annular cutoff `ψ = habBump - habBump (2 ·)`. -/
def habLPKer0 : R3 → ℂ := fun x => habKer x - (1 / 8 : ℂ) * habKer ((1 / 2 : ℝ) • x)

theorem continuous_habLPKer0 : Continuous habLPKer0 := by
  unfold habLPKer0
  have := habKer.continuous
  fun_prop

theorem integrable_habLPKer0 : Integrable habLPKer0 :=
  habKer.integrable.sub (integrable_dilate _ (by norm_num) habKer.integrable)

theorem memLp_two_habLPKer0 : MemLp habLPKer0 2 :=
  (habKer.memLp 2 volume).sub (memLp_two_dilate _ (by norm_num) habKer.continuous.measurable
    (habKer.memLp 2 volume))

theorem fourier_habLPKer0 (ξ : R3) :
    𝓕 habLPKer0 ξ = habBump ξ - habBump ((2 : ℝ) • ξ) := by
  unfold habLPKer0
  rw [fourier_sub_of_integrable habKer.integrable
    (integrable_dilate _ (by norm_num) habKer.integrable), fourier_dilate _ (by norm_num),
    fourier_habKer, fourier_habKer]
  norm_num

theorem norm_fourier_habLPKer0_le (ξ : R3) : ‖𝓕 habLPKer0 ξ‖ ≤ 1 := by
  rw [fourier_habLPKer0, habBump_apply, habBump_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have h1 := habBumpR.nonneg' ξ
  have h2 := habBumpR.le_one (x := ξ)
  have h3 := habBumpR.nonneg' ((2 : ℝ) • ξ)
  have h4 := habBumpR.le_one (x := (2 : ℝ) • ξ)
  constructor <;> linarith

/-- `ψ` vanishes off the annulus `1/2 < ‖ξ‖ < 2`. -/
theorem fourier_habLPKer0_eq_zero {ξ : R3} (h : ‖ξ‖ ≤ 1 / 2 ∨ 2 ≤ ‖ξ‖) :
    𝓕 habLPKer0 ξ = 0 := by
  rw [fourier_habLPKer0]
  rcases h with h | h
  · rw [habBump_eq_one (by linarith), habBump_eq_one, sub_self]
    rw [norm_smul, Real.norm_two]; linarith
  · have e1 : habBumpR ξ = 0 := habBumpR.zero_of_le_dist (by
      rw [dist_zero_right]; exact h)
    have e2 : habBumpR ((2 : ℝ) • ξ) = 0 := habBumpR.zero_of_le_dist (by
      rw [dist_zero_right, norm_smul, Real.norm_two]
      change (2 : ℝ) ≤ 2 * ‖ξ‖; linarith)
    rw [habBump_apply, habBump_apply, e1, e2, sub_self]

/-- **The dyadic Littlewood–Paley kernel** at scale `2^k`: `𝓕 (habDyadicKer k) ξ = ψ(ξ / 2^k)`. -/
def habDyadicKer (k : ℕ) : R3 → ℂ :=
  fun x => (((2 : ℝ) ^ k) ^ 3 : ℝ) * habLPKer0 (((2 : ℝ) ^ k) • x)

theorem fourier_habDyadicKer (k : ℕ) (ξ : R3) :
    𝓕 (habDyadicKer k) ξ = 𝓕 habLPKer0 (((2 : ℝ) ^ k)⁻¹ • ξ) := by
  unfold habDyadicKer
  rw [fourier_dilate _ (by positivity)]
  have : (((2 : ℝ) ^ k) ^ 3 : ℂ) * (((((2 : ℝ) ^ k) ^ 3)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; field_simp
  rw [show ((((2 : ℝ) ^ k) ^ 3 : ℝ) : ℂ) = (((2 : ℝ) ^ k) ^ 3 : ℂ) by push_cast; rfl, this, one_mul]

theorem continuous_habDyadicKer (k : ℕ) : Continuous (habDyadicKer k) := by
  unfold habDyadicKer
  have := continuous_habLPKer0
  fun_prop

theorem integrable_habDyadicKer (k : ℕ) : Integrable (habDyadicKer k) :=
  integrable_dilate _ (by positivity) integrable_habLPKer0

theorem memLp_two_habDyadicKer (k : ℕ) : MemLp (habDyadicKer k) 2 :=
  memLp_two_dilate _ (by positivity) continuous_habLPKer0.measurable memLp_two_habLPKer0

theorem eLpNorm_one_habDyadicKer (k : ℕ) :
    eLpNorm (habDyadicKer k) 1 volume = eLpNorm habLPKer0 1 volume := by
  unfold habDyadicKer
  rw [eLpNorm_one_dilate _ (by positivity) continuous_habLPKer0.measurable]
  have hR : (0 : ℝ) < ((2 : ℝ) ^ k) ^ 3 := by positivity
  rw [show ‖((((2 : ℝ) ^ k) ^ 3 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (((2 : ℝ) ^ k) ^ 3) by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hR.le],
    ← ENNReal.ofReal_mul hR.le, mul_inv_cancel₀ hR.ne', ENNReal.ofReal_one, one_mul]

/-- A sequence bounded by `1` and supported where `r < 2^k < 4 r` sums to at most `2`. -/
theorem tsum_le_two_of_window {a : ℕ → ℝ≥0∞} (ha : ∀ k, a k ≤ 1) {r : ℝ}
    (hw : ∀ k, a k ≠ 0 → r < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 4 * r) : ∑' k, a k ≤ 2 := by
  classical
  by_cases h : ∃ k, a k ≠ 0
  · set k0 := Nat.find h
    have hz : ∀ k ∉ ({k0, k0 + 1} : Finset ℕ), a k = 0 := by
      intro k hk
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · exact Nat.find_min h hlt hne
      · have hk2 : k0 + 2 ≤ k := by omega
        have h0 := (hw k0 (Nat.find_spec h)).1
        have h1 := (hw k hne).2
        have : (2 : ℝ) ^ (k0 + 2) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk2
        rw [pow_add] at this
        linarith
    rw [tsum_eq_sum hz, Finset.sum_pair (by omega)]
    calc a k0 + a (k0 + 1) ≤ 1 + 1 := add_le_add (ha _) (ha _)
      _ = 2 := one_add_one_eq_two
  · push Not at h
    simp [h]

/-- **Almost orthogonality** of the dyadic pieces: `∑_k |ψ(ξ / 2^k)|² ≤ 2`. -/
theorem tsum_fourier_habDyadicKer_sq_le (ξ : R3) :
    ∑' k, ‖𝓕 (habDyadicKer k) ξ‖ₑ ^ 2 ≤ 2 := by
  refine tsum_le_two_of_window (r := ‖ξ‖ / 2) (fun k => ?_) (fun k hk => ?_)
  · rw [fourier_habDyadicKer]
    have := norm_fourier_habLPKer0_le (((2 : ℝ) ^ k)⁻¹ • ξ)
    have h1 : ‖𝓕 habLPKer0 (((2 : ℝ) ^ k)⁻¹ • ξ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 this
    simpa using pow_le_one₀ bot_le h1
  · rw [fourier_habDyadicKer] at hk
    have hR : (0 : ℝ) < 2 ^ k := by positivity
    have hn : ‖((2 : ℝ) ^ k)⁻¹ • ξ‖ = ‖ξ‖ / 2 ^ k := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hR.le, inv_mul_eq_div]
    have hne : ¬ (‖((2 : ℝ) ^ k)⁻¹ • ξ‖ ≤ 1 / 2 ∨ 2 ≤ ‖((2 : ℝ) ^ k)⁻¹ • ξ‖) := fun h' => by
      apply hk; rw [fourier_habLPKer0_eq_zero h']; simp
    push Not at hne
    rw [hn] at hne
    obtain ⟨h1, h2⟩ := hne
    rw [lt_div_iff₀ hR] at h1
    rw [div_lt_iff₀ hR] at h2
    constructor <;> linarith

/-- **Q3, dyadic form: the `ℓ³(L³)` bound.** For `f ∈ L³`, with `P_k f = habDyadicKer k ⋆ f`
the Littlewood–Paley piece at frequency `~ 2^k`,
`∑_k ‖P_k f‖₃³ ≤ 54 ‖ψ̌‖₁ ‖f‖₃³`. -/
theorem lintegral_dyadic_three_le {f : R3 → ℂ} (hf : MemLp f 3) :
    ∑' k, ∫⁻ x, ‖habConv (habDyadicKer k) f x‖ₑ ^ 3 ≤
      54 * eLpNorm habLPKer0 1 volume * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  have hK : Measurable (Function.uncurry habDyadicKer) :=
    measurable_from_prod_countable_right fun k => (continuous_habDyadicKer k).measurable
  have hM2 : (ENNReal.ofReal (Real.sqrt 2)) ^ 2 = 2 := by
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]; norm_num
  have key := lintegral_habConv_three_le (ρ := Measure.count) hK integrable_habDyadicKer
    memLp_two_habDyadicKer ENNReal.ofReal_ne_top (eLpNorm_one_ne_top integrable_habLPKer0)
    (fun ξ => by rw [lintegral_count, hM2]; exact tsum_fourier_habDyadicKer_sq_le ξ)
    (fun k => (eLpNorm_one_habDyadicKer k).le) hf
  rw [lintegral_count, hM2] at key
  calc _ ≤ _ := key
    _ = 54 * eLpNorm habLPKer0 1 volume * ∫⁻ x, ‖f x‖ₑ ^ 3 := by ring_nf

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
