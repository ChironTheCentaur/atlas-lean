/-
Copyright (c) 2026 atlas-lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemma42LowLow3D
public import MathlibExt.Analysis.Scattering.HabermanDyadicL3Bound3D
public import MathlibExt.Analysis.Scattering.HabermanLemma51Average3D

/-!
# Haberman Lemma 5.1 for the operators of Lemma 4.2 (AH81, Q4)

Haberman (arXiv:1410.2201), Lemma 5.1, with `T` literally the operator `habT` of Lemma 4.2
(`HabermanLemma42LowLow3D.lean`): `habT τ F k m j` is the dyadic derivative kernel at scale
`λ_k = habLam τ k` composed with the line average along `F.e1` at scale `ν_m = habLev τ m`.

## The bridge `habT ↔ habConv`

`habT` is a translation average over `ℝ³ × ℝ` (`habTrans`), while Q3's interpolation
`lintegral_habConv_three_le` is for convolutions on `ℝ³` (`habConv`). The bridge is the
**line-averaged kernel** `habLineKer k h ω y = ∫ h(s) k(y - s ω) ds`: by the shear
`(t, s) ↦ (t + s ω, s)` (measure preserving on `ℝ³ × ℝ`) and Fubini,
* `habTrans_eq_habConv`: `habTrans (k ⊗ h) (t + s ω) f x = (habLineKer k h ω ⋆ f) x` whenever the
  double integral converges absolutely, which holds for a.e. `x` when `f ∈ L³`
  (`ae_integrable_habTrans`);
* `fourier_habLineKer`: `𝓕 (habLineKer k h ω) ξ = 𝓕⁻ k (-ξ) · ∫ h(s) 𝐞(-s ⟨ξ, ω⟩) ds`.

## Main result

`habLemma51_habT`: for `f` measurable with `‖f‖₃ < ∞`,
`∫ρ ∫ |habT τ (U F) k m j f|³ dx dρ(U) ≤ habT51Const · min(1, ν_m/λ_k) · ‖f‖₃³`,
with `ρ = rotRho` (Haar probability on rotations) and `habT51Const` independent of
`τ, F, k, m, j, f`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Real FourierTransform
open scoped ENNReal SchwartzMap Convolution

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### The shear `(t, s) ↦ (t + s ω, s)` -/

/-- The shear of `ℝ³ × ℝ` along `ω`. -/
def habShear (ω : R3) : (R3 × ℝ) ≃ᵐ (R3 × ℝ) where
  toFun p := (p.1 + p.2 • ω, p.2)
  invFun p := (p.1 - p.2 • ω, p.2)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := by
    change Measurable (fun p : R3 × ℝ => (p.1 + p.2 • ω, p.2)); fun_prop
  measurable_invFun := by
    change Measurable (fun p : R3 × ℝ => (p.1 - p.2 • ω, p.2)); fun_prop

theorem habShear_apply (ω : R3) (p : R3 × ℝ) : habShear ω p = (p.1 + p.2 • ω, p.2) := rfl

theorem measurePreserving_habShear (ω : R3) :
    MeasurePreserving (habShear ω) (volume.prod volume) (volume.prod volume) := by
  have hS : MeasurePreserving (fun q : ℝ × R3 => (q.1, q.2 + q.1 • ω))
      ((volume : Measure ℝ).prod (volume : Measure R3)) (volume.prod volume) :=
    (MeasurePreserving.id volume).skew_product (by fun_prop)
      (Filter.Eventually.of_forall fun s => (measurePreserving_add_right volume (s • ω)).map_eq)
  have h := (Measure.measurePreserving_swap.comp hS).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure R3)) (ν := (volume : Measure ℝ)))
  convert h using 1
  funext p; rfl

/-! ### The line-averaged kernel -/

/-- `habLineKer k h ω y = ∫ h(s) k(y - s ω) ds`. -/
def habLineKer (k : R3 → ℂ) (h : ℝ → ℂ) (ω : R3) (y : R3) : ℂ :=
  ∫ s, h s * k (y - s • ω)

theorem stronglyMeasurable_habLineKer {k : R3 → ℂ} {h : ℝ → ℂ} (hk : Measurable k)
    (hh : Measurable h) (ω : R3) : StronglyMeasurable (habLineKer k h ω) := by
  have : StronglyMeasurable (Function.uncurry fun (y : R3) (s : ℝ) => h s * k (y - s • ω)) :=
    ((hh.comp measurable_snd).mul (hk.comp (measurable_fst.sub (by fun_prop)))).stronglyMeasurable
  exact this.integral_prod_right'

theorem lintegral_habLineKer_le {k : R3 → ℂ} {h : ℝ → ℂ} (hk : Measurable k) (hh : Measurable h)
    (ω : R3) :
    ∫⁻ y, ‖habLineKer k h ω y‖ₑ ≤ (∫⁻ t, ‖k t‖ₑ) * ∫⁻ s, ‖h s‖ₑ := by
  have e := eLpNorm_integral_translate_le (ν := (volume : Measure ℝ)) (p := 1) le_rfl
    ENNReal.one_ne_top hh (y := fun s => s • ω) (by fun_prop) hk
  change eLpNorm (habLineKer k h ω) 1 volume ≤ _ at e
  rw [eLpNorm_one_eq_lintegral_eNorm hk.aestronglyMeasurable,
    eLpNorm_one_eq_lintegral_eNorm (stronglyMeasurable_habLineKer hk hh ω).aestronglyMeasurable,
    mul_comm] at e
  exact e

/-- **The bridge.** If the double integral defining `habTrans` converges absolutely at `x`, the
translation average along `t + s ω` is the convolution with the line-averaged kernel. -/
theorem habTrans_eq_habConv {k : R3 → ℂ} {h : ℝ → ℂ} (ω : R3) {f : R3 → ℂ} {x : R3}
    (hint : Integrable (fun p => habOpKer k h p * f (x - habOpShift ω p)) (volume.prod volume)) :
    habTrans (volume.prod volume) (habOpKer k h) (habOpShift ω) f x =
      habConv (habLineKer k h ω) f x := by
  have hS := measurePreserving_habShear ω
  set G : R3 × ℝ → ℂ := fun q => h q.2 * k (q.1 - q.2 • ω) * f (x - q.1) with hGdef
  have hGS : (fun p => G (habShear ω p)) =
      fun p => habOpKer k h p * f (x - habOpShift ω p) := by
    funext p; simp only [G, habShear_apply, habOpKer, habOpShift, add_sub_cancel_right]; ring
  have hG : Integrable G (volume.prod volume) := by
    rw [← hS.integrable_comp_emb (habShear ω).measurableEmbedding, Function.comp_def, hGS]
    exact hint
  rw [habConv_apply]
  symm
  calc ∫ y, habLineKer k h ω y * f (x - y) = ∫ y, ∫ s, G (y, s) := by
        congr 1; funext y; rw [habLineKer, ← integral_mul_const]
    _ = ∫ q, G q ∂(volume.prod volume) := (integral_prod G hG).symm
    _ = ∫ p, G (habShear ω p) ∂(volume.prod volume) := (hS.integral_comp' G).symm
    _ = _ := by rw [hGS]; rfl

/-- **Fourier transform of the line-averaged kernel.** -/
theorem fourier_habLineKer {k : R3 → ℂ} {h : ℝ → ℂ} (hk : Integrable k) (hh : Integrable h)
    (ω ξ : R3) :
    𝓕 (habLineKer k h ω) ξ = 𝓕⁻ k (-ξ) * ∫ s, h s * (𝐞 (s * inner ℝ (-ξ) ω) : ℂ) := by
  have hS := measurePreserving_habShear ω
  set G : R3 × ℝ → ℂ := fun q => (𝐞 (-inner ℝ q.1 ξ) : ℂ) * (h q.2 * k (q.1 - q.2 • ω))
    with hGdef
  have hGS : (fun p => G (habShear ω p)) =
      fun p => habOpKer k h p * (𝐞 (inner ℝ (-ξ) (habOpShift ω p)) : ℂ) := by
    funext p
    simp only [G, habShear_apply, habOpKer, habOpShift, add_sub_cancel_right, inner_neg_left,
      real_inner_comm ξ]
    ring
  have hint : Integrable (fun p => habOpKer k h p * (𝐞 (inner ℝ (-ξ) (habOpShift ω p)) : ℂ))
      (volume.prod volume) := by
    refine (integrable_habOpKer hk hh).mul_bdd (c := 1) ?_ (Filter.Eventually.of_forall fun p => by simp)
    exact (by unfold habOpShift; fun_prop : Continuous fun p : R3 × ℝ =>
      (𝐞 (inner ℝ (-ξ) (habOpShift ω p)) : ℂ)).aestronglyMeasurable
  have hG : Integrable G (volume.prod volume) := by
    rw [← hS.integrable_comp_emb (habShear ω).measurableEmbedding, Function.comp_def, hGS]
    exact hint
  rw [Real.fourier_eq]
  calc ∫ y, 𝐞 (-inner ℝ y ξ) • habLineKer k h ω y = ∫ y, ∫ s, G (y, s) := by
        congr 1; funext y; rw [habLineKer, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
    _ = ∫ q, G q ∂(volume.prod volume) := (integral_prod G hG).symm
    _ = ∫ p, G (habShear ω p) ∂(volume.prod volume) := (hS.integral_comp' G).symm
    _ = _ := by rw [hGS, integral_habOpKer_mul]

/-- For `f ∈ L^r` (`r ≥ 1`) and an `L¹` kernel, the translation average converges absolutely at
a.e. `x`. -/
theorem ae_integrable_translate {T : Type*} [MeasurableSpace T] {ν : Measure T} [SFinite ν]
    {K : T → ℂ} (hK : Measurable K) (hK1 : ∫⁻ p, ‖K p‖ₑ ∂ν ≠ ⊤) {Φ : T → R3} (hΦ : Measurable Φ)
    {f : R3 → ℂ} (hf : Measurable f) {r : ℝ} (hr : 1 ≤ r) (hfr : ∫⁻ x, ‖f x‖ₑ ^ r ≠ ⊤) :
    ∀ᵐ x, Integrable (fun p => K p * f (x - Φ p)) ν := by
  set W := ∫⁻ p, ‖K p‖ₑ ∂ν
  set X := ∫⁻ x, ‖f x‖ₑ ^ r
  have hr0 : 0 < r := by linarith
  have hmeas : Measurable (fun z : R3 × T => ‖K z.2‖ₑ * ‖f (z.1 - Φ z.2)‖ₑ ^ r) :=
    (hK.comp measurable_snd).eNorm.mul
      ((hf.comp (measurable_fst.sub (hΦ.comp measurable_snd))).eNorm.pow_const r)
  have htot : ∫⁻ x, ∫⁻ p, ‖K p‖ₑ * ‖f (x - Φ p)‖ₑ ^ r ∂ν = W * X := by
    rw [lintegral_lintegral_swap (f := fun x p => ‖K p‖ₑ * ‖f (x - Φ p)‖ₑ ^ r)
      hmeas.aemeasurable, ← lintegral_mul_const _ hK.eNorm]
    congr 1; funext p
    rw [lintegral_const_mul' _ _ eNorm_ne_top]
    congr 1
    exact lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ r) (Φ p)
  have hfin : ∀ᵐ x, ∫⁻ p, ‖K p‖ₑ * ‖f (x - Φ p)‖ₑ ^ r ∂ν < ⊤ := by
    refine ae_lt_top' hmeas.lintegral_prod_right'.aemeasurable ?_
    rw [htot]; exact ENNReal.mul_ne_top hK1 hfr
  filter_upwards [hfin] with x hx
  have hfx : Measurable fun p => f (x - Φ p) := hf.comp (measurable_const.sub hΦ)
  refine ⟨(hK.mul hfx).aestronglyMeasurable, ?_⟩
  change ∫⁻ p, ‖K p * f (x - Φ p)‖ₑ ∂ν < ⊤
  simp_rw [eNorm_mul]
  have hJ := lintegral_mul_rpow_le ν hr hK.eNorm.aemeasurable hfx.eNorm.aemeasurable
  have hlt : (∫⁻ p, ‖K p‖ₑ * ‖f (x - Φ p)‖ₑ ∂ν) ^ r < ⊤ :=
    lt_of_le_of_lt hJ (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by linarith) hK1) hx)
  exact (ENNReal.rpow_lt_top_iff_of_pos hr0).1 hlt

/-! ### The kernel of `habT` -/

/-- **The convolution kernel of `T^j_{λ_k,ν_m}`**: the dyadic derivative kernel averaged along the
line `s ↦ s ν⁻¹ e₁`. -/
def habTKer (τ : ℝ) (F : HabFrame) (k m : ℕ) (j : Fin 3) : R3 → ℂ :=
  habLineKer (habDKer (habLam τ k) j) habH (habDir τ F m)

theorem lintegral_habDKer_le {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) :
    ∫⁻ t, ‖habDKer lam j t‖ₑ ≤ 2 * eLpNorm (habG j : R3 → ℂ) 1 volume := by
  have h1 := eLpNorm_habLKer hlam j
  have h2 := eLpNorm_habLKer (half_pos hlam) j
  rw [eLpNorm_one_eq_lintegral_eNorm (continuous_habLKer _ j).aestronglyMeasurable] at h1 h2
  calc ∫⁻ t, ‖habDKer lam j t‖ₑ
      ≤ ∫⁻ t, (‖habLKer lam j t‖ₑ + ‖habLKer (lam / 2) j t‖ₑ) := by
        refine lintegral_mono fun t => ?_
        unfold habDKer
        refine (eNorm_sub_le).trans (add_le_add le_rfl ?_)
        rw [eNorm_mul]
        calc ‖(1 / 2 : ℂ)‖ₑ * ‖habLKer (lam / 2) j t‖ₑ ≤ 1 * ‖habLKer (lam / 2) j t‖ₑ := by
              gcongr
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (by norm_num)
          _ = _ := one_mul _
    _ = 2 * eLpNorm (habG j : R3 → ℂ) 1 volume := by
        rw [lintegral_add_left (continuous_habLKer _ j).measurable.eNorm, h1, h2, two_mul]

theorem measurable_habDKer (lam : ℝ) (j : Fin 3) : Measurable (habDKer lam j) :=
  (continuous_habDKer lam j).measurable

theorem lintegral_habH_ne_top : ∫⁻ s, ‖habH s‖ₑ ≠ ⊤ :=
  (habH.integrable (μ := volume)).2.ne

/-- `habT = habTKer ⋆ ·` a.e., for `f ∈ L^r`, `r ≥ 1`. -/
theorem habT_ae_eq_habConv {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3)
    {f : R3 → ℂ} (hf : Measurable f) {r : ℝ} (hr : 1 ≤ r) (hfr : ∫⁻ x, ‖f x‖ₑ ^ r ≠ ⊤) :
    habT τ F k m j f =ᵐ[volume] habConv (habTKer τ F k m j) f := by
  have hκ := measurable_habDKer (habLam τ k) j
  have hK : Measurable (habOpKer (habDKer (habLam τ k) j) habH) := by
    unfold habOpKer; have := habH.continuous.measurable; fun_prop
  have hK1 : ∫⁻ p, ‖habOpKer (habDKer (habLam τ k) j) habH p‖ₑ ∂(volume.prod volume) ≠ ⊤ := by
    rw [lintegral_habOpKer hκ habH.continuous.measurable]
    exact ENNReal.mul_ne_top (integrable_habDKer (habLam_pos hτ k) j).2.ne lintegral_habH_ne_top
  filter_upwards [ae_integrable_translate hK hK1 (measurable_habOpShift (habDir τ F m)) hf hr hfr]
    with x hx
  exact habTrans_eq_habConv _ hx

theorem fourier_habTKer {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3) (ξ : R3) :
    𝓕 (habTKer τ F k m j) ξ =
      habTMul (habLam τ k) j (-ξ) * habPsi (inner ℝ (-ξ) (habDir τ F m)) := by
  rw [habTKer, fourier_habLineKer (integrable_habDKer (habLam_pos hτ k) j) habH.integrable,
    integral_habH_mul, fourierInv_habDKer (habLam_pos hτ k)]

theorem memLp_two_habDKer {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) : MemLp (habDKer lam j) 2 := by
  have hL : ∀ {ε : ℝ}, 0 < ε → MemLp (habLKer ε j) 2 := fun hε =>
    memLp_two_dilate _ hε (habG j).continuous.measurable ((habG j).memLp 2)
  exact (hL hlam).sub ((hL (half_pos hlam)).const_mul _)

theorem stronglyMeasurable_habTKer (τ : ℝ) (F : HabFrame) (k m : ℕ) (j : Fin 3) :
    StronglyMeasurable (habTKer τ F k m j) :=
  stronglyMeasurable_habLineKer (measurable_habDKer _ j) habH.continuous.measurable _

theorem lintegral_habTKer_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3) :
    ∫⁻ y, ‖habTKer τ F k m j y‖ₑ ≤
      2 * eLpNorm (habG j : R3 → ℂ) 1 volume * ∫⁻ s, ‖habH s‖ₑ :=
  (lintegral_habLineKer_le (measurable_habDKer _ j) habH.continuous.measurable _).trans
    (mul_le_mul' (lintegral_habDKer_le (habLam_pos hτ k) j) le_rfl)

theorem integrable_habTKer {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3) :
    Integrable (habTKer τ F k m j) := by
  refine ⟨(stronglyMeasurable_habTKer τ F k m j).aestronglyMeasurable, ?_⟩
  refine lt_of_le_of_lt (lintegral_habTKer_le hτ F k m j) (ENNReal.mul_lt_top
    (ENNReal.mul_lt_top (by norm_num) ?_) lintegral_habH_ne_top.lt_top)
  exact (eLpNorm_one_ne_top ((habG j).integrable)).lt_top

theorem memLp_two_habTKer {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3) :
    MemLp (habTKer τ F k m j) 2 := by
  refine memLp_iff.2 ?_
  have e := eLpNorm_integral_translate_le (ν := (volume : Measure ℝ)) (p := 2) one_le_two
    (by norm_num) habH.continuous.measurable (y := fun s => s • habDir τ F m) (by fun_prop)
    (measurable_habDKer (habLam τ k) j)
  change eLpNorm (habTKer τ F k m j) 2 volume ≤ _ at e
  exact lt_of_le_of_lt e (ENNReal.mul_lt_top lintegral_habH_ne_top.lt_top
    (memLp_two_habDKer (habLam_pos hτ k) j).eLpNorm_lt_top)

theorem habDir_map (τ : ℝ) (F : HabFrame) (U : Rot) (m : ℕ) :
    habDir τ (F.map (rotU U)) m = (habLev τ m)⁻¹ • (U : R3 →L[ℝ] R3) F.e1 := rfl

theorem measurable_habTKer_rot (τ : ℝ) (F : HabFrame) (k m : ℕ) (j : Fin 3) :
    Measurable (Function.uncurry fun (U : Rot) => habTKer τ (F.map (rotU U)) k m j) := by
  have hc : Continuous (fun q : (Rot × R3) × ℝ => habH q.2 *
      habDKer (habLam τ k) j (q.1.2 - q.2 • ((habLev τ m)⁻¹ • (q.1.1 : R3 →L[ℝ] R3) F.e1))) := by
    have h1 := habH.continuous
    have h2 := continuous_habDKer (habLam τ k) j
    have h3 : Continuous fun q : (Rot × R3) × ℝ => (q.1.1 : R3 →L[ℝ] R3) F.e1 :=
      (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).clm_apply
        continuous_const
    fun_prop
  exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

/-! ### The averaged `L²` end: the multiplier of `habTKer` over rotations -/

/-- `habTMul λ j` vanishes on `‖ξ‖ ≤ λ/2`. -/
theorem habTMul_eq_zero {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) {ξ : R3} (h : ‖ξ‖ ≤ lam / 2) :
    habTMul lam j ξ = 0 := by
  have h1 : ‖lam⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le, inv_mul_le_iff₀ hlam]; linarith
  have h2 : ‖(lam / 2)⁻¹ • ξ‖ ≤ 1 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)]
    linarith
  unfold habTMul habLMul
  rw [habBump_eq_one h1, habBump_eq_one h2]
  simp only [inner_smul_left, RCLike.conj_to_real, mul_one]
  push_cast
  field_simp
  ring

theorem habPsi_eq_zero {r : ℝ} (h : 2 < |r|) : habPsi r = 0 := by
  rw [habPsi_apply, habBump1R.zero_of_le_dist (by simp [habBump1R]; linarith)]
  simp

theorem lintegral_rot_fourier_habTKer_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ)
    (j : Fin 3) (ξ : R3) :
    ∫⁻ U, ‖𝓕 (habTKer τ (F.map (rotU U)) k m j) ξ‖ₑ ^ 2 ∂rotRho ≤
      ENNReal.ofReal (36 * π ^ 2 * min 1 (8 * habLev τ m / habLam τ k)) := by
  set lam := habLam τ k
  set ν := habLev τ m
  have hlam : 0 < lam := habLam_pos hτ k
  have hν : 0 < ν := by simp only [ν, habLev]; positivity
  set ψ : ℝ → ℂ := fun s => habPsi (-s)
  have hψ1 : ∀ s, ‖ψ s‖ ≤ 1 := fun s => norm_habPsi_le _
  have hψ2 : ∀ s, 2 < |s| → ψ s = 0 := fun s hs => habPsi_eq_zero (by rwa [abs_neg])
  have hrw : ∀ U : Rot, ‖𝓕 (habTKer τ (F.map (rotU U)) k m j) ξ‖ₑ ^ 2 =
      ‖habTMul lam j (-ξ)‖ₑ ^ 2 * ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 := by
    intro U
    rw [fourier_habTKer hτ, eNorm_mul, mul_pow, habDir_map]
    congr 3
    simp only [ψ, inner_neg_left, inner_smul_right, rotU_apply, real_inner_comm ξ, div_eq_inv_mul]
    rw [mul_neg]
  simp_rw [hrw]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
  by_cases hξ : ‖ξ‖ ≤ lam / 2
  · rw [habTMul_eq_zero hlam j (by rwa [norm_neg]), eNorm_zero]; simp
  push Not at hξ
  have hξ0 : ξ ≠ 0 := fun h => by rw [h, norm_zero] at hξ; linarith
  have hT : ‖habTMul lam j (-ξ)‖ₑ ^ 2 ≤ ENNReal.ofReal (36 * π ^ 2) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have := norm_habTMul_le lam j (-ξ)
    nlinarith [norm_nonneg (habTMul lam j (-ξ)), Real.pi_pos]
  have hI1 : ∫⁻ U, ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 ∂rotRho ≤ 1 := by
    calc _ ≤ ∫⁻ _ : Rot, 1 ∂rotRho := lintegral_mono fun U => by
            have : ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ≤ 1 := by
              rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (hψ1 _)
            simpa using pow_le_one₀ bot_le this
      _ = 1 := by simp
  have hI2 : ∫⁻ U, ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 ∂rotRho ≤
      ENNReal.ofReal (8 * ν / lam) := by
    refine (lintegral_rot_dir_sq_le F hψ1 hψ2 hν hξ0).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_div_iff₀ (by linarith) hlam]; nlinarith
  calc ‖habTMul lam j (-ξ)‖ₑ ^ 2 * ∫⁻ U, ‖ψ (inner ℝ (rotU U F.e1) ξ / ν)‖ₑ ^ 2 ∂rotRho
      ≤ ENNReal.ofReal (36 * π ^ 2) * ENNReal.ofReal (min 1 (8 * ν / lam)) := by
        gcongr
        rw [ENNReal.ofReal_min, ENNReal.ofReal_one]
        exact le_min hI1 hI2
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### Lemma 5.1 for `habT` -/

/-- `∑ⱼ ‖habG j‖₁`, a bound for every `‖habG j‖₁`. -/
def habGL1 : ℝ≥0∞ := ∑ j : Fin 3, eLpNorm (habG j : R3 → ℂ) 1 volume

theorem eLpNorm_habG_le_habGL1 (j : Fin 3) : eLpNorm (habG j : R3 → ℂ) 1 volume ≤ habGL1 :=
  Finset.single_le_sum (f := fun j : Fin 3 => eLpNorm (habG j : R3 → ℂ) 1 volume)
    (fun _ _ => bot_le) (Finset.mem_univ j)

theorem habGL1_ne_top : habGL1 ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun j _ => eLpNorm_one_ne_top (habG j).integrable

/-- The constant of `habLemma51_habT`: `27 · 36 π² · 8 · (2 ∑ⱼ‖habG j‖₁ ‖habH‖₁)`. -/
def habT51Const : ℝ≥0∞ :=
  27 * ENNReal.ofReal (36 * π ^ 2 * 8) * (2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ)

theorem habT51Const_ne_top : habT51Const ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) habGL1_ne_top) lintegral_habH_ne_top)

theorem min_one_mul_le (a : ℝ) : min 1 (8 * a) ≤ 8 * min 1 a := by
  rcases le_total a 1 with h | h
  · rw [min_eq_right h]; exact min_le_right _ _
  · rw [min_eq_left h]; exact (min_le_left _ _).trans (by norm_num)

/-- **Haberman's Lemma 5.1 for the operators of Lemma 4.2.** Averaged over rotations `U`
(`rotRho`), the `L³` norm of `T^j_{λ_k,ν_m}` in the rotated frame `U F` gains `(ν/λ)^{1/3}`:
`∫ρ ‖habT τ (U F) k m j f‖₃³ ≤ C · min(1, ν_m/λ_k) · ‖f‖₃³`, `C = habT51Const` absolute. -/
theorem habLemma51_habT {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ) (j : Fin 3)
    {f : R3 → ℂ} (hf : Measurable f) (hf3 : ∫⁻ x, ‖f x‖ₑ ^ 3 ≠ ⊤) :
    ∫⁻ U, ∫⁻ x, ‖habT τ (F.map (rotU U)) k m j f x‖ₑ ^ 3 ∂volume ∂rotRho ≤
      habT51Const * ENNReal.ofReal (min 1 (habLev τ m / habLam τ k)) * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  set lam := habLam τ k
  set ν := habLev τ m
  have hlam : 0 < lam := habLam_pos hτ k
  have hν : 0 < ν := by simp only [ν, habLev]; positivity
  have hfr : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ≠ ⊤ := by
    have e : ∀ x, ‖f x‖ₑ ^ (3 : ℝ) = ‖f x‖ₑ ^ (3 : ℕ) := fun x => by
      exact_mod_cast ENNReal.rpow_natCast _ 3
    simp_rw [e]; exact hf3
  have hf3' : MemLp f 3 := by
    refine memLp_iff.2 ?_
    rw [eLpNorm_three_eq hf.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf3
  set K : Rot → R3 → ℂ := fun U => habTKer τ (F.map (rotU U)) k m j
  set a : ℝ := min 1 (8 * ν / lam)
  have ha : 0 ≤ a := le_min zero_le_one (by positivity)
  set M₂ : ℝ≥0∞ := ENNReal.ofReal (6 * π * √a)
  set Minf : ℝ≥0∞ := 2 * eLpNorm (habG j : R3 → ℂ) 1 volume * ∫⁻ s, ‖habH s‖ₑ
  have hM₂sq : M₂ ^ 2 = ENNReal.ofReal (36 * π ^ 2 * a) := by
    rw [← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [mul_pow, Real.sq_sqrt ha]; ring
  have hMinf : Minf ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num)
    (eLpNorm_one_ne_top (habG j).integrable)) lintegral_habH_ne_top
  have key := lintegral_habConv_three_le (ρ := rotRho) (K := K)
    (measurable_habTKer_rot τ F k m j) (fun U => integrable_habTKer hτ _ k m j)
    (fun U => memLp_two_habTKer hτ _ k m j) (M₂ := M₂) (Minf := Minf) ENNReal.ofReal_ne_top hMinf
    (fun ξ => by rw [hM₂sq]; exact lintegral_rot_fourier_habTKer_le hτ F k m j ξ)
    (fun U => by
      rw [eLpNorm_one_eq_lintegral_eNorm (stronglyMeasurable_habTKer _ _ k m j).aestronglyMeasurable]
      exact lintegral_habTKer_le hτ _ k m j) hf3'
  have hae : ∀ U : Rot, ∫⁻ x, ‖habT τ (F.map (rotU U)) k m j f x‖ₑ ^ 3 ∂volume =
      ∫⁻ x, ‖habConv (K U) f x‖ₑ ^ 3 ∂volume := fun U =>
    lintegral_congr_ae ((habT_ae_eq_habConv hτ (F.map (rotU U)) k m j hf (by norm_num) hfr).mono
      fun x hx => by simp only [K]; rw [hx])
  simp_rw [hae]
  refine key.trans ?_
  rw [hM₂sq]
  have h8 : ENNReal.ofReal (36 * π ^ 2 * a) ≤
      ENNReal.ofReal (36 * π ^ 2 * 8) * ENNReal.ofReal (min 1 (ν / lam)) := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : a ≤ 8 * min 1 (ν / lam) := by
      simpa [a, mul_div_assoc] using min_one_mul_le (ν / lam)
    nlinarith [Real.pi_pos]
  have hG : Minf ≤ 2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ := by
    simp only [Minf]; gcongr; exact eLpNorm_habG_le_habGL1 j
  calc 27 * ENNReal.ofReal (36 * π ^ 2 * a) * Minf * ∫⁻ x, ‖f x‖ₑ ^ 3
      ≤ 27 * (ENNReal.ofReal (36 * π ^ 2 * 8) * ENNReal.ofReal (min 1 (ν / lam))) *
          (2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ 3 := by gcongr
    _ = habT51Const * ENNReal.ofReal (min 1 (ν / lam)) * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
        rw [habT51Const]; ring

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
