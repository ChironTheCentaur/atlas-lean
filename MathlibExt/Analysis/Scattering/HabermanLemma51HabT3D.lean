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
    refine (integrable_habOpKer hk hh).mul_bdd (c := 1) ?_
      (Filter.Eventually.of_forall fun p => by simp)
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
      rw [eLpNorm_one_eq_lintegral_eNorm
        (stronglyMeasurable_habTKer _ _ k m j).aestronglyMeasurable]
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

/-! ## Haberman's (23): all dyadic blocks in one interpolation

A bound per dyadic block `τ ∈ [2^k, 2^{k+1}]` would cost a factor `≈ k` (the number of line scales
`ν` kept), and `∑ (k+1)⁻¹ · k` diverges. The orthogonality across blocks is used by interpolating
once over the index `((k, k', m), (τ, U))` with the weight
`(k+1)⁻¹ 2^{-k} 1_{[2^k, 2^{k+1}]}(τ) · c(k', m)³ · 1_{m ≤ N k}`: at a fixed frequency `ξ` only
`O(1)` blocks `k` see the scale `λ = τ 2^{-k'} ~ ‖ξ‖`.

`c(k', m)` is Lemma 4.2's weight `(λ/τ)^β max(1, (λ/ν)^{1/3})` (`habW`), which is `τ`-free:
`λ/τ = 2^{-k'}`, `λ/ν = 8·2^m/2^{k'}`. -/

/-- `habTMul λ j` vanishes on `‖ξ‖ ≥ 2λ`. -/
theorem habTMul_eq_zero_of_ge {lam : ℝ} (hlam : 0 < lam) (j : Fin 3) {ξ : R3}
    (h : 2 * lam ≤ ‖ξ‖) : habTMul lam j ξ = 0 := by
  have h1 : 2 ≤ ‖lam⁻¹ • ξ‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hlam.le, le_inv_mul_iff₀ hlam]; linarith
  have h2 : 2 ≤ ‖(lam / 2)⁻¹ • ξ‖ := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (by positivity), le_inv_mul_iff₀ (by positivity)]
    linarith
  unfold habTMul habLMul
  rw [habBump_eq_zero h1, habBump_eq_zero h2]; simp

/-- Off the annulus `λ/2 < ‖ξ‖ < 2λ` the rotation-averaged multiplier vanishes. -/
theorem lintegral_rot_fourier_habTKer_eq_zero {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ)
    (j : Fin 3) {ξ : R3} (hξ : ¬ (habLam τ k / 2 < ‖ξ‖ ∧ ‖ξ‖ < 2 * habLam τ k)) :
    ∫⁻ U, ‖𝓕 (habTKer τ (F.map (rotU U)) k m j) ξ‖ₑ ^ 2 ∂rotRho = 0 := by
  have hlam := habLam_pos hτ k
  have h0 : habTMul (habLam τ k) j (-ξ) = 0 := by
    rcases not_and_or.1 hξ with h | h
    · exact habTMul_eq_zero hlam j (by rw [norm_neg]; linarith)
    · exact habTMul_eq_zero_of_ge hlam j (by rw [norm_neg]; linarith)
  simp_rw [fourier_habTKer hτ, h0, zero_mul]; simp

/-- `ν_m / λ_k = 2^k / (8 · 2^m)`, `τ`-free. -/
theorem habLev_div_habLam {τ : ℝ} (hτ : 0 < τ) (k m : ℕ) :
    habLev τ m / habLam τ k = 2 ^ k / (8 * 2 ^ m) := by
  unfold habLev habLam; field_simp

/-- The cube of Lemma 4.2's weight, in `τ`-free form: `2^{-3βk'} max(1, 8·2^m/2^{k'})`. -/
def habW3 (β : ℝ) (k m : ℕ) : ℝ := ((1 / 2 : ℝ) ^ k) ^ (3 * β) * max 1 (8 * 2 ^ m / 2 ^ k)

theorem habW3_nonneg (β : ℝ) (k m : ℕ) : 0 ≤ habW3 β k m := by
  unfold habW3; positivity

theorem max_mul_min_le {x : ℝ} (hx : 0 < x) : max 1 (8 * x) * min 1 x⁻¹ ≤ 8 := by
  rcases le_total x 1 with h | h
  · calc max 1 (8 * x) * min 1 x⁻¹ ≤ 8 * 1 := by
          gcongr
          · exact max_le (by norm_num) (by linarith)
          · exact min_le_left _ _
      _ = 8 := mul_one _
  · rw [max_eq_right (by linarith), min_eq_right (inv_le_one_of_one_le₀ h)]
    rw [mul_assoc, mul_inv_cancel₀ hx.ne', mul_one]

/-- `c³ · min(1, 8ν/λ) ≤ 8 · 2^{-3βk'}`: the weight exactly pays for the Lemma 5.1 gain. -/
theorem habW3_mul_min_le {τ : ℝ} (hτ : 0 < τ) (β : ℝ) (k m : ℕ) :
    habW3 β k m * min 1 (8 * (habLev τ m / habLam τ k)) ≤ 8 * ((1 / 2 : ℝ) ^ k) ^ (3 * β) := by
  have hx : (0 : ℝ) < 2 ^ m / 2 ^ k := by positivity
  have e1 : 8 * (habLev τ m / habLam τ k) = (2 ^ m / 2 ^ k)⁻¹ := by
    rw [habLev_div_habLam hτ]; field_simp
  have e2 : (8 : ℝ) * 2 ^ m / 2 ^ k = 8 * (2 ^ m / 2 ^ k) := by ring
  rw [habW3, e1, e2, mul_assoc]
  have := max_mul_min_le hx
  have h0 : (0 : ℝ) ≤ ((1 / 2 : ℝ) ^ k) ^ (3 * β) := by positivity
  nlinarith

/-- A sequence bounded by `B` and supported where `r < 2^k < 8 r` sums to at most `3 B`. -/
theorem tsum_le_three_of_window {a : ℕ → ℝ≥0∞} {B : ℝ≥0∞} (ha : ∀ k, a k ≤ B) {r : ℝ}
    (hw : ∀ k, a k ≠ 0 → r < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 8 * r) : ∑' k, a k ≤ 3 * B := by
  classical
  by_cases h : ∃ k, a k ≠ 0
  · set k0 := Nat.find h
    have hz : ∀ k ∉ ({k0, k0 + 1, k0 + 2} : Finset ℕ), a k = 0 := by
      intro k hk
      by_contra hne
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rcases lt_or_gt_of_ne hk.1 with hlt | hgt
      · exact Nat.find_min h hlt hne
      · have hk3 : k0 + 3 ≤ k := by omega
        have h0 := (hw k0 (Nat.find_spec h)).1
        have h1 := (hw k hne).2
        have : (2 : ℝ) ^ (k0 + 3) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk3
        rw [pow_add] at this
        linarith
    rw [tsum_eq_sum hz]
    calc ∑ k ∈ ({k0, k0 + 1, k0 + 2} : Finset ℕ), a k
        ≤ ∑ _k ∈ ({k0, k0 + 1, k0 + 2} : Finset ℕ), B :=
          Finset.sum_le_sum fun k _ => ha k
      _ ≤ 3 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.card_le_three)
  · push Not at h
    simp [h]

/-! ### The index, the kernel family and the weighted measure -/

/-- The line-scale window `m ≤ N k = 4 (k+1)` kept in block `k` (`ν ≥ τ 2^{-4k-7} ~ τ^{-3}`). -/
def habWin (k : ℕ) : ℕ := 4 * (k + 1)

/-- The index `((k, k', m), (τ, U))`: block, Littlewood–Paley scale, line scale, `τ`, rotation. -/
abbrev HabIdx : Type := (ℕ × ℕ × ℕ) × (ℝ × Rot)

/-- The kernel family; `max τ 1` only matters off the blocks (weight `0` there). -/
def habKFam (F : HabFrame) (j : Fin 3) (i : HabIdx) : R3 → ℂ :=
  habTKer (max i.2.1 1) (F.map (rotU i.2.2)) i.1.2.1 i.1.2.2 j

/-- The weight of Haberman's (23). -/
def habWt (β : ℝ) (i : HabIdx) : ℝ≥0∞ :=
  ((i.1.1 : ℝ≥0∞) + 1)⁻¹ * (ENNReal.ofReal (2 ^ i.1.1))⁻¹ *
    (Icc ((2 : ℝ) ^ i.1.1) (2 * 2 ^ i.1.1)).indicator 1 i.2.1 *
    (if i.1.2.2 ≤ habWin i.1.1 then ENNReal.ofReal (habW3 β i.1.2.1 i.1.2.2) else 0)

/-- The measure of Haberman's (23) on the index. -/
def habRho23 (β : ℝ) : Measure HabIdx :=
  ((Measure.count : Measure (ℕ × ℕ × ℕ)).prod ((volume : Measure ℝ).prod rotRho)).withDensity
    (habWt β)

theorem measurable_habWt (β : ℝ) : Measurable (habWt β) := by
  refine measurable_from_prod_countable_right fun d => ?_
  unfold habWt
  simp only
  refine Measurable.mul (measurable_const.mul ?_) measurable_const
  exact (measurable_const.indicator measurableSet_Icc).comp measurable_fst

theorem habWt_ne_top (β : ℝ) (i : HabIdx) : habWt β i ≠ ⊤ := by
  unfold habWt
  refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ?_ ?_) ?_) ?_
  · exact ENNReal.inv_ne_top.2 (by simp)
  · exact ENNReal.inv_ne_top.2 (by simp)
  · by_cases h : i.2.1 ∈ Icc ((2 : ℝ) ^ i.1.1) (2 * 2 ^ i.1.1) <;> simp [h]
  · split_ifs <;> simp

instance (β : ℝ) : SigmaFinite (habRho23 β) :=
  SigmaFinite.withDensity_of_ne_top' (habWt_ne_top β)

theorem continuous_habLKer_joint (j : Fin 3) :
    Continuous fun p : ℝ × R3 => habLKer p.1 j p.2 := by
  unfold habLKer
  have := (habG j).continuous
  fun_prop

theorem continuous_habDKer_joint (j : Fin 3) :
    Continuous fun p : ℝ × R3 => habDKer p.1 j p.2 := by
  unfold habDKer
  have h1 := continuous_habLKer_joint j
  have h2 : Continuous fun p : ℝ × R3 => habLKer (p.1 / 2) j p.2 :=
    h1.comp (by fun_prop : Continuous fun p : ℝ × R3 => (p.1 / 2, p.2))
  fun_prop

theorem measurable_habKFam (F : HabFrame) (j : Fin 3) :
    Measurable (Function.uncurry (habKFam F j)) := by
  set g : (ℕ × ℕ × ℕ) × ((ℝ × Rot) × R3) → ℂ := fun q =>
    habKFam F j (q.1, q.2.1) q.2.2
  have hg : Measurable g := by
    refine measurable_from_prod_countable_right fun d => ?_
    have hc : Continuous (fun q : ((ℝ × Rot) × R3) × ℝ => habH q.2 *
        habDKer (habLam (max q.1.1.1 1) d.2.1) j
          (q.1.2 - q.2 • ((habLev (max q.1.1.1 1) d.2.2)⁻¹ • (q.1.1.2 : R3 →L[ℝ] R3) F.e1))) := by
      have h1 := habH.continuous
      have h3 : Continuous fun q : ((ℝ × Rot) × R3) × ℝ => (q.1.1.2 : R3 →L[ℝ] R3) F.e1 :=
        (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_fst.comp continuous_fst))).clm_apply continuous_const
      have hm : Continuous fun q : ((ℝ × Rot) × R3) × ℝ => max q.1.1.1 1 := by fun_prop
      have hlam : Continuous fun q : ((ℝ × Rot) × R3) × ℝ => habLam (max q.1.1.1 1) d.2.1 := by
        unfold habLam; fun_prop
      have hlev : Continuous fun q : ((ℝ × Rot) × R3) × ℝ =>
          (habLev (max q.1.1.1 1) d.2.2)⁻¹ := by
        unfold habLev
        refine Continuous.inv₀ (by fun_prop) fun q => ?_
        have : (0 : ℝ) < max q.1.1.1 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
        positivity
      have h2 := (continuous_habDKer_joint j).comp (hlam.prodMk
        (by fun_prop : Continuous fun q : ((ℝ × Rot) × R3) × ℝ =>
          q.1.2 - q.2 • ((habLev (max q.1.1.1 1) d.2.2)⁻¹ • (q.1.1.2 : R3 →L[ℝ] R3) F.e1)))
      exact h1.comp continuous_snd |>.mul h2
    exact (hc.measurable.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have e : Function.uncurry (habKFam F j) = g ∘ (MeasurableEquiv.prodAssoc) := by
    funext q; rfl
  rw [e]
  exact hg.comp MeasurableEquiv.prodAssoc.measurable

/-! ### The averaged `L²` end of (23) -/

/-- The geometric factor `∑_{k'} 2^{-3βk'}`. -/
def habGeom (β : ℝ) : ℝ≥0∞ := ∑' k : ℕ, ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ (3 * β))

theorem habGeom_ne_top {β : ℝ} (hβ : 0 < β) : habGeom β ≠ ⊤ := by
  have hr0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (3 * β) := by positivity
  have hr1 : (1 / 2 : ℝ) ^ (3 * β) < 1 :=
    Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  have e : ∀ k : ℕ, ((1 / 2 : ℝ) ^ k) ^ (3 * β) = ((1 / 2 : ℝ) ^ (3 * β)) ^ k := fun k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  unfold habGeom
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => pow_nonneg hr0 k)
    (summable_geometric_of_lt_one hr0 hr1)]
  exact ENNReal.ofReal_ne_top

/-- The orthogonality constant of (23). -/
def habOrthC (β : ℝ) : ℝ≥0∞ := 15 * ENNReal.ofReal (8 * (36 * π ^ 2)) * habGeom β

theorem habOrthC_ne_top {β : ℝ} (hβ : 0 < β) : habOrthC β ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top) (habGeom_ne_top hβ)

/-- The rotation-averaged multiplier at one `τ` of block `k`, with the annulus condition made
`τ`-free. -/
theorem lintegral_rot_fourier_habTKer_block_le {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k k' m : ℕ)
    (j : Fin 3) (ξ : R3) (hτk : τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)) :
    ∫⁻ U, ‖𝓕 (habTKer τ (F.map (rotU U)) k' m j) ξ‖ₑ ^ 2 ∂rotRho ≤
      ENNReal.ofReal (36 * π ^ 2 * min 1 (8 * (habLev τ m / habLam τ k'))) *
      (if ‖ξ‖ * 2 ^ k' / 4 < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 8 * (‖ξ‖ * 2 ^ k' / 4) then 1 else 0) := by
  by_cases hw : ‖ξ‖ * 2 ^ k' / 4 < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 8 * (‖ξ‖ * 2 ^ k' / 4)
  · simp only [hw, and_self, ↓reduceIte, mul_one]
    rw [← mul_div_assoc]
    exact lintegral_rot_fourier_habTKer_le hτ F k' m j ξ
  · simp only [hw, ↓reduceIte, mul_zero, nonpos_iff_eq_zero]
    refine lintegral_rot_fourier_habTKer_eq_zero hτ F k' m j fun h => hw ?_
    obtain ⟨h1, h2⟩ := h
    have hp : (0 : ℝ) < 2 ^ k' := by positivity
    unfold habLam at h1 h2
    rw [div_div, div_lt_iff₀ (by positivity)] at h1
    rw [mul_div_assoc', lt_div_iff₀ hp] at h2
    constructor
    · rw [div_lt_iff₀ (by norm_num)]; nlinarith [hτk.2]
    · nlinarith [hτk.1]

theorem tsum_ite_le_succ (N : ℕ) : ∑' m : ℕ, (if m ≤ N then (1 : ℝ≥0∞) else 0) ≤ N + 1 := by
  rw [tsum_eq_sum (s := Finset.range (N + 1)) fun m hm => by
    simp only [Finset.mem_range, not_lt] at hm; simp [show ¬ m ≤ N by omega]]
  calc ∑ m ∈ Finset.range (N + 1), (if m ≤ N then (1 : ℝ≥0∞) else 0)
      ≤ ∑ _m ∈ Finset.range (N + 1), (1 : ℝ≥0∞) := Finset.sum_le_sum fun m _ => by
        split_ifs <;> simp
    _ = N + 1 := by simp

theorem inv_mul_habWin_le (k : ℕ) : ((k : ℝ≥0∞) + 1)⁻¹ * ((habWin k : ℝ≥0∞) + 1) ≤ 5 := by
  have h : ((habWin k : ℝ≥0∞) + 1) ≤ 5 * ((k : ℝ≥0∞) + 1) := by
    unfold habWin; push_cast
    calc 4 * ((k : ℝ≥0∞) + 1) + 1 ≤ 4 * ((k : ℝ≥0∞) + 1) + ((k : ℝ≥0∞) + 1) := by
          gcongr; exact le_add_self
      _ = 5 * ((k : ℝ≥0∞) + 1) := by ring
  have hk0 : ((k : ℝ≥0∞) + 1) ≠ 0 := by simp
  have hkt : ((k : ℝ≥0∞) + 1) ≠ ⊤ := by simp
  calc ((k : ℝ≥0∞) + 1)⁻¹ * ((habWin k : ℝ≥0∞) + 1) ≤ ((k : ℝ≥0∞) + 1)⁻¹ * (5 * ((k : ℝ≥0∞) + 1)) :=
        mul_le_mul' le_rfl h
    _ = 5 := by rw [mul_comm 5, ← mul_assoc, ENNReal.inv_mul_cancel hk0 hkt, one_mul]

/-- **The averaged `L²` end of (23)**: uniformly in `ξ`, the `habRho23`-average of `|𝓕 K_i(ξ)|²` is
bounded. Only `O(1)` blocks `k` meet the annulus `λ ~ ‖ξ‖` for each `k'`
(`tsum_le_three_of_window`), the window has `≤ 5 (k+1)` line scales (paid by `(k+1)⁻¹`), and the
Lemma 4.2 weight pays exactly for the Lemma 5.1 gain (`habW3_mul_min_le`). -/
theorem lintegral_habRho23_fourier_le (β : ℝ) (F : HabFrame) (j : Fin 3) (ξ : R3) :
    ∫⁻ i, ‖𝓕 (habKFam F j i) ξ‖ₑ ^ 2 ∂habRho23 β ≤ habOrthC β := by
  set G : HabIdx → ℝ≥0∞ := fun i => ‖𝓕 (habKFam F j i) ξ‖ₑ ^ 2
  have hG : Measurable G :=
    ((measurable_fourier_param (measurable_habKFam F j)).comp
      (measurable_id.prodMk measurable_const)).eNorm.pow_const 2
  set A : ℕ → ℝ≥0∞ := fun k' => ENNReal.ofReal (8 * (36 * π ^ 2)) *
    ENNReal.ofReal (((1 / 2 : ℝ) ^ k') ^ (3 * β))
  set win : ℕ → ℕ → ℝ≥0∞ := fun k k' =>
    if ‖ξ‖ * 2 ^ k' / 4 < (2 : ℝ) ^ k ∧ (2 : ℝ) ^ k < 8 * (‖ξ‖ * 2 ^ k' / 4) then 1 else 0
  set g : ℕ × ℕ × ℕ → ℝ≥0∞ := fun d =>
    ((d.1 : ℝ≥0∞) + 1)⁻¹ * (if d.2.2 ≤ habWin d.1 then 1 else 0) * A d.2.1 * win d.1 d.2.1
  -- one block term
  have hterm : ∀ d : ℕ × ℕ × ℕ,
      ∫⁻ q, habWt β (d, q) * G (d, q) ∂((volume : Measure ℝ).prod rotRho) ≤ g d := by
    rintro ⟨k, k', m⟩
    have hmq : Measurable fun q : ℝ × Rot => habWt β ((k, k', m), q) * G ((k, k', m), q) :=
      ((measurable_habWt β).mul hG).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hmq.aemeasurable]
    set c : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹ * (ENNReal.ofReal (2 ^ k))⁻¹ *
      (if m ≤ habWin k then ENNReal.ofReal (habW3 β k' m) else 0)
    set B : ℝ≥0∞ := ENNReal.ofReal (36 * π ^ 2 * min 1 (2 ^ k' / 2 ^ m)) * win k k'
    have hτ : ∀ τ : ℝ, ∫⁻ U, habWt β ((k, k', m), (τ, U)) * G ((k, k', m), (τ, U)) ∂rotRho ≤
        (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator (fun _ => c * B) τ := by
      intro τ
      by_cases hτk : τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)
      · rw [indicator_of_mem hτk]
        have hτ1 : 1 ≤ τ := le_trans (one_le_pow₀ (by norm_num)) hτk.1
        have hτ0 : 0 < τ := by linarith
        have hW : ∀ U : Rot, habWt β ((k, k', m), (τ, U)) = c := fun U => by
          simp only [habWt, c, indicator_of_mem hτk, Pi.one_apply, mul_one]
        simp_rw [hW]
        rw [lintegral_const_mul c (f := fun U : Rot => G ((k, k', m), (τ, U)))
          (hG.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))]
        refine mul_le_mul' le_rfl ?_
        have hK : ∀ U : Rot, G ((k, k', m), (τ, U)) =
            ‖𝓕 (habTKer τ (F.map (rotU U)) k' m j) ξ‖ₑ ^ 2 := fun U => by
          simp only [G, habKFam, max_eq_left hτ1]
        simp_rw [hK]
        have := lintegral_rot_fourier_habTKer_block_le hτ0 F k k' m j ξ hτk
        have e : 8 * (habLev τ m / habLam τ k') = 2 ^ k' / 2 ^ m := by
          rw [habLev_div_habLam hτ0]; field_simp
        rwa [e] at this
      · rw [indicator_of_notMem hτk]
        refine le_of_eq ?_
        simp [habWt, indicator_of_notMem hτk]
    calc ∫⁻ τ, ∫⁻ U, habWt β ((k, k', m), (τ, U)) * G ((k, k', m), (τ, U)) ∂rotRho
        ≤ ∫⁻ τ, (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator (fun _ => c * B) τ := lintegral_mono hτ
      _ = c * B * ENNReal.ofReal (2 ^ k) := by
          rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc,
            show (2 : ℝ) * 2 ^ k - 2 ^ k = 2 ^ k by ring]
      _ ≤ g (k, k', m) := by
          simp only [g, c, B]
          have h2 : (ENNReal.ofReal (2 ^ k))⁻¹ * ENNReal.ofReal (2 ^ k) = 1 :=
            ENNReal.inv_mul_cancel (by simp) ENNReal.ofReal_ne_top
          by_cases hm : m ≤ habWin k
          · simp only [hm, ↓reduceIte, mul_one]
            calc ((k : ℝ≥0∞) + 1)⁻¹ * (ENNReal.ofReal (2 ^ k))⁻¹ * ENNReal.ofReal (habW3 β k' m) *
                  (ENNReal.ofReal (36 * π ^ 2 * min 1 (2 ^ k' / 2 ^ m)) * win k k') *
                  ENNReal.ofReal (2 ^ k)
                = ((k : ℝ≥0∞) + 1)⁻¹ * (ENNReal.ofReal (habW3 β k' m) *
                    ENNReal.ofReal (36 * π ^ 2 * min 1 (2 ^ k' / 2 ^ m))) * win k k' *
                    ((ENNReal.ofReal (2 ^ k))⁻¹ * ENNReal.ofReal (2 ^ k)) := by ring
              _ ≤ ((k : ℝ≥0∞) + 1)⁻¹ * A k' * win k k' * 1 := by
                  rw [h2]
                  gcongr
                  rw [← ENNReal.ofReal_mul (habW3_nonneg β k' m)]
                  simp only [A]
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  refine ENNReal.ofReal_le_ofReal ?_
                  have h8 := habW3_mul_min_le one_pos β k' m
                  rw [habLev_div_habLam one_pos] at h8
                  have e : 8 * ((2 : ℝ) ^ k' / (8 * 2 ^ m)) = 2 ^ k' / 2 ^ m := by field_simp
                  rw [e] at h8
                  nlinarith [Real.pi_pos, habW3_nonneg β k' m, min_le_left (1 : ℝ) (2 ^ k' / 2 ^ m)]
              _ = _ := by ring
          · simp [hm]
  -- sum over the blocks
  rw [habRho23, lintegral_withDensity_eq_lintegral_mul _ (measurable_habWt β) hG]
  rw [lintegral_prod _ ((measurable_habWt β).mul hG).aemeasurable, lintegral_count]
  calc ∑' d, ∫⁻ q, (habWt β * G) (d, q) ∂((volume : Measure ℝ).prod rotRho)
      ≤ ∑' d, g d := tsum_le_tsum fun d => hterm d
    _ = ∑' k, ∑' k', ∑' m, g (k, k', m) := by
        rw [tsum_prod']; congr 1; funext k; exact tsum_prod'
    _ = ∑' k', ∑' k, ∑' m, g (k, k', m) := tsum_comm
    _ ≤ ∑' k', 3 * (5 * A k') := by
        refine tsum_le_tsum fun k' => ?_
        refine tsum_le_three_of_window (r := ‖ξ‖ * 2 ^ k' / 4) (fun k => ?_) (fun k hk => ?_)
        · simp only [g]
          rw [show (fun m : ℕ => ((k : ℝ≥0∞) + 1)⁻¹ * (if m ≤ habWin k then 1 else 0) * A k' *
              win k k') = fun m => (((k : ℝ≥0∞) + 1)⁻¹ * (A k' * win k k')) *
              (if m ≤ habWin k then 1 else 0) from funext fun m => by ring, ENNReal.tsum_mul_left]
          calc ((k : ℝ≥0∞) + 1)⁻¹ * (A k' * win k k') *
                ∑' m : ℕ, (if m ≤ habWin k then (1 : ℝ≥0∞) else 0)
              ≤ ((k : ℝ≥0∞) + 1)⁻¹ * (A k' * 1) * ((habWin k : ℝ≥0∞) + 1) := by
                gcongr
                · simp only [win]; split_ifs <;> simp
                · exact tsum_ite_le_succ _
            _ = ((k : ℝ≥0∞) + 1)⁻¹ * ((habWin k : ℝ≥0∞) + 1) * A k' := by ring
            _ ≤ 5 * A k' := mul_le_mul' (inv_mul_habWin_le k) le_rfl
        · by_contra hw
          apply hk
          have : win k k' = 0 := by simp only [win, hw, ↓reduceIte]
          simp [g, this]
    _ = habOrthC β := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, habOrthC, habGeom]
        simp only [A]
        rw [ENNReal.tsum_mul_left]; ring

/-! ### Haberman's (23), summed form -/

/-- The constant of `habLemma51_sum`. -/
def habSumConst (β : ℝ) : ℝ≥0∞ := 27 * habOrthC β * (2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ)

theorem habSumConst_ne_top {β : ℝ} (hβ : 0 < β) : habSumConst β ≠ ⊤ :=
  ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) (habOrthC_ne_top hβ))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) habGL1_ne_top) lintegral_habH_ne_top)

/-- The block weight `(k+1)⁻¹ 2^{-k} c(k',m)³ 1_{m ≤ N k}`. -/
def habBlockWt (β : ℝ) (k k' m : ℕ) : ℝ≥0∞ :=
  ((k : ℝ≥0∞) + 1)⁻¹ * (ENNReal.ofReal (2 ^ k))⁻¹ *
    (if m ≤ habWin k then ENNReal.ofReal (habW3 β k' m) else 0)

theorem habWt_eq (β : ℝ) (k k' m : ℕ) (q : ℝ × Rot) :
    habWt β ((k, k', m), q) =
      (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator (fun _ => habBlockWt β k k' m) q.1 := by
  by_cases h : q.1 ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)
  · simp only [habWt, habBlockWt, indicator_of_mem h, Pi.one_apply, mul_one]
  · simp [habWt, indicator_of_notMem h]

/-- **Haberman's (23), convolution form** (the a.e.-equal `habConv` version of `habT`, measurable
in all parameters). -/
theorem habLemma51_sumH {β : ℝ} (hβ : 0 < β) (F : HabFrame) (j : Fin 3) {f : R3 → ℂ}
    (hf : Measurable f) (hf3 : ∫⁻ x, ‖f x‖ₑ ^ 3 ≠ ⊤) :
    ∑' k : ℕ, ∑' k' : ℕ, ∑' m : ℕ, habBlockWt β k k' m *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U,
        ∫⁻ x, ‖habConv (habKFam F j ((k, k', m), (τ, U))) f x‖ₑ ^ 3 ∂volume ∂rotRho ≤
      habSumConst β * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  have hfr : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ≠ ⊤ := by
    have e : ∀ x, ‖f x‖ₑ ^ (3 : ℝ) = ‖f x‖ₑ ^ (3 : ℕ) := fun x => by
      exact_mod_cast ENNReal.rpow_natCast _ 3
    simp_rw [e]; exact hf3
  have hf3' : MemLp f 3 := by
    refine memLp_iff.2 ?_
    rw [eLpNorm_three_eq hf.aestronglyMeasurable]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf3
  set K := habKFam F j
  set H : HabIdx → ℝ≥0∞ := fun i => ∫⁻ x, ‖habConv (K i) f x‖ₑ ^ 3 ∂volume with hHdef
  have hH : Measurable H :=
    ((stronglyMeasurable_habConv_param (measurable_habKFam F j) hf).measurable.eNorm.pow_const
      3).lintegral_prod_right'
  have hpos : ∀ i : HabIdx, 0 < max i.2.1 1 := fun i => lt_of_lt_of_le one_pos (le_max_right _ _)
  -- the interpolation
  set M₂ : ℝ≥0∞ := habOrthC β ^ (1 / 2 : ℝ)
  have hM₂ : M₂ ^ 2 = habOrthC β := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have key := lintegral_habConv_three_le (ρ := habRho23 β) (K := K) (measurable_habKFam F j)
    (fun i => integrable_habTKer (hpos i) _ _ _ j) (fun i => memLp_two_habTKer (hpos i) _ _ _ j)
    (M₂ := M₂) (Minf := 2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (habOrthC_ne_top hβ))
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) habGL1_ne_top) lintegral_habH_ne_top)
    (fun ξ => by rw [hM₂]; exact lintegral_habRho23_fourier_le β F j ξ)
    (fun i => by
      change eLpNorm (habTKer _ _ _ _ j) 1 volume ≤ _
      rw [eLpNorm_one_eq_lintegral_eNorm
        (stronglyMeasurable_habTKer _ _ _ _ j).aestronglyMeasurable]
      refine (lintegral_habTKer_le (hpos i) _ _ _ j).trans ?_
      gcongr; exact eLpNorm_habG_le_habGL1 j) hf3'
  rw [hM₂] at key
  -- unfold the left side of `key`
  have hL : ∫⁻ i, H i ∂habRho23 β = ∑' k : ℕ, ∑' k' : ℕ, ∑' m : ℕ, habBlockWt β k k' m *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, H ((k, k', m), (τ, U)) ∂rotRho := by
    rw [habRho23, lintegral_withDensity_eq_lintegral_mul _ (measurable_habWt β) hH,
      lintegral_prod _ ((measurable_habWt β).mul hH).aemeasurable, lintegral_count, tsum_prod']
    congr 1; funext k; rw [tsum_prod']; congr 1; funext k'; congr 1; funext m
    have hm : Measurable fun q : ℝ × Rot => H ((k, k', m), q) :=
      hH.comp (measurable_const.prodMk measurable_id)
    simp only [Pi.mul_apply, habWt_eq]
    rw [lintegral_prod (f := fun y : ℝ × Rot => (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator
      (fun _ => habBlockWt β k k' m) y.1 * H ((k, k', m), y))
      ((((measurable_const.indicator measurableSet_Icc).comp measurable_fst).mul hm).aemeasurable)]
    have e : ∀ τ : ℝ, ∫⁻ U, (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator
        (fun _ => habBlockWt β k k' m) τ * H ((k, k', m), (τ, U)) ∂rotRho =
        (Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)).indicator
          (fun τ => habBlockWt β k k' m * ∫⁻ U, H ((k, k', m), (τ, U)) ∂rotRho) τ := by
      intro τ
      by_cases h : τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k)
      · rw [indicator_of_mem h, indicator_of_mem h]
        exact lintegral_const_mul _ (f := fun U : Rot => H ((k, k', m), (τ, U)))
          (hm.comp (measurable_const.prodMk measurable_id))
      · simp [indicator_of_notMem h]
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Icc,
      lintegral_const_mul _ (hm.lintegral_prod_right' (ν := rotRho))]
  rw [← hL]
  calc ∫⁻ i, H i ∂habRho23 β ≤ _ := key
    _ = habSumConst β * ∫⁻ x, ‖f x‖ₑ ^ 3 := by rw [habSumConst]

/-- **Haberman's (23) for the operators of Lemma 4.2, summed over all dyadic blocks.** For
`f ∈ L³` and `β > 0`:
`∑_k ∑_{k'} ∑_m (k+1)⁻¹ 2^{-k} c(k',m)³ 1_{m ≤ N k} ∫_{2^k}^{2^{k+1}} ∫ρ ‖habT τ (U F) k' m j f‖₃³
  ≤ C_β ‖f‖₃³`. -/
theorem habLemma51_sum {β : ℝ} (hβ : 0 < β) (F : HabFrame) (j : Fin 3) {f : R3 → ℂ}
    (hf : Measurable f) (hf3 : ∫⁻ x, ‖f x‖ₑ ^ 3 ≠ ⊤) :
    ∑' k : ℕ, ∑' k' : ℕ, ∑' m : ℕ, habBlockWt β k k' m *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U,
        ∫⁻ x, ‖habT τ (F.map (rotU U)) k' m j f x‖ₑ ^ 3 ∂volume ∂rotRho ≤
      habSumConst β * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  have hfr : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ≠ ⊤ := by
    have e : ∀ x, ‖f x‖ₑ ^ (3 : ℝ) = ‖f x‖ₑ ^ (3 : ℕ) := fun x => by
      exact_mod_cast ENNReal.rpow_natCast _ 3
    simp_rw [e]; exact hf3
  refine le_trans (le_of_eq ?_) (habLemma51_sumH hβ F j hf hf3)
  congr 1; funext k; congr 1; funext k'; congr 1; funext m; congr 1
  refine setLIntegral_congr_fun measurableSet_Icc fun τ hτ => lintegral_congr fun U => ?_
  have hτ1 : 1 ≤ τ := le_trans (one_le_pow₀ (by norm_num)) hτ.1
  have hτ0 : 0 < τ := by linarith
  simp only [habKFam, max_eq_left hτ1]
  exact lintegral_congr_ae ((habT_ae_eq_habConv hτ0 (F.map (rotU U)) k' m j hf (by norm_num)
    hfr).mono fun x hx => by simp only; rw [hx])

/-! ### The rotation-dependent part `A` of (22) and its (23) -/

/-- **Lemma 4.2's weight** `(λ/τ)^β max(1, (λ/ν)^{1/3})` in `τ`-free form (`habW_eq`). -/
def habW (β : ℝ) (k m : ℕ) : ℝ :=
  ((1 / 2 : ℝ) ^ k) ^ β * max 1 ((8 * 2 ^ m / 2 ^ k) ^ (1 / 3 : ℝ))

theorem habW_nonneg (β : ℝ) (k m : ℕ) : 0 ≤ habW β k m := by
  unfold habW; positivity

theorem habW_eq {τ : ℝ} (hτ : 0 < τ) (β : ℝ) (k m : ℕ) :
    habW β k m = (habLam τ k / τ) ^ β * max 1 ((habLam τ k / habLev τ m) ^ (1 / 3 : ℝ)) := by
  have e1 : habLam τ k / τ = (1 / 2 : ℝ) ^ k := by
    unfold habLam; rw [one_div_pow]; field_simp
  have e2 : habLam τ k / habLev τ m = 8 * 2 ^ m / 2 ^ k := by
    unfold habLam habLev; field_simp
  rw [habW, e1, e2]

theorem habW_rpow_three (β : ℝ) (k m : ℕ) : habW β k m ^ (3 : ℝ) = habW3 β k m := by
  have hx : (0 : ℝ) ≤ 8 * 2 ^ m / 2 ^ k := by positivity
  have hy : ((8 * 2 ^ m / 2 ^ k : ℝ) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) = 8 * 2 ^ m / 2 ^ k := by
    rw [← Real.rpow_mul hx]; norm_num
  have hmax : (max 1 ((8 * 2 ^ m / 2 ^ k : ℝ) ^ (1 / 3 : ℝ))) ^ (3 : ℝ) =
      max 1 (8 * 2 ^ m / 2 ^ k) := by
    rcases le_total 1 ((8 * 2 ^ m / 2 ^ k : ℝ) ^ (1 / 3 : ℝ)) with h | h
    · rw [max_eq_right h, hy, max_eq_right]
      rw [← hy]; exact Real.one_le_rpow h (by norm_num)
    · rw [max_eq_left h, Real.one_rpow, max_eq_left]
      rw [← hy]
      exact Real.rpow_le_one (by positivity) h (by norm_num)
  rw [habW, Real.mul_rpow (by positivity) (by positivity), hmax, ← Real.rpow_mul (by positivity),
    habW3, mul_comm β 3]

/-- **The rotation-dependent part `A_k(τ, U)` of Haberman's (22)**: the supremum, over the
Littlewood–Paley scales `k'`, the line scales `m ≤ N k` of block `k` and the coordinates `j`, of
Lemma 4.2's weighted `‖habT τ (U F) k' m j a_j‖₃` (`max τ 1 = τ` on the blocks). -/
def habA (β : ℝ) (F : HabFrame) (a : R3 → R3) (k : ℕ) (τ : ℝ) (U : Rot) : ℝ≥0∞ :=
  ⨆ (k' : ℕ) (m : ℕ) (j : Fin 3),
    (if m ≤ habWin k then ENNReal.ofReal (habW β k' m) else 0) *
      eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j (fun x => ((a x j : ℝ) : ℂ))) 3 volume

theorem lintegral_coord_le {a : R3 → R3} (j : Fin 3) :
    ∫⁻ x, ‖((a x j : ℝ) : ℂ)‖ₑ ^ 3 ≤ ∫⁻ x, ‖a x‖ₑ ^ 3 := by
  refine lintegral_mono fun x => pow_le_pow_left₀ bot_le ?_ 3
  rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (a x) j)

theorem lintegral_norm_three_ne_top {a : R3 → R3} (ha : Measurable a)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) :
    ∫⁻ x, ‖a x‖ₑ ^ 3 ≠ ⊤ := by
  have h := ha3
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)] at h
  rotate_left
  · exact ha.aestronglyMeasurable
  have e : ∀ x, ‖a x‖ₑ ^ (ENNReal.toReal 3) = ‖a x‖ₑ ^ (3 : ℕ) := fun x => by
    rw [show ENNReal.toReal 3 = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  simp_rw [e] at h
  intro h'
  rw [h', ENNReal.top_rpow_of_pos (by norm_num)] at h
  exact h rfl

/-- `‖habT‖₃³` as the cubed `L³` norm of a convolution with a kernel of the family `habKFam`. -/
theorem eLpNorm_habT_rpow_eq (F : HabFrame) (j : Fin 3) (k k' m : ℕ) (τ : ℝ) (U : Rot)
    {f : R3 → ℂ} (hf : Measurable f) (hfr : ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) ≠ ⊤) :
    eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j f) 3 volume ^ (3 : ℝ) =
      ∫⁻ x, ‖habConv (habKFam F j ((k, k', m), (τ, U))) f x‖ₑ ^ 3 := by
  have hτ0 : 0 < max τ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hm : AEStronglyMeasurable (habT (max τ 1) (F.map (rotU U)) k' m j f) volume :=
    aestronglyMeasurable_habTrans (integrable_habOpKer (integrable_habDKer
      (habLam_pos hτ0 k') j) habH.integrable).1 (measurable_habOpShift _) hf
  rw [eLpNorm_three_eq hm, ← ENNReal.rpow_mul]; norm_num
  exact lintegral_congr_ae ((habT_ae_eq_habConv hτ0 (F.map (rotU U)) k' m j hf
    (by norm_num) hfr).mono fun x hx => by simp only; rw [hx]; rfl)

/-- `A_k` is jointly measurable in `(τ, U)`, as `HabThm53`-type assemblies require. -/
theorem measurable_habA (β : ℝ) (F : HabFrame) {a : R3 → R3} (ha : Measurable a)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (k : ℕ) : Measurable (Function.uncurry (habA β F a k)) := by
  set f : Fin 3 → R3 → ℂ := fun j x => ((a x j : ℝ) : ℂ)
  have hfm : ∀ j, Measurable (f j) := fun j =>
    Complex.measurable_ofReal.comp ((EuclideanSpace.proj j).continuous.measurable.comp ha)
  have hfr : ∀ j, ∫⁻ x, ‖f j x‖ₑ ^ (3 : ℝ) ≠ ⊤ := fun j => by
    have e : ∀ x, ‖f j x‖ₑ ^ (3 : ℝ) = ‖f j x‖ₑ ^ (3 : ℕ) := fun x => by
      exact_mod_cast ENNReal.rpow_natCast _ 3
    simp_rw [e]
    exact ne_top_of_le_ne_top (lintegral_norm_three_ne_top ha ha3) (lintegral_coord_le j)
  have hH : ∀ j, Measurable fun i : HabIdx =>
      ∫⁻ x, ‖habConv (habKFam F j i) (f j) x‖ₑ ^ 3 := fun j =>
    ((stronglyMeasurable_habConv_param (measurable_habKFam F j) (hfm j)).measurable.eNorm.pow_const
      3).lintegral_prod_right'
  change Measurable fun q : ℝ × Rot => habA β F a k q.1 q.2
  refine Measurable.iSup fun k' => Measurable.iSup fun m => Measurable.iSup fun j => ?_
  refine measurable_const.mul ?_
  have e : (fun q : ℝ × Rot => eLpNorm (habT (max q.1 1) (F.map (rotU q.2)) k' m j
      (fun x => ((a x j : ℝ) : ℂ))) 3 volume) = fun q =>
      (∫⁻ x, ‖habConv (habKFam F j ((k, k', m), q)) (f j) x‖ₑ ^ 3) ^ (1 / 3 : ℝ) := by
    funext q
    rw [← eLpNorm_habT_rpow_eq F j k k' m q.1 q.2 (hfm j) (hfr j), ← ENNReal.rpow_mul]
    norm_num; rfl
  rw [e]
  exact ((hH j).comp (measurable_const.prodMk measurable_id)).pow_const _

/-- **Haberman's (23) for `A`**: `∑_k (k+1)⁻¹ 2^{-k} ∫_{2^k}^{2^{k+1}} ∫ρ A_k(τ,U)³ ≤ 3 C_β ‖a‖₃³`.
This is the last clause of `HabThm53T` with `p = 3`. -/
theorem habA_23 {β : ℝ} (hβ : 0 < β) (F : HabFrame) {a : R3 → R3} (ha : Measurable a)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) :
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
      ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F a k τ U ^ (3 : ℝ) ∂rotRho) ≤
      3 * habSumConst β * ∫⁻ x, ‖a x‖ₑ ^ 3 := by
  set f : Fin 3 → R3 → ℂ := fun j x => ((a x j : ℝ) : ℂ)
  have hfm : ∀ j, Measurable (f j) := fun j =>
    Complex.measurable_ofReal.comp ((EuclideanSpace.proj j).continuous.measurable.comp ha)
  have hA3 := lintegral_norm_three_ne_top ha ha3
  have hf3 : ∀ j, ∫⁻ x, ‖f j x‖ₑ ^ 3 ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top hA3 (lintegral_coord_le j)
  have hfr : ∀ j, ∫⁻ x, ‖f j x‖ₑ ^ (3 : ℝ) ≠ ⊤ := fun j => by
    have e : ∀ x, ‖f j x‖ₑ ^ (3 : ℝ) = ‖f j x‖ₑ ^ (3 : ℕ) := fun x => by
      exact_mod_cast ENNReal.rpow_natCast _ 3
    simp_rw [e]; exact hf3 j
  set H : Fin 3 → HabIdx → ℝ≥0∞ := fun j i => ∫⁻ x, ‖habConv (habKFam F j i) (f j) x‖ₑ ^ 3
  have hH : ∀ j, Measurable (H j) := fun j =>
    ((stronglyMeasurable_habConv_param (measurable_habKFam F j) (hfm j)).measurable.eNorm.pow_const
      3).lintegral_prod_right'
  set w3 : ℕ → ℕ → ℕ → ℝ≥0∞ := fun k k' m =>
    if m ≤ habWin k then ENNReal.ofReal (habW3 β k' m) else 0
  -- pointwise: `A³ ≤ ∑_j ∑_{k'} ∑_m w³ H`
  have hpt : ∀ k (τ : ℝ) (U : Rot), habA β F a k τ U ^ (3 : ℝ) ≤
      ∑ j, ∑' k', ∑' m, w3 k k' m * H j ((k, k', m), (τ, U)) := by
    intro k τ U
    set S := ∑ j, ∑' k', ∑' m, w3 k k' m * H j ((k, k', m), (τ, U))
    have hterm : ∀ k' m j, ((if m ≤ habWin k then ENNReal.ofReal (habW β k' m) else 0) *
        eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j (f j)) 3 volume) ^ (3 : ℝ) =
        w3 k k' m * H j ((k, k', m), (τ, U)) := by
      intro k' m j
      have hτ0 : 0 < max τ 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
      have hm : AEStronglyMeasurable (habT (max τ 1) (F.map (rotU U)) k' m j (f j)) volume :=
        aestronglyMeasurable_habTrans (integrable_habOpKer (integrable_habDKer
          (habLam_pos hτ0 k') j) habH.integrable).1 (measurable_habOpShift _) (hfm j)
      have he : eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j (f j)) 3 volume ^ (3 : ℝ) =
          H j ((k, k', m), (τ, U)) := by
        rw [eLpNorm_three_eq hm, ← ENNReal.rpow_mul]; norm_num
        exact lintegral_congr_ae ((habT_ae_eq_habConv hτ0 (F.map (rotU U)) k' m j (hfm j)
          (by norm_num) (hfr j)).mono fun x hx => by simp only; rw [hx]; rfl)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), he]
      simp only [w3]
      split_ifs
      · rw [ENNReal.ofReal_rpow_of_nonneg (habW_nonneg β k' m) (by norm_num), habW_rpow_three]
      · simp
    have hle : habA β F a k τ U ≤ S ^ (1 / 3 : ℝ) := by
      refine iSup_le fun k' => iSup_le fun m => iSup_le fun j => ?_
      have h3 : ((if m ≤ habWin k then ENNReal.ofReal (habW β k' m) else 0) *
          eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j (f j)) 3 volume) ^ (3 : ℝ) ≤ S := by
        rw [hterm]
        calc w3 k k' m * H j ((k, k', m), (τ, U))
            ≤ ∑' m, w3 k k' m * H j ((k, k', m), (τ, U)) :=
              le_tsum (fun m => w3 k k' m * H j ((k, k', m), (τ, U))) m
          _ ≤ ∑' k', ∑' m, w3 k k' m * H j ((k, k', m), (τ, U)) :=
              le_tsum (fun k' => ∑' m, w3 k k' m * H j ((k, k', m), (τ, U))) k'
          _ ≤ S := Finset.single_le_sum (f := fun j => ∑' k', ∑' m,
              w3 k k' m * H j ((k, k', m), (τ, U))) (fun _ _ => bot_le) (Finset.mem_univ j)
      calc _ = (((if m ≤ habWin k then ENNReal.ofReal (habW β k' m) else 0) *
            eLpNorm (habT (max τ 1) (F.map (rotU U)) k' m j (f j)) 3 volume) ^ (3 : ℝ)) ^
              (1 / 3 : ℝ) := by rw [← ENNReal.rpow_mul]; norm_num; rfl
        _ ≤ S ^ (1 / 3 : ℝ) := ENNReal.rpow_le_rpow h3 (by norm_num)
    calc habA β F a k τ U ^ (3 : ℝ) ≤ (S ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
          ENNReal.rpow_le_rpow hle (by norm_num)
      _ = S := by rw [← ENNReal.rpow_mul]; norm_num
  -- integrate the pointwise bound
  have hHm : ∀ j k k' m, Measurable (fun q : ℝ × Rot => H j ((k, k', m), q)) := fun j k k' m =>
    (hH j).comp (measurable_const.prodMk measurable_id)
  have hU : ∀ j k k' m (τ : ℝ), Measurable (fun U : Rot => H j ((k, k', m), (τ, U))) :=
    fun j k k' m τ => (hHm j k k' m).comp (measurable_const.prodMk measurable_id)
  set G : Fin 3 → ℕ → ℕ → ℕ → ℝ → ℝ≥0∞ := fun j k k' m τ =>
    ∫⁻ U, H j ((k, k', m), (τ, U)) ∂rotRho
  have hG : ∀ j k k' m, Measurable (G j k k' m) := fun j k k' m =>
    (hHm j k k' m).lintegral_prod_right'
  have eU : ∀ k (τ : ℝ), ∫⁻ U, ∑ j, ∑' k', ∑' m, w3 k k' m * H j ((k, k', m), (τ, U))
      ∂rotRho = ∑ j, ∑' k', ∑' m, w3 k k' m * G j k k' m τ := by
    intro k τ
    rw [lintegral_finsetSum _ (fun j _ => Measurable.tsum fun k' =>
      Measurable.tsum fun m => (hU j k k' m τ).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_tsum fun k' => (Measurable.tsum fun m =>
      (hU j k k' m τ).const_mul _).aemeasurable]
    congr 1; funext k'
    rw [lintegral_tsum fun m => ((hU j k k' m τ).const_mul _).aemeasurable]
    congr 1; funext m
    exact lintegral_const_mul _ (hU j k k' m τ)
  have eT : ∀ k, ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k),
      ∑ j, ∑' k', ∑' m, w3 k k' m * G j k k' m τ =
      ∑ j, ∑' k', ∑' m, w3 k k' m * ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), G j k k' m τ := by
    intro k
    rw [lintegral_finsetSum _ (fun j _ => Measurable.tsum fun k' =>
      Measurable.tsum fun m => (hG j k k' m).const_mul _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_tsum fun k' => (Measurable.tsum fun m =>
      (hG j k k' m).const_mul _).aemeasurable]
    congr 1; funext k'
    rw [lintegral_tsum fun m => ((hG j k k' m).const_mul _).aemeasurable]
    congr 1; funext m
    exact lintegral_const_mul _ (hG j k k' m)
  calc ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
        ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), ∫⁻ U, habA β F a k τ U ^ (3 : ℝ) ∂rotRho)
      ≤ ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ((ENNReal.ofReal (2 ^ k))⁻¹ *
        ∑ j, ∑' k', ∑' m, w3 k k' m *
          ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), G j k k' m τ) := by
        refine tsum_le_tsum (fun k => ?_)
        gcongr
        rw [← eT k]
        refine lintegral_mono fun τ => ?_
        rw [← eU k τ]
        exact lintegral_mono fun U => hpt k τ U
    _ = ∑ j, ∑' k : ℕ, ∑' k', ∑' m, habBlockWt β k k' m *
          ∫⁻ τ in Icc ((2 : ℝ) ^ k) (2 * 2 ^ k), G j k k' m τ := by
        rw [← Summable.tsum_finsetSum (fun j _ => CompleteLattice.summable)]
        congr 1; funext k
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1; funext k'
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        congr 1; funext m
        simp only [habBlockWt, w3, mul_assoc]
    _ ≤ ∑ j : Fin 3, habSumConst β * ∫⁻ x, ‖a x‖ₑ ^ 3 := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine le_trans (habLemma51_sumH hβ F j (hfm j) (hf3 j)) ?_
        exact mul_le_mul' le_rfl (lintegral_coord_le j)
    _ = 3 * habSumConst β * ∫⁻ x, ‖a x‖ₑ ^ 3 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
        norm_num

/-! ### The small-`ν` tail: compact support gains `ν^{2/3}` -/

/-- Weighted Hölder `(2/3, 1/3)` for a function vanishing off `E`:
`(∫ w g)³ ≤ (∫_E w)² ∫ w g³`. -/
theorem lintegral_mul_cube_le {T : Type*} [MeasurableSpace T] (μ : Measure T) {w g : T → ℝ≥0∞}
    (hw : Measurable w) (hg : Measurable g) {E : Set T} (hE : MeasurableSet E)
    (hgE : ∀ p ∉ E, g p = 0) :
    (∫⁻ p, w p * g p ∂μ) ^ 3 ≤ (∫⁻ p in E, w p ∂μ) ^ 2 * ∫⁻ p, w p * g p ^ 3 ∂μ := by
  set ν := μ.withDensity w
  have e1 : ∫⁻ p, w p * g p ∂μ = ∫⁻ p, (E.indicator (1 : T → ℝ≥0∞) * g) p ∂ν := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw ((measurable_one.indicator hE).mul hg)]
    refine lintegral_congr fun p => ?_
    by_cases hp : p ∈ E
    · simp [hp]
    · simp [hp, hgE p hp]
  have e2 : ∫⁻ p, E.indicator 1 p ^ (3 / 2 : ℝ) ∂ν = ∫⁻ p in E, w p ∂μ := by
    have : (fun p => E.indicator (1 : T → ℝ≥0∞) p ^ (3 / 2 : ℝ)) = E.indicator 1 := by
      funext p; by_cases hp : p ∈ E <;> simp [hp]
    rw [this, lintegral_indicator hE, Pi.one_def, setLIntegral_one, withDensity_apply _ hE]
  have e3 : ∫⁻ p, g p ^ (3 : ℝ) ∂ν = ∫⁻ p, w p * g p ^ 3 ∂μ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hw (hg.pow_const _)]
    refine lintegral_congr fun p => ?_
    simp only [Pi.mul_apply]
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast]
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 3 / 2) (q := 3)
    ⟨by norm_num, by norm_num, by norm_num⟩ (measurable_one.indicator hE).aemeasurable
    hg.aemeasurable
  rw [e2, e3, ← e1] at hH
  calc (∫⁻ p, w p * g p ∂μ) ^ 3
      ≤ ((∫⁻ p in E, w p ∂μ) ^ (1 / (3 / 2 : ℝ)) *
          (∫⁻ p, w p * g p ^ 3 ∂μ) ^ (1 / (3 : ℝ))) ^ 3 := pow_le_pow_left₀ bot_le hH 3
    _ = (∫⁻ p in E, w p ∂μ) ^ 2 * ∫⁻ p, w p * g p ^ 3 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

theorem volume_line_ball_le (y ω : R3) (hω : ω ≠ 0) (R : ℝ) :
    volume {s : ℝ | ‖y - s • ω‖ ≤ R} ≤ ENNReal.ofReal (2 * R / ‖ω‖) := by
  have hn : 0 < ‖ω‖ := norm_pos_iff.2 hω
  set c := inner ℝ y ω / ‖ω‖ ^ 2
  have hsub : {s : ℝ | ‖y - s • ω‖ ≤ R} ⊆ Icc (c - R / ‖ω‖) (c + R / ‖ω‖) := by
    intro s hs
    have h1 : |inner ℝ (y - s • ω) ω| ≤ R * ‖ω‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hs hn.le)
    have h2 : inner ℝ (y - s • ω) ω = (c - s) * ‖ω‖ ^ 2 := by
      rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      simp only [c]; field_simp
    rw [h2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ‖ω‖ ^ 2)] at h1
    have h3 : |c - s| ≤ R / ‖ω‖ := by
      rw [le_div_iff₀ hn]; nlinarith [abs_nonneg (c - s)]
    constructor <;> linarith [abs_le.1 h3]
  calc volume {s : ℝ | ‖y - s • ω‖ ≤ R} ≤ volume (Icc (c - R / ‖ω‖) (c + R / ‖ω‖)) :=
        measure_mono hsub
    _ = ENNReal.ofReal (2 * R / ‖ω‖) := by rw [Real.volume_Icc]; congr 1; ring

theorem norm_habDir {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (m : ℕ) :
    ‖habDir τ F m‖ = (habLev τ m)⁻¹ := by
  have hν : 0 < habLev τ m := by unfold habLev; positivity
  rw [habDir, norm_smul, F.norm_e1, mul_one, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hν)]

/-- **Compact support gains `ν^{2/3}`**: if `f = 0` off the ball of radius `R`, then
`‖T f‖₃³ ≤ (‖κ‖₁ B · 2Rν)² ‖κ‖₁ ‖h‖₁ ‖f‖₃³`, where `B ≥ sup |h|`. -/
theorem lintegral_habT_cube_le_of_support {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (k m : ℕ)
    (j : Fin 3) {f : R3 → ℂ} (hf : Measurable f) {R : ℝ} (hR : ∀ x, R < ‖x‖ → f x = 0)
    {B : ℝ} (hB : ∀ s, ‖habH s‖ ≤ B) :
    ∫⁻ x, ‖habT τ F k m j f x‖ₑ ^ 3 ≤
      ((∫⁻ t, ‖habDKer (habLam τ k) j t‖ₑ) * ENNReal.ofReal B *
        ENNReal.ofReal (2 * R * habLev τ m)) ^ 2 *
      ((∫⁻ t, ‖habDKer (habLam τ k) j t‖ₑ) * ∫⁻ s, ‖habH s‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ 3 := by
  set K := habDKer (habLam τ k) j
  set ω := habDir τ F m
  set L := ∫⁻ t, ‖K t‖ₑ
  set Cst := L * ENNReal.ofReal B * ENNReal.ofReal (2 * R * habLev τ m)
  have hν : 0 < habLev τ m := by unfold habLev; positivity
  have hω : ‖ω‖ = (habLev τ m)⁻¹ := norm_habDir hτ F m
  have hω0 : ω ≠ 0 := norm_pos_iff.1 (by rw [hω]; positivity)
  have hKm : Measurable K := measurable_habDKer (habLam τ k) j
  have hhm : Measurable fun s : ℝ => habH s := habH.continuous.measurable
  set w : R3 × ℝ → ℝ≥0∞ := fun p => ‖K p.1‖ₑ * ‖habH p.2‖ₑ
  have hw : Measurable w := (hKm.comp measurable_fst).eNorm.mul (hhm.comp measurable_snd).eNorm
  have hΦ : Measurable (habOpShift ω) := measurable_habOpShift ω
  -- pointwise
  have hpt : ∀ x, ‖habT τ F k m j f x‖ₑ ^ 3 ≤
      Cst ^ 2 * ∫⁻ p, w p * ‖f (x - habOpShift ω p)‖ₑ ^ 3 ∂(volume.prod volume) := by
    intro x
    set E : Set (R3 × ℝ) := {p | ‖x - habOpShift ω p‖ ≤ R}
    have hE : MeasurableSet E :=
      measurableSet_le ((measurable_const.sub hΦ).norm) measurable_const
    have h1 : ‖habT τ F k m j f x‖ₑ ≤
        ∫⁻ p, w p * ‖f (x - habOpShift ω p)‖ₑ ∂(volume.prod volume) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq (lintegral_congr fun p => ?_))
      simp only [habOpKer, w, eNorm_mul]; rfl
    have h2 := lintegral_mul_cube_le (volume.prod volume) hw
      ((hf.comp (measurable_const.sub hΦ)).eNorm) hE (g := fun p => ‖f (x - habOpShift ω p)‖ₑ)
      (fun p hp => by
        simp only [E, mem_ofPred_eq, not_le] at hp
        simp [hR _ hp])
    have h3 : ∫⁻ p in E, w p ∂(volume.prod volume) ≤ Cst := by
      rw [← lintegral_indicator hE, lintegral_prod _ (hw.indicator hE).aemeasurable]
      calc ∫⁻ t, ∫⁻ s, E.indicator w (t, s)
          ≤ ∫⁻ t, ‖K t‖ₑ * (ENNReal.ofReal B * ENNReal.ofReal (2 * R * habLev τ m)) := by
            refine lintegral_mono fun t => ?_
            set S : Set ℝ := {s | ‖(x - t) - s • ω‖ ≤ R}
            have hS : MeasurableSet S := measurableSet_le
              ((measurable_const.sub (measurable_id.smul_const ω)).norm) measurable_const
            calc ∫⁻ s, E.indicator w (t, s)
                ≤ ∫⁻ s, ‖K t‖ₑ * S.indicator (fun _ => ENNReal.ofReal B) s := by
                  refine lintegral_mono fun s => ?_
                  by_cases hs : (t, s) ∈ E
                  · have hs' : s ∈ S := by
                      simp only [E, S, mem_ofPred_eq, habOpShift] at hs ⊢
                      rwa [sub_add_eq_sub_sub] at hs
                    rw [indicator_of_mem hs, indicator_of_mem hs']
                    refine mul_le_mul' le_rfl ?_
                    rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (hB s)
                  · rw [indicator_of_notMem hs]; exact bot_le
              _ = ‖K t‖ₑ * (ENNReal.ofReal B * volume S) := by
                  rw [lintegral_const_mul _ (measurable_const.indicator hS),
                    lintegral_indicator_const hS]
              _ ≤ _ := by
                  gcongr
                  refine (volume_line_ball_le (x - t) ω hω0 R).trans (le_of_eq ?_)
                  rw [hω, div_inv_eq_mul]
        _ = Cst := by rw [lintegral_mul_const _ hKm.eNorm]; simp only [Cst, L, mul_assoc]
    calc ‖habT τ F k m j f x‖ₑ ^ 3
        ≤ (∫⁻ p, w p * ‖f (x - habOpShift ω p)‖ₑ ∂(volume.prod volume)) ^ 3 :=
          pow_le_pow_left₀ bot_le h1 3
      _ ≤ _ := h2
      _ ≤ _ := by gcongr
  have hJ : Measurable (Function.uncurry fun (x : R3) (p : R3 × ℝ) =>
      w p * ‖f (x - habOpShift ω p)‖ₑ ^ 3) :=
    (hw.comp measurable_snd).mul
      ((hf.comp (measurable_fst.sub (hΦ.comp measurable_snd))).eNorm.pow_const 3)
  calc ∫⁻ x, ‖habT τ F k m j f x‖ₑ ^ 3
      ≤ ∫⁻ x, Cst ^ 2 * ∫⁻ p, w p * ‖f (x - habOpShift ω p)‖ₑ ^ 3 ∂(volume.prod volume) :=
        lintegral_mono hpt
    _ = Cst ^ 2 * ∫⁻ p, w p * (∫⁻ x, ‖f (x - habOpShift ω p)‖ₑ ^ 3) ∂(volume.prod volume) := by
        have hJ' : Measurable fun x =>
            ∫⁻ p, w p * ‖f (x - habOpShift ω p)‖ₑ ^ 3 ∂(volume.prod volume) :=
          hJ.lintegral_prod_right'
        rw [lintegral_const_mul _ hJ', lintegral_lintegral_swap hJ.aemeasurable]
        congr 1
        refine lintegral_congr fun p => ?_
        exact lintegral_const_mul _ ((hf.comp (measurable_id.sub_const _)).eNorm.pow_const 3)
    _ = Cst ^ 2 * ((L * ∫⁻ s, ‖habH s‖ₑ) * ∫⁻ x, ‖f x‖ₑ ^ 3) := by
        congr 1
        have e : ∀ p : R3 × ℝ, ∫⁻ x, ‖f (x - habOpShift ω p)‖ₑ ^ 3 = ∫⁻ x, ‖f x‖ₑ ^ 3 :=
          fun p => lintegral_sub_right_eq_self (fun x => ‖f x‖ₑ ^ 3) _
        simp_rw [e]
        rw [lintegral_mul_const _ hw, lintegral_prod_mul hKm.eNorm.aemeasurable
          hhm.eNorm.aemeasurable]
    _ = _ := by simp only [mul_assoc]

/-- Outside the window `m ≤ 4(k+1)`, on the block `τ ≤ 2^{k+1}`: `w³ ν² ≤ 2^{-k}`. -/
theorem habW3_mul_habLev_sq_le {β : ℝ} (hβ : 0 ≤ β) {k k' m : ℕ} (hm : habWin k < m) {τ : ℝ}
    (hτ0 : 0 < τ) (hτ : τ ≤ 2 * 2 ^ k) : habW3 β k' m * habLev τ m ^ 2 ≤ (1 / 2 : ℝ) ^ k := by
  have h1 : ((1 / 2 : ℝ) ^ k') ^ (3 * β) ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
  have hb1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have h2 : max 1 (8 * 2 ^ m / 2 ^ k') ≤ 8 * (2 : ℝ) ^ m :=
    max_le (by linarith) (div_le_self (by positivity) (one_le_pow₀ (by norm_num)))
  have hW : habW3 β k' m ≤ 8 * 2 ^ m := by
    unfold habW3
    calc _ ≤ 1 * (8 * (2 : ℝ) ^ m) := mul_le_mul h1 h2 (by positivity) zero_le_one
      _ = _ := one_mul _
  have hν0 : 0 ≤ habLev τ m := by unfold habLev; positivity
  have hν : habLev τ m ≤ 2 * 2 ^ k / (8 * 2 ^ m) := by
    unfold habLev; exact div_le_div_of_nonneg_right hτ (by positivity)
  set a : ℝ := 2 ^ k
  set b : ℝ := 2 ^ m
  have ha1 : 1 ≤ a := one_le_pow₀ (by norm_num)
  have hb : 32 * a ^ 4 ≤ b := by
    have : (2 : ℝ) ^ (4 * k + 5) ≤ 2 ^ m :=
      pow_le_pow_right₀ (by norm_num) (by unfold habWin at hm; omega)
    calc 32 * a ^ 4 = (2 : ℝ) ^ (4 * k + 5) := by simp only [a]; ring
      _ ≤ b := this
  have ha3 : a ^ 3 ≤ 32 * a ^ 4 := by nlinarith [pow_pos (by linarith : (0 : ℝ) < a) 3]
  have hk : (1 / 2 : ℝ) ^ k = 1 / a := by simp only [a, one_div, inv_pow]
  have hb0 : 0 < b := by positivity
  calc habW3 β k' m * habLev τ m ^ 2 ≤ (8 * b) * (2 * a / (8 * b)) ^ 2 :=
        mul_le_mul hW (pow_le_pow_left₀ hν0 hν 2) (by positivity) (by positivity)
    _ = a ^ 2 / (2 * b) := by field_simp; ring
    _ ≤ 1 / a := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    _ = _ := hk.symm

/-- A bound for `‖habH‖_∞`. -/
def habHB : ℝ := ‖(habH : 𝓢(ℝ, ℂ)).toBoundedContinuousFunction‖

theorem norm_habH_le (s : ℝ) : ‖habH s‖ ≤ habHB :=
  ((habH : 𝓢(ℝ, ℂ)).toBoundedContinuousFunction).norm_coe_le_norm s

/-- The tail constant: `(2R)² (2∑‖G_j‖₁)³ ‖h‖_∞² ‖h‖₁ ‖g‖₃³`. -/
def habNuTailC (R : ℝ) (g : R3 → R3) : ℝ≥0∞ :=
  ENNReal.ofReal (2 * R) ^ 2 * (2 * habGL1) ^ 3 * ENNReal.ofReal habHB ^ 2 *
    (∫⁻ s, ‖habH s‖ₑ) * ∫⁻ x, ‖g x‖ₑ ^ 3

/-- The small-`ν` tail of the Lemma 4.2 hypothesis on block `k`: `(2^{-k} habNuTailC)^{1/3}`. -/
def habNuTail (R : ℝ) (g : R3 → R3) (k : ℕ) : ℝ≥0∞ :=
  (ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * habNuTailC R g) ^ (1 / 3 : ℝ)

theorem habNuTailC_ne_top {R : ℝ} {g : R3 → R3} (hg : ∫⁻ x, ‖g x‖ₑ ^ 3 ≠ ⊤) :
    habNuTailC R g ≠ ⊤ := by
  unfold habNuTailC
  have := habGL1_ne_top
  have := lintegral_habH_ne_top
  finiteness

/-- **The tail**: for `m > 4(k+1)` and `τ` in block `k`, the weighted `‖T a_j‖₃` of Lemma 4.2 is
`≤ habNuTail R a k` when `a = 0` outside the ball of radius `R ≥ 0`. -/
theorem habT_tail_le {β : ℝ} (hβ : 0 ≤ β) (F : HabFrame) {g : R3 → R3} (hg : Measurable g)
    {R : ℝ} (hR0 : 0 ≤ R) (hR : ∀ x, R < ‖x‖ → g x = 0) {k k' m : ℕ} (hm : habWin k < m)
    {τ : ℝ} (hτ1 : 1 ≤ τ) (hτ : τ ≤ 2 * 2 ^ k) (j : Fin 3) :
    ENNReal.ofReal (habW β k' m) *
      eLpNorm (habT τ F k' m j (fun x => ((g x j : ℝ) : ℂ))) 3 volume ≤ habNuTail R g k := by
  have hτ0 : 0 < τ := by linarith
  set f : R3 → ℂ := fun x => ((g x j : ℝ) : ℂ)
  have hfm : Measurable f :=
    Complex.measurable_ofReal.comp ((EuclideanSpace.proj j).continuous.measurable.comp hg)
  have hfR : ∀ x, R < ‖x‖ → f x = 0 := fun x hx => by simp [f, hR x hx]
  have hm' : AEStronglyMeasurable (habT τ F k' m j f) volume :=
    aestronglyMeasurable_habTrans (integrable_habOpKer (integrable_habDKer
      (habLam_pos hτ0 k') j) habH.integrable).1 (measurable_habOpShift _) hfm
  set ν := habLev τ m
  have hν : 0 < ν := by unfold ν habLev; positivity
  set L := ∫⁻ t, ‖habDKer (habLam τ k') j t‖ₑ
  have hL : L ≤ 2 * habGL1 := (lintegral_habDKer_le (habLam_pos hτ0 k') j).trans
    (mul_le_mul' le_rfl (eLpNorm_habG_le_habGL1 j))
  have hcube : (ENNReal.ofReal (habW β k' m) *
      eLpNorm (habT τ F k' m j f) 3 volume) ^ (3 : ℝ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ k) * habNuTailC R g := by
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), eLpNorm_three_eq hm', ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg (habW_nonneg β k' m) (by norm_num), habW_rpow_three,
      show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one]
    have hT := lintegral_habT_cube_le_of_support hτ0 F k' m j hfm hfR norm_habH_le
    have e1 : ENNReal.ofReal (2 * R * ν) = ENNReal.ofReal (2 * R) * ENNReal.ofReal ν :=
      ENNReal.ofReal_mul (by positivity)
    have e2 : ENNReal.ofReal (habW3 β k' m * ν ^ 2) =
        ENNReal.ofReal (habW3 β k' m) * ENNReal.ofReal ν ^ 2 := by
      rw [ENNReal.ofReal_mul (habW3_nonneg β k' m), ENNReal.ofReal_pow hν.le]
    calc ENNReal.ofReal (habW3 β k' m) * ∫⁻ x, ‖habT τ F k' m j f x‖ₑ ^ 3
        ≤ ENNReal.ofReal (habW3 β k' m) * ((L * ENNReal.ofReal habHB *
            ENNReal.ofReal (2 * R * ν)) ^ 2 * (L * ∫⁻ s, ‖habH s‖ₑ) *
            ∫⁻ x, ‖f x‖ₑ ^ 3) := mul_le_mul' le_rfl hT
      _ ≤ ENNReal.ofReal (habW3 β k' m) * ((2 * habGL1 * ENNReal.ofReal habHB *
            ENNReal.ofReal (2 * R * ν)) ^ 2 * (2 * habGL1 * ∫⁻ s, ‖habH s‖ₑ) *
            ∫⁻ x, ‖g x‖ₑ ^ 3) := by
          gcongr with x
          rw [← ofReal_norm, ← ofReal_norm, Complex.norm_real]
          exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (g x) j)
      _ = ENNReal.ofReal (habW3 β k' m * ν ^ 2) * habNuTailC R g := by
          rw [e1, e2]; unfold habNuTailC; ring
      _ ≤ _ := by
          gcongr
          exact habW3_mul_habLev_sq_le hβ hm hτ0 hτ
  calc ENNReal.ofReal (habW β k' m) * eLpNorm (habT τ F k' m j f) 3 volume
      = ((ENNReal.ofReal (habW β k' m) *
          eLpNorm (habT τ F k' m j f) 3 volume) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
        rw [← ENNReal.rpow_mul]; norm_num
    _ ≤ _ := ENNReal.rpow_le_rpow hcube (by norm_num)

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
