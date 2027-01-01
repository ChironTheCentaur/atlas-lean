/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.LocalInjectivity3D

/-!
# Collar decay for `dsF` on the slab (tensor rigidity, step 4 slab piece)

`ctInstanceDsF_of_outerPoincare` proves 5d's hypothesis `CTInstanceDsF K` (LocalInjectivity3D),
in its exact shape, from one named hypothesis `OuterPoincareDsF K`: a collar Poincaré estimate on
`{x > η}` for graph-norm limits of test fields, with a constant uniform in `F ≥ F₀` and `η ≤ η₁`.

The route is the `a = 0` case of Combes–Thomas (an IMS identity), not #1679's `CTSetting`, whose
Leibniz rule is an exact equality and so does not apply to graph limits. With the cutoff
`χ = σ((x - a)/b)`, `a = η + λ_t η / 3`, `b = λ_t η / 3`, which is `0` on `M` and `1` on the
slab:

* `lintegral_cut_eq`: for `p` weakly solenoidal off `M`,
  `∫ ‖χ p + sym(dχ ⊗ v)‖² = ∫ ‖sym(dχ ⊗ v)‖²`;
* the frame derivatives of `χ` are `≤ k η` with `k = 3 D (1 + λ₂)² / λ_t` (`chart_exists_cutoff`);
* `slab_absorb`: with `OuterPoincareDsF` the error `9 k² η² ∫_{x>η} ‖v‖²` absorbs for small `η`,
  giving `C = 3 CP`, independent of `η`.

Discharging `OuterPoincareDsF` from `collar_poincare_closure` on a widened polar chart, with
class-uniform `CollarGeom` constants, is not done here.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal InnerProductSpace ContDiff
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc Ψ)

namespace MathlibExt.Analysis.Scattering.CollarDecayDsF3D

/-- **OuterPoincareDsF K**: the collar Poincaré estimate on `{x > η}`, for graph-norm limits of
test fields, with one constant `CP` for every `F ≥ F₀` and every chart of height `η ≤ η₁`. -/
def OuterPoincareDsF (K : ChartClass) : Prop :=
  ∃ η₁ > 0, ∃ F₀ : ℝ, ∃ CP : ℝ, 0 ≤ CP ∧ ∀ F ≥ F₀, ∀ c : ChartAt K, c.η ≤ η₁ →
    ∀ (w : ℕ → E3 → Vec3C) (v : E3 → Vec3C) (q : E3 → Sym6),
      (∀ n, c.ch.IsTestField (w n)) →
      Tendsto (fun n => eLpNorm (w n - v) 2 (c.ch.measureF K.r)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (c.ch.dsF F (w n) - q) 2 (c.ch.measureF K.r)) atTop (𝓝 0) →
      ∫⁻ z in {z | c.η < c.ch.x z}, ‖v z‖ₑ ^ 2 ∂c.ch.measureF K.r ≤
        ENNReal.ofReal CP * ∫⁻ z in {z | c.η < c.ch.x z}, ‖q z‖ₑ ^ 2 ∂c.ch.measureF K.r

/-! ## The commutator term and graph limits -/

section Generic

variable (ch : ScatChart)

/-- The commutator of `dsF` with a cutoff `θ`: `sym((V_i θ) v_j)`
(`PotentialsCutoff3D.dsF_smul`). -/
def bterm (θ : E3 → ℝ) (v : E3 → Vec3C) (z : E3) : Sym6 :=
  toSym6 (ScatKorn3D.symD fun i j => (fderiv ℝ θ z (ch.frame z i) : ℂ) * v z j)

theorem bterm_sub (θ : E3 → ℝ) (v v' : E3 → Vec3C) (z : E3) :
    bterm ch θ (v - v') z = bterm ch θ v z - bterm ch θ v' z := by
  simp only [bterm, toSym6, ScatKorn3D.symD, Pi.sub_apply, PiLp.sub_apply]
  rw [← WithLp.toLp_sub]
  congr 1
  funext k
  simp only [Pi.sub_apply]
  ring

theorem norm_bterm_le {θ : E3 → ℝ} {A : ℝ} {z : E3}
    (hA : ∀ i, |fderiv ℝ θ z (ch.frame z i)| ≤ A) (v : E3 → Vec3C) :
    ‖bterm ch θ v z‖ ≤ 3 * A * ‖v z‖ := by
  have h := PotentialsCutoff3D.norm_toSym6_symD_le (b := v z)
    (a := fun i => (fderiv ℝ θ z (ch.frame z i) : ℂ)) (A := A)
    (fun i => by rw [Complex.norm_real, Real.norm_eq_abs]; exact hA i)
  simpa [bterm, mul_assoc] using h

theorem continuous_bterm_coef : Continuous fun q : (Fin 3 → ℂ) × Vec3C =>
    toSym6 (ScatKorn3D.symD fun i j => q.1 i * q.2 j) := by
  refine ScatCollarPoincare3D.continuous_toSym6.comp (continuous_pi fun i => continuous_pi
    fun j => ?_)
  simp only [ScatKorn3D.symD]
  fun_prop

theorem aestronglyMeasurable_bterm {θ : E3 → ℝ} (hθ : ContDiff ℝ 1 θ) {v : E3 → Vec3C}
    {μ : Measure E3} (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (bterm ch θ v) μ := by
  have ha : Continuous fun z i => (fderiv ℝ θ z (ch.frame z i) : ℂ) := continuous_pi fun i =>
    Complex.continuous_ofReal.comp
      ((hθ.continuous_fderiv one_ne_zero).clm_apply (ch.contDiff_frame i).continuous)
  exact (continuous_bterm_coef).comp_aestronglyMeasurable
    (ha.aestronglyMeasurable.prodMk hv)

variable {ch}

/-- A function `L²`-approximated by `L²` functions is `L²`. -/
theorem memLp_of_tendsto {X : Type*} [NormedAddCommGroup X] {μ : Measure E3}
    {f : ℕ → E3 → X} {g : E3 → X} (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) : MemLp g 2 μ := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hfg : MemLp (f n - g) 2 μ := hn.trans ENNReal.one_lt_top
  simpa using (hf n).sub hfg

/-- A function `L²`-approximated by measurable functions is measurable. -/
theorem aestronglyMeasurable_of_tendsto {X : Type*} [NormedAddCommGroup X] {μ : Measure E3}
    {f : ℕ → E3 → X} {g : E3 → X} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (h : Tendsto (fun n => eLpNorm (f n - g) 2 μ) atTop (𝓝 0)) : AEStronglyMeasurable g μ := by
  obtain ⟨n, hn⟩ := (h.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).exists
  have hfg : MemLp (f n - g) 2 μ := hn.trans ENNReal.one_lt_top
  simpa using (hf n).sub hfg.aestronglyMeasurable

/-- A test field is in `L²(μ_r)`. -/
theorem memLp_testField (r : ℝ) {w : E3 → Vec3C} (hw : ch.IsTestField w) :
    MemLp w 2 (ch.measureF r) := by
  obtain ⟨hs, hc, hr⟩ := hw
  have hm : MemLp w 2 ((ch.measureF r).restrict (tsupport w)) :=
    CollarAssembly3D.memLp_restrict hc hr hs.continuous fun z hz =>
      image_eq_zero_of_notMem_tsupport hz
  rw [← memLp_indicator_iff_restrict (isClosed_tsupport w).measurableSet.nullMeasurableSet]
    at hm
  rwa [indicator_eq_self.2 (subset_tsupport w)] at hm

/-- **Graph limits survive a cutoff.** If `w n → v` and `dsF (w n) → p` in `L²(μ_r)` and `θ` is a
smooth cutoff with `|θ| ≤ 1` and frame derivatives `≤ A` on the region, then
`dsF (θ w n) → θ p + sym(dθ ⊗ v)`. -/
theorem tendsto_dsF_cut (F r : ℝ) {θ : E3 → ℝ} (hθ : ContDiff ℝ ∞ θ) (hθ1 : ∀ z, |θ z| ≤ 1)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z ∈ ch.region, ∀ i, |fderiv ℝ θ z (ch.frame z i)| ≤ A)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, ch.IsTestField (w n)) {v : E3 → Vec3C} {p : E3 → Sym6}
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (ch.dsF F (fun y => (θ y : ℂ) • w n y) -
      fun z => (θ z : ℂ) • p z + bterm ch θ v z) 2 (ch.measureF r)) atTop (𝓝 0) := by
  set μ := ch.measureF r
  have hwm : ∀ n, AEStronglyMeasurable (w n) μ := fun n =>
    (hw n).1.continuous.aestronglyMeasurable
  have hvm : AEStronglyMeasurable v μ := aestronglyMeasurable_of_tendsto hwm hv
  have hpm : AEStronglyMeasurable p μ := aestronglyMeasurable_of_tendsto (fun n =>
    (PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by simp)) (hw n).2.1
      (hw n).2.2).aestronglyMeasurable) hp
  have hθ1' : ContDiff ℝ 1 θ := hθ.of_le (by simp)
  have hbound : ∀ n, eLpNorm (ch.dsF F (fun y => (θ y : ℂ) • w n y) -
      fun z => (θ z : ℂ) • p z + bterm ch θ v z) 2 μ ≤
      eLpNorm (ch.dsF F (w n) - p) 2 μ + ENNReal.ofReal (3 * A) * eLpNorm (w n - v) 2 μ := by
    intro n
    have hdwm : AEStronglyMeasurable (ch.dsF F (w n)) μ :=
      (PotentialsDensity3D.memLp_dsF ch F r ((hw n).1.of_le (by simp)) (hw n).2.1
        (hw n).2.2).aestronglyMeasurable
    have hpt : ∀ᵐ z ∂μ, ‖(ch.dsF F (fun y => (θ y : ℂ) • w n y) -
        fun z => (θ z : ℂ) • p z + bterm ch θ v z) z‖ ≤
        ‖(fun z => ‖(ch.dsF F (w n) - p) z‖ + 3 * A * ‖(w n - v) z‖) z‖ := by
      filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
      have hd := PotentialsCutoff3D.dsF_smul ch F hz (hθ.differentiable (by simp) z)
        ((hw n).1.differentiable (by simp) z)
      have e : (ch.dsF F (fun y => (θ y : ℂ) • w n y) -
          fun z => (θ z : ℂ) • p z + bterm ch θ v z) z =
          (θ z : ℂ) • (ch.dsF F (w n) z - p z) + bterm ch θ (w n - v) z := by
        simp only [Pi.sub_apply, hd, bterm_sub, smul_sub]
        simp only [bterm]
        abel
      rw [e, Real.norm_of_nonneg (by positivity)]
      refine (norm_add_le _ _).trans (add_le_add ?_ (norm_bterm_le ch (hA z hz) _))
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hθ1 z)
    have hfm : AEStronglyMeasurable (ch.dsF F (fun y => (θ y : ℂ) • w n y) -
        fun z => (θ z : ℂ) • p z + bterm ch θ v z) μ :=
      (PotentialsDensity3D.memLp_dsF ch F r ((isTestField_smul ch hθ (hw n)).1.of_le (by simp))
        (isTestField_smul ch hθ (hw n)).2.1
        (isTestField_smul ch hθ (hw n)).2.2).aestronglyMeasurable.sub
        (((Complex.continuous_ofReal.comp hθ.continuous).aestronglyMeasurable.smul hpm).add
          (aestronglyMeasurable_bterm ch hθ1' hvm))
    refine (eLpNorm_mono_ae hfm hpt).trans ?_
    refine (eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)
    · exact (eLpNorm_norm _ (hdwm.sub hpm)).le
    · have e2 : (fun z => 3 * A * ‖(w n - v) z‖) = (3 * A) • fun z => ‖(w n - v) z‖ := rfl
      rw [e2, eLpNorm_const_smul, eLpNorm_norm _ ((hwm n).sub hvm),
        Real.eNorm_eq_ofReal (by positivity)]
  have hlim : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 μ +
      ENNReal.ofReal (3 * A) * eLpNorm (w n - v) 2 μ) atTop (𝓝 0) := by
    have := hp.add (ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (3 * A)) hv
      (Or.inr ENNReal.ofReal_ne_top))
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => bot_le)
    hbound

/-- **Orthogonality passes to `L²` limits.** -/
theorem integral_inner_eq_zero_of_tendsto {μ : Measure E3} {p q : E3 → Sym6}
    {f : ℕ → E3 → Sym6} (hp : MemLp p 2 μ) (hf : ∀ n, MemLp (f n) 2 μ)
    (h : Tendsto (fun n => eLpNorm (f n - q) 2 μ) atTop (𝓝 0))
    (h0 : ∀ n, ∫ z, ⟪p z, f n z⟫_ℂ ∂μ = 0) : ∫ z, ⟪p z, q z⟫_ℂ ∂μ = 0 := by
  have hq : MemLp q 2 μ := memLp_of_tendsto hf h
  have hL : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hq.toLp q)) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    refine h.congr fun n => eLpNorm_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp, hq.coeFn_toLp] with z h1 h2
    simp [h1, h2]
  have hI : ∀ n, ⟪hp.toLp p, (hf n).toLp (f n)⟫_ℂ = 0 := fun n => by
    rw [L2.inner_def, ← h0 n]
    refine integral_congr_ae ?_
    filter_upwards [(hf n).coeFn_toLp, hp.coeFn_toLp] with z h1 h2
    rw [h1, h2]
  have hT := (tendsto_const_nhds (x := hp.toLp p)).inner (𝕜 := ℂ) hL
  simp only [hI] at hT
  have e := tendsto_nhds_unique tendsto_const_nhds hT
  rw [L2.inner_def] at e
  rw [e]
  refine integral_congr_ae ?_
  filter_upwards [hq.coeFn_toLp, hp.coeFn_toLp] with z h1 h2
  rw [h1, h2]

end Generic

/-- `a ≤ b + c a` with `c ≤ 1/2` and `a < ∞` gives `a ≤ 2 b`. -/
theorem le_two_mul_of_le_add {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hc : c ≤ 2⁻¹) (h : a ≤ b + c * a) :
    a ≤ 2 * b := by
  have hca : c * a ≤ a / 2 := by
    rw [ENNReal.div_eq_inv_mul]; gcongr
  have h1 : a ≤ b + a / 2 := h.trans (by gcongr)
  have h2 : a - a / 2 ≤ b := tsub_le_iff_right.2 h1
  rw [ENNReal.sub_half ha] at h2
  calc a = 2 * (a / 2) := (ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
    _ ≤ 2 * b := by gcongr

/-! ## The slab bound -/

/-- **The slab bound `CTInstanceDsF` from the outer Poincaré estimate.** -/
theorem lintegral_enorm_sq_eq {X : Type*} [NormedAddCommGroup X] {μ : Measure E3}
    {f : E3 → X} (hf : MemLp f 2 μ) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ z, ‖f z‖ ^ 2 ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf)
    (Eventually.of_forall fun z => by positivity)]
  refine lintegral_congr fun z => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- The smooth step `Real.smoothTransition` is flat outside `[0, 1]`. -/
theorem deriv_smoothTransition_eq_zero {t : ℝ} (ht : t < 0 ∨ 1 < t) :
    deriv Real.smoothTransition t = 0 := by
  rcases ht with ht | ht
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_lt_nhds ht).mono fun s hs => Real.smoothTransition.zero_of_nonpos hs.le
    rw [e.deriv_eq, deriv_const]
  · have e : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds ht).mono fun s hs => Real.smoothTransition.one_of_one_le hs.le
    rw [e.deriv_eq, deriv_const]

theorem exists_deriv_smoothTransition_le : ∃ D, ∀ t, ‖deriv Real.smoothTransition t‖ ≤ D := by
  have hσ : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hc : Continuous (deriv Real.smoothTransition) := hσ.continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv Real.smoothTransition) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun t ht => ?_
    refine deriv_smoothTransition_eq_zero ?_
    rcases lt_or_ge t 0 with h | h
    · exact Or.inl h
    · exact Or.inr (lt_of_not_ge fun h' => ht ⟨h, h'⟩)
  exact hc.bounded_above_of_compact_support hs

section IMS

variable {ch : ScatChart}

/-- The commutator of `χ²` is `2 χ` times that of `χ`. -/
theorem bterm_sq {χ : E3 → ℝ} (hχ : Differentiable ℝ χ) (v : E3 → Vec3C) (z : E3) :
    bterm ch (fun y => χ y * χ y) v z = ((2 * χ z : ℝ) : ℂ) • bterm ch χ v z := by
  have hfd : fderiv ℝ (fun y => χ y * χ y) z = χ z • fderiv ℝ χ z + χ z • fderiv ℝ χ z :=
    fderiv_mul (hχ z) (hχ z)
  simp only [bterm, hfd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, toSym6, ScatKorn3D.symD]
  rw [← WithLp.toLp_smul]
  congr 1
  funext k'
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The pointwise IMS identity: `‖χ p + β‖² = Re ⟪p, χ² p + 2 χ β⟫ + ‖β‖²`. -/
theorem norm_cut_sq (χ : ℝ) (p β : Sym6) :
    ‖(χ : ℂ) • p + β‖ ^ 2 = RCLike.re ⟪p, ((χ * χ : ℝ) : ℂ) • p + ((2 * χ : ℝ) : ℂ) • β⟫_ℂ +
      ‖β‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), inner_add_right, inner_smul_left, inner_smul_right, inner_smul_right,
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  simp only [Complex.conj_ofReal, map_add, RCLike.re_to_complex, Complex.re_ofReal_mul]
  rw [← RCLike.re_to_complex (x := ⟪p, p⟫_ℂ), inner_self_eq_norm_sq]
  ring

/-- **The IMS identity for a weakly solenoidal graph limit.** If `w n → v`, `dsF (w n) → p` and
`p` is orthogonal to `dsF (χ² w n)` for every `n`, then `‖dsF (χ v)‖² = ‖sym(dχ ⊗ v)‖²`, where
`dsF (χ v) = χ p + sym(dχ ⊗ v)` is the graph limit of `dsF (χ w n)`. -/
theorem lintegral_cut_eq (F r : ℝ) {χ : E3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ1 : ∀ z, |χ z| ≤ 1)
    {A : ℝ} (hA0 : 0 ≤ A) (hA : ∀ z ∈ ch.region, ∀ i, |fderiv ℝ χ z (ch.frame z i)| ≤ A)
    {w : ℕ → E3 → Vec3C} (hw : ∀ n, ch.IsTestField (w n)) {v : E3 → Vec3C} {p : E3 → Sym6}
    (hv : Tendsto (fun n => eLpNorm (w n - v) 2 (ch.measureF r)) atTop (𝓝 0))
    (hp : Tendsto (fun n => eLpNorm (ch.dsF F (w n) - p) 2 (ch.measureF r)) atTop (𝓝 0))
    (hsol : ∀ n, ∫ z, ⟪p z, ch.dsF F (fun y => ((χ y * χ y : ℝ) : ℂ) • w n y) z⟫_ℂ
      ∂ch.measureF r = 0) :
    ∫⁻ z, ‖(χ z : ℂ) • p z + bterm ch χ v z‖ₑ ^ 2 ∂ch.measureF r =
      ∫⁻ z, ‖bterm ch χ v z‖ₑ ^ 2 ∂ch.measureF r := by
  set μ := ch.measureF r
  have hχd : Differentiable ℝ χ := hχ.differentiable (by simp)
  set θ : E3 → ℝ := fun z => χ z * χ z with hθdef
  have hθ : ContDiff ℝ ∞ θ := hχ.mul hχ
  have hθ1 : ∀ z, |θ z| ≤ 1 := fun z => by
    rw [hθdef, abs_mul]; nlinarith [abs_nonneg (χ z), hχ1 z]
  have hAθ : ∀ z ∈ ch.region, ∀ i, |fderiv ℝ θ z (ch.frame z i)| ≤ 2 * A := by
    intro z hz i
    have hfd : fderiv ℝ θ z = χ z • fderiv ℝ χ z + χ z • fderiv ℝ χ z :=
      fderiv_mul (hχd z) (hχd z)
    rw [hfd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have h0 := hA z hz i
    have h1 := hχ1 z
    calc |χ z * fderiv ℝ χ z (ch.frame z i) + χ z * fderiv ℝ χ z (ch.frame z i)|
        ≤ |χ z * fderiv ℝ χ z (ch.frame z i)| + |χ z * fderiv ℝ χ z (ch.frame z i)| :=
          abs_add_le _ _
      _ ≤ 1 * A + 1 * A := by rw [abs_mul]; gcongr
      _ = 2 * A := by ring
  have htq := tendsto_dsF_cut F r hχ hχ1 hA0 hA hw hv hp
  have htq₂ := tendsto_dsF_cut F r hθ hθ1 (by positivity) hAθ hw hv hp
  have hdm : ∀ {φ : E3 → Vec3C}, ch.IsTestField φ → MemLp (ch.dsF F φ) 2 μ := fun hφ =>
    PotentialsDensity3D.memLp_dsF ch F r (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
  have hwm : ∀ n, MemLp (w n) 2 μ := fun n => memLp_testField r (hw n)
  have hvm : MemLp v 2 μ := memLp_of_tendsto hwm hv
  have hpm : MemLp p 2 μ := memLp_of_tendsto (fun n => hdm (hw n)) hp
  have hqm := memLp_of_tendsto (fun n => hdm (isTestField_smul ch hχ (hw n))) htq
  have hq₂m := memLp_of_tendsto (fun n => hdm (isTestField_smul ch hθ (hw n))) htq₂
  have hzero := integral_inner_eq_zero_of_tendsto hpm
    (fun n => hdm (isTestField_smul ch hθ (hw n))) htq₂ hsol
  have hβm : MemLp (bterm ch χ v) 2 μ := by
    refine hvm.of_le_mul (c := 3 * A) (aestronglyMeasurable_bterm ch (hχ.of_le (by simp))
      hvm.aestronglyMeasurable) ?_
    filter_upwards [PotentialsCutoff3D.ae_mem_region ch r] with z hz
    exact norm_bterm_le ch (hA z hz) v
  have hinner : Integrable (fun z => ⟪p z, (θ z : ℂ) • p z + bterm ch θ v z⟫_ℂ) μ := by
    refine (hpm.norm.integrable_mul hq₂m.norm).mono
      (hpm.aestronglyMeasurable.inner hq₂m.aestronglyMeasurable)
      (Eventually.of_forall fun z => ?_)
    simp only [Pi.mul_apply, norm_mul, norm_norm]
    exact norm_inner_le_norm _ _
  have hβi : Integrable (fun z => ‖bterm ch χ v z‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hβm.aestronglyMeasurable).1 hβm
  have hpt : ∀ z, ‖(χ z : ℂ) • p z + bterm ch χ v z‖ ^ 2 =
      RCLike.re ⟪p z, (θ z : ℂ) • p z + bterm ch θ v z⟫_ℂ + ‖bterm ch χ v z‖ ^ 2 := by
    intro z
    rw [hθdef, bterm_sq hχd v z]
    exact norm_cut_sq _ _ _
  have hI : ∫ z, ‖(χ z : ℂ) • p z + bterm ch χ v z‖ ^ 2 ∂μ =
      ∫ z, ‖bterm ch χ v z‖ ^ 2 ∂μ := by
    simp_rw [hpt]
    rw [integral_add hinner.re hβi, integral_re hinner, hzero]
    simp
  rw [lintegral_enorm_sq_eq hqm, lintegral_enorm_sq_eq hβm, hI]

end IMS

/-! ## Absorption -/

/-- **The absorption step.** `V = ∫_E ‖v‖²` is bounded by the outer Poincaré estimate by
`∫_E ‖p‖²`, which splits into the `ψ`-weighted part on `N` and `‖q‖² ≤ ε V`; with `CP ε ≤ 1/2`
this gives `V ≤ 2 CP P_ψ`, and the slab mass is `≤ V + ε V ≤ 3 CP P_ψ`. -/
theorem slab_absorb {μ : Measure E3} {v : E3 → Vec3C} {p q : E3 → Sym6} {E S N : Set E3}
    {ψ : E3 → ℝ} {CP : ℝ} {ε : ℝ≥0∞} (hCP : 0 ≤ CP) (hE : MeasurableSet E)
    (hN : MeasurableSet N) (hvm : MemLp v 2 μ) (hpm : AEStronglyMeasurable p μ)
    (hqm : AEStronglyMeasurable q μ)
    (hq : ∫⁻ z, ‖q z‖ₑ ^ 2 ∂μ ≤ ε * ∫⁻ z in E, ‖v z‖ₑ ^ 2 ∂μ)
    (hP : ∫⁻ z in E, ‖v z‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal CP * ∫⁻ z in E, ‖p z‖ₑ ^ 2 ∂μ)
    (hsplit : ∀ᵐ z ∂μ, E.indicator (fun z => ‖p z‖ₑ ^ 2) z ≤
      N.indicator (fun z => ‖((ψ z : ℝ) : ℂ) • p z‖ₑ ^ 2) z + ‖q z‖ₑ ^ 2)
    (hS : MeasurableSet S) (hSE : S ⊆ E) (hSq : ∀ z ∈ S, q z = p z)
    (hε : ε ≤ 2⁻¹) (hCε : ENNReal.ofReal CP * ε ≤ 2⁻¹) :
    ∫⁻ z in S, (‖v z‖ₑ ^ 2 + ‖p z‖ₑ ^ 2) ∂μ ≤
      ENNReal.ofReal (3 * CP) * ∫⁻ z in N, ‖((ψ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂μ := by
  set V := ∫⁻ z in E, ‖v z‖ₑ ^ 2 ∂μ with hVdef
  set Pψ := ∫⁻ z in N, ‖((ψ z : ℝ) : ℂ) • p z‖ₑ ^ 2 ∂μ with hPψdef
  have hsp : ∫⁻ z in E, ‖p z‖ₑ ^ 2 ∂μ ≤ Pψ + ∫⁻ z, ‖q z‖ₑ ^ 2 ∂μ := by
    rw [hPψdef, ← lintegral_indicator hE, ← lintegral_indicator hN,
      ← lintegral_add_right' _ (hqm.eNorm.pow_const 2)]
    exact lintegral_mono_ae hsplit
  have hVtop : V ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
    rw [lintegral_enorm_sq_eq hvm]; exact ENNReal.ofReal_ne_top
  have hV : V ≤ 2 * (ENNReal.ofReal CP * Pψ) := by
    refine le_two_mul_of_le_add hVtop hCε ?_
    have h1 : ∫⁻ z in E, ‖p z‖ₑ ^ 2 ∂μ ≤ Pψ + ε * V := hsp.trans (by gcongr)
    calc V ≤ ENNReal.ofReal CP * (Pψ + ε * V) := hP.trans (by gcongr)
      _ = ENNReal.ofReal CP * Pψ + ENNReal.ofReal CP * ε * V := by rw [mul_add, ← mul_assoc]
  have hpS : ∫⁻ z in S, ‖p z‖ₑ ^ 2 ∂μ ≤ ε * V := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun hS fun z hz => ?_))
      ((setLIntegral_le_lintegral _ _).trans hq)
    rw [hSq z hz]
  calc ∫⁻ z in S, (‖v z‖ₑ ^ 2 + ‖p z‖ₑ ^ 2) ∂μ
      = ∫⁻ z in S, ‖v z‖ₑ ^ 2 ∂μ + ∫⁻ z in S, ‖p z‖ₑ ^ 2 ∂μ :=
        lintegral_add_right' _ (hpm.restrict.eNorm.pow_const 2)
    _ ≤ V + ε * V := by
        gcongr
        exact lintegral_mono_set hSE
    _ ≤ 2 * (ENNReal.ofReal CP * Pψ) + 2⁻¹ * (2 * (ENNReal.ofReal CP * Pψ)) := by
        gcongr
    _ = ENNReal.ofReal (3 * CP) * Pψ := by
        rw [← mul_assoc (2⁻¹ : ℝ≥0∞), ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

/-! ## The cutoff on a cap chart -/

section Chart

variable {K : ChartClass} (c : ChartAt K)

theorem chart_x_eq (z : E3) : c.ch.x z = xc c.rr c.d c.η z := rfl

theorem chart_continuous_x : Continuous c.ch.x :=
  (PolarCapScatChart3D.contDiff_xc (n := 0)).continuous

theorem chart_x_eq_norm (z : E3) : c.ch.x z =
    ‖Ψ c.O c.rr c.d c.η z + c.d • PolarCapScatChart3D.x₀ c.O c.rr‖ - (1 + c.d) * c.rr + c.η :=
  PolarCapScatChart3D.polarCapChart_x z

theorem chart_norm_dx₀ : ‖c.d • PolarCapScatChart3D.x₀ c.O c.rr‖ = c.d * c.rr := by
  have hrr : 0 < c.rr := K.rlo_pos.trans_le c.mem.rr_mem.1
  have hd : 0 ≤ c.d := K.dlo_pos.le.trans c.mem.d_mem.1
  rw [norm_smul, Real.norm_of_nonneg hd, PolarCapScatChart3D.norm_x₀ hrr.le]

/-- `M` lies in `{x ≤ η}`. -/
theorem chart_x_le_of_mem_M {z : E3} (hz : z ∈ c.M) : c.ch.x z ≤ c.η := by
  have h1 := norm_add_le (Ψ c.O c.rr c.d c.η z) (c.d • PolarCapScatChart3D.x₀ c.O c.rr)
  rw [(chart_norm_dx₀ c)] at h1
  have h2 : ‖Ψ c.O c.rr c.d c.η z‖ ≤ c.rr := hz
  rw [(chart_x_eq_norm c)]; nlinarith

/-- The region lies in `0 < x < (1 + λ₂) η`. -/
theorem chart_x_lt_of_mem_region {z : E3} (hz : z ∈ c.ch.region) :
    0 < c.ch.x z ∧ c.ch.x z < (1 + K.l₂) * c.η := by
  obtain ⟨h0, h2⟩ := hz
  have h1 := norm_add_le (Ψ c.O c.rr c.d c.η z) (c.d • PolarCapScatChart3D.x₀ c.O c.rr)
  rw [(chart_norm_dx₀ c)] at h1
  refine ⟨h0, ?_⟩
  rw [(chart_x_eq_norm c)]; nlinarith

/-- The frame derivatives of `x`: `dx(V₀) = x²`, `dx(V_i) = 0`. -/
theorem chart_fderiv_x_frame (z : E3) (i : Fin 3) :
    fderiv ℝ (xc c.rr c.d c.η) z (c.ch.frame z i) = if i = 0 then c.ch.x z ^ 2 else 0 := by
  rw [PolarCapScatChart3D.fderiv_xc]
  show PolarCapScatChart3D.ρc c.rr c.d c.η z * PolarCapScatChart3D.frame c.rr c.d c.η z i 0 = _
  rw [PolarCapScatChart3D.frame_apply]
  have hρ := PolarCapScatChart3D.ρc_pos c.s₀_pos z
  by_cases hi : i = 0
  · subst hi
    simp only [ite_true, PolarCapScatChart3D.scale]
    rw [(chart_x_eq c)]; field_simp
  · simp [hi, Ne.symm hi]

/-- **The cutoff `χ = σ((x - a)/b)`** of the chart, with `a = η + λ_t η/3` and `b = λ_t η/3`:
smooth, in `[0, 1]`, `0` on `{x ≤ a}`, `1` on `{x ≥ a + b}`, flat off `[a, a + b]`, and with
frame derivatives `≤ D (1 + λ₂)² η² / b` on the region, where `|σ'| ≤ D`. -/
theorem chart_exists_cutoff {D : ℝ} (hD : ∀ t, ‖deriv Real.smoothTransition t‖ ≤ D) :
    ∃ χ : E3 → ℝ, ContDiff ℝ ∞ χ ∧ (∀ z, |χ z| ≤ 1) ∧
      (∀ z, c.ch.x z ≤ c.η + K.lt * c.η / 3 → χ z = 0) ∧
      (∀ z, c.η + K.lt * c.η / 3 + K.lt * c.η / 3 ≤ c.ch.x z → χ z = 1) ∧
      (∀ z, (c.ch.x z < c.η + K.lt * c.η / 3 ∨
        c.η + K.lt * c.η / 3 + K.lt * c.η / 3 < c.ch.x z) → fderiv ℝ χ z = 0) ∧
      ∀ z ∈ c.ch.region, ∀ i, |fderiv ℝ χ z (c.ch.frame z i)| ≤
        D * ((1 + K.l₂) * c.η) ^ 2 / (K.lt * c.η / 3) := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff (n := ⊤)
  have hη := c.η_pos
  have hlt := K.lt_pos
  set a : ℝ := c.η + K.lt * c.η / 3 with hadef
  set b : ℝ := K.lt * c.η / 3 with hbdef
  have hb : 0 < b := by positivity
  set u : E3 → ℝ := fun z => b⁻¹ * (c.ch.x z - a) with hudef
  have hu : ContDiff ℝ ∞ u :=
    contDiff_const.mul ((PolarCapScatChart3D.contDiff_xc).sub contDiff_const)
  have hfdχ : ∀ z, fderiv ℝ (fun z => σ (u z)) z =
      deriv σ (u z) • (b⁻¹ • fderiv ℝ (xc c.rr c.d c.η) z) := by
    intro z
    have hxd : HasFDerivAt (xc c.rr c.d c.η) (fderiv ℝ (xc c.rr c.d c.η) z) z :=
      ((PolarCapScatChart3D.contDiff_xc (n := 1)).differentiable one_ne_zero z).hasFDerivAt
    have hud : HasFDerivAt u (b⁻¹ • fderiv ℝ (xc c.rr c.d c.η) z) z :=
      (hxd.sub_const a).const_mul b⁻¹
    have hσd : HasDerivAt σ (deriv σ (u z)) (u z) :=
      ((hσ.differentiable (by simp)) (u z)).hasDerivAt
    exact (hσd.comp_hasFDerivAt z hud).fderiv
  refine ⟨fun z => σ (u z), hσ.comp hu, fun z => abs_le.2
    ⟨by linarith [Real.smoothTransition.nonneg (u z)], Real.smoothTransition.le_one _⟩,
    fun z hz => Real.smoothTransition.zero_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hb.le) (by linarith)), fun z hz => ?_,
    fun z hz => ?_, fun z hz i => ?_⟩
  · refine Real.smoothTransition.one_of_one_le ?_
    show 1 ≤ b⁻¹ * (c.ch.x z - a)
    rw [← inv_mul_cancel₀ hb.ne']
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.2 hb.le)
  · rw [hfdχ, deriv_smoothTransition_eq_zero, zero_smul]
    rcases hz with hz | hz
    · left; exact mul_neg_of_pos_of_neg (inv_pos.2 hb) (by linarith)
    · right
      show 1 < b⁻¹ * (c.ch.x z - a)
      rw [← inv_mul_cancel₀ hb.ne']
      exact mul_lt_mul_of_pos_left (by linarith) (inv_pos.2 hb)
  · obtain ⟨h0, h1⟩ := (chart_x_lt_of_mem_region c) hz
    rw [hfdχ, ContinuousLinearMap.smul_apply, ContinuousLinearMap.smul_apply,
      (chart_fderiv_x_frame c),
      smul_eq_mul, smul_eq_mul]
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      have hsq : c.ch.x z ^ 2 ≤ ((1 + K.l₂) * c.η) ^ 2 := pow_le_pow_left₀ h0.le h1.le 2
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b⁻¹ * c.ch.x z ^ 2)]
      calc |deriv σ (u z)| * (b⁻¹ * c.ch.x z ^ 2) ≤ D * (b⁻¹ * ((1 + K.l₂) * c.η) ^ 2) := by
            gcongr
            simpa using hD (u z)
        _ = D * ((1 + K.l₂) * c.η) ^ 2 / b := by field_simp
    · simp only [hi, ite_false, mul_zero, abs_zero]
      have := K.l₂_pos
      positivity

end Chart

/-! ## The slab bound -/

/-- **The slab bound `CTInstanceDsF` from the outer Poincaré estimate.** The cutoff
`χ = σ((x - a)/b)` (`ChartAt.exists_cutoff`) has frame derivatives `≤ k η`
(`V₀ = x² ∂_x`, `x < (1 + λ₂) η`); the IMS identity for the solenoidal `p`
(`lintegral_cut_eq`) gives `‖dsF (χ v₂)‖² = ‖sym(dχ ⊗ v₂)‖² ≤ 9 k² η² ∫_{x > η} ‖v₂‖²`, and with
the outer Poincaré estimate this absorbs for `η ≤ η₁'` (`slab_absorb`); `C = 3 CP`. -/
theorem ctInstanceDsF_of_outerPoincare {K : ChartClass} (h : OuterPoincareDsF K) :
    CTInstanceDsF K := by
  obtain ⟨η₁, hη₁, F₀, CP, hCP, hP⟩ := h
  obtain ⟨D, hD⟩ := exists_deriv_smoothTransition_le
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hlt := K.lt_pos
  have hl₂ := K.l₂_pos
  set k : ℝ := 3 * D * (1 + K.l₂) ^ 2 / K.lt with hkdef
  have hk0 : 0 ≤ k := by positivity
  refine ⟨min η₁ (1 / ((9 * k + 1) * (2 * (CP + 1)))), lt_min hη₁ (by positivity), F₀,
    fun F hF ψ₀ hψ₀ => ⟨3 * CP, by positivity, ?_⟩⟩
  intro c hc w v₂ p hw hv hp hsol
  have hη := c.η_pos
  obtain ⟨χ, hχ, hχ1, hχ0, hχone, hfd0, hA⟩ := (chart_exists_cutoff c) hD
  have hkη : D * ((1 + K.l₂) * c.η) ^ 2 / (K.lt * c.η / 3) = k * c.η := by
    rw [hkdef]; field_simp
  rw [hkη] at hA
  set a : ℝ := c.η + K.lt * c.η / 3 with hadef
  set b : ℝ := K.lt * c.η / 3 with hbdef
  set μ := c.ch.measureF K.r
  have hβ0 : ∀ z, (c.ch.x z < a ∨ a + b < c.ch.x z) → bterm c.ch χ v₂ z = 0 := by
    intro z hz
    simp only [bterm, hfd0 z hz, ContinuousLinearMap.zero_apply, Complex.ofReal_zero, zero_mul,
      ScatKorn3D.symD, add_zero, zero_div, toSym6, mul_zero]
    rfl
  -- solenoidality against `χ² w n`, supported in `{x ≥ a}`, away from `M`
  have hθsupp : tsupport (fun y => χ y * χ y) ⊆ {z | a ≤ c.ch.x z} := by
    refine closure_minimal (fun z hz => ?_) (isClosed_le continuous_const (chart_continuous_x c))
    by_contra hza
    exact hz (by simp only [hχ0 z (le_of_lt (not_le.1 hza)), mul_zero])
  have hsol' : ∀ n, ∫ z, ⟪p z, c.ch.dsF F (fun y => ((χ y * χ y : ℝ) : ℂ) • w n y) z⟫_ℂ ∂μ =
      0 := by
    intro n
    refine hsol _ (isTestField_smul c.ch (hχ.mul hχ) (hw n)) (Set.disjoint_left.2 ?_)
    intro z hz hzM
    have h2 := hθsupp ((tsupport_comp_subset Complex.ofReal_zero _)
      ((tsupport_smul_subset_left _ _) hz))
    have h3 := (chart_x_le_of_mem_M c) hzM
    simp only [Set.mem_ofPred_eq] at h2
    linarith [mul_pos hlt hη]
  have hIMS := lintegral_cut_eq F K.r hχ hχ1 (by positivity) hA hw hv hp hsol'
  -- the pieces of the absorption
  set E : Set E3 := {z | c.η < c.ch.x z} with hEdef
  have hE : MeasurableSet E := measurableSet_lt measurable_const (chart_continuous_x c).measurable
  have hdm : ∀ {φ : E3 → Vec3C}, c.ch.IsTestField φ → MemLp (c.ch.dsF F φ) 2 μ := fun hφ =>
    PotentialsDensity3D.memLp_dsF c.ch F K.r (hφ.1.of_le (by simp)) hφ.2.1 hφ.2.2
  have hv₂m : MemLp v₂ 2 μ := memLp_of_tendsto (fun n => memLp_testField K.r (hw n)) hv
  have hpm : MemLp p 2 μ := memLp_of_tendsto (fun n => hdm (hw n)) hp
  have hqm := memLp_of_tendsto (fun n => hdm (isTestField_smul c.ch hχ (hw n)))
    (tendsto_dsF_cut F K.r hχ hχ1 (by positivity) hA hw hv hp)
  have hq : ∫⁻ z, ‖(χ z : ℂ) • p z + bterm c.ch χ v₂ z‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal ((3 * (k * c.η)) ^ 2) * ∫⁻ z in E, ‖v₂ z‖ₑ ^ 2 ∂μ := by
    rw [hIMS, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hE]
    refine lintegral_mono_ae ?_
    filter_upwards [PotentialsCutoff3D.ae_mem_region c.ch K.r] with z hz
    by_cases hzE : z ∈ E
    · rw [indicator_of_mem hzE]
      have h1 := norm_bterm_le c.ch (hA z hz) v₂ (z := z)
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    · rw [indicator_of_notMem hzE]
      have hxz : c.ch.x z < a := by
        simp only [hEdef, Set.mem_ofPred_eq, not_lt] at hzE; linarith [mul_pos hlt hη]
      simp [hβ0 z (Or.inl hxz)]
  have hRM : MeasurableSet (c.ch.region \ c.M) :=
    c.ch.isOpen_region.measurableSet.diff (isClosed_le
      (continuous_norm.comp (PolarCapScatChart3D.contDiff_Ψ (n := 0)).continuous)
      continuous_const).measurableSet
  have hsplit : ∀ᵐ z ∂μ, E.indicator (fun z => ‖p z‖ₑ ^ 2) z ≤
      (c.ch.region \ c.M).indicator (fun z => ‖((c.psiX ψ₀ z : ℝ) : ℂ) • p z‖ₑ ^ 2) z +
        ‖(χ z : ℂ) • p z + bterm c.ch χ v₂ z‖ₑ ^ 2 := by
    filter_upwards [PotentialsCutoff3D.ae_mem_region c.ch K.r] with z hz
    by_cases hzE : z ∈ E
    · rw [indicator_of_mem hzE]
      simp only [hEdef, Set.mem_ofPred_eq] at hzE
      by_cases hab : c.ch.x z ≤ a + b
      · have hzRM : z ∈ c.ch.region \ c.M :=
          ⟨hz, fun hzM => by linarith [(chart_x_le_of_mem_M c) hzM]⟩
        rw [indicator_of_mem hzRM]
        have hψ : c.psiX ψ₀ z = 1 := by
          refine hψ₀.2.1 _ (div_nonpos_of_nonpos_of_nonneg ?_ (mul_pos K.lw_pos hη).le)
          rw [hbdef, hadef] at hab; linarith [mul_pos hlt hη]
        rw [hψ, Complex.ofReal_one, one_smul]
        exact le_self_add
      · have hqz : (χ z : ℂ) • p z + bterm c.ch χ v₂ z = p z := by
          simp only [hχone z (not_le.1 hab).le, hβ0 z (Or.inr (not_le.1 hab)),
            Complex.ofReal_one, one_smul, add_zero]
        rw [hqz]; exact le_add_self
    · rw [indicator_of_notMem hzE]; simp
  -- smallness for `η ≤ η₁'`
  have hη' : c.η ≤ 1 / ((9 * k + 1) * (2 * (CP + 1))) := hc.trans (min_le_right _ _)
  have hsq : (3 * (k * c.η)) ^ 2 ≤ 1 / (2 * (CP + 1)) := by
    rw [le_div_iff₀ (by positivity)] at hη'
    have h9 : (9 * k + 1) * c.η * (2 * (CP + 1)) ≤ 1 := by nlinarith
    have h0 : 0 ≤ 3 * (k * c.η) := by positivity
    have h3 : 3 * (k * c.η) * (2 * (CP + 1)) ≤ 1 := by nlinarith
    have h4 : 3 * (k * c.η) ≤ 1 := by nlinarith
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have htwo : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal 2⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  have hε : ENNReal.ofReal ((3 * (k * c.η)) ^ 2) ≤ 2⁻¹ := by
    rw [htwo]
    refine ENNReal.ofReal_le_ofReal (hsq.trans ?_)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hCε : ENNReal.ofReal CP * ENNReal.ofReal ((3 * (k * c.η)) ^ 2) ≤ 2⁻¹ := by
    rw [← ENNReal.ofReal_mul hCP, htwo]
    refine ENNReal.ofReal_le_ofReal ?_
    calc CP * (3 * (k * c.η)) ^ 2 ≤ CP * (1 / (2 * (CP + 1))) :=
          mul_le_mul_of_nonneg_left hsq hCP
      _ ≤ 2⁻¹ := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  -- the slab
  have hslab : c.slab ⊆ E ∩ {z | a + b < c.ch.x z} := by
    rintro z ⟨-, h1, -⟩
    refine ⟨?_, ?_⟩
    · show c.η < c.ch.x z; linarith [mul_pos hlt hη]
    · show a + b < c.ch.x z; rw [hadef, hbdef]; linarith [mul_pos hlt hη]
  have hslabm : MeasurableSet c.slab :=
    c.ch.isOpen_region.measurableSet.inter
      ((measurableSet_le measurable_const (chart_continuous_x c).measurable).inter
        (measurableSet_le (chart_continuous_x c).measurable measurable_const))
  refine slab_absorb hCP hE hRM hv₂m hpm.aestronglyMeasurable hqm.aestronglyMeasurable hq
    (hP F hF c (hc.trans (min_le_left _ _)) w v₂ p hw hv hp) hsplit hslabm
    (hslab.trans inter_subset_left) (fun z hz => ?_) hε hCε
  have h := (hslab hz).2
  simp only [Set.mem_ofPred_eq] at h
  simp only [hχone z h.le, hβ0 z (Or.inr h), Complex.ofReal_one, one_smul, add_zero]

end MathlibExt.Analysis.Scattering.CollarDecayDsF3D
