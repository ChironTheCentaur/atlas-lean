/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ClosedRangePot3D
public import MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
public import MathlibExt.Analysis.Scattering.UCOnTau3D
public import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

/-!
# The `Dom` frame gradient is a weak gradient (bridge #1712 → #1718)

`ClosedRangePot3D.polar_dom_grad` gives every `x ∈ Dom` a frame gradient `g ∈ L²(μ_r)`
(`IsDomGrad`). The layer stripping of #1718 (`hadm`) takes admissibility `AdmOn U` in the
Lebesgue sense: locally integrable components with a weak (Euclidean) gradient. This file joins
the two.

* `ae_region_of_ae`: `μ_r`-a.e. statements hold Lebesgue-a.e. on the region.
* `lintegral_le_eLpNorm`: on a compact `K` in the region, `∫_K ‖f‖ dz ≤ C ‖f‖_{L²(μ_r)}`.
* `l1loc_of_tendsto`: `L²(μ_r)` convergence gives `L¹_loc` convergence on open `U ⊆ region`.
* `eucGrad θ g j = Σᵢ θⁱ ⊗ g_{ij}`: the Euclidean gradient recovered with a coframe `θ`.
* `admOn_of_isDomGrad` (**the bridge**): if `IsDomGrad x g` and `θ` is a continuous coframe on an
  open `U ⊆ region`, then `z ↦ (x.1 z, eucGrad θ g · z)` is `AdmOn U`.
* `polar_dom_admOn`: on the polar chart (coframe `polarCoframe`, `U = region`), under
  `polar_dom_grad`'s hypotheses every `x ∈ Dom` has such a `g` with `‖g‖ ≤ √K ‖x.2‖`.

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy (J. Anal.
Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.DomGradWeak3D

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.ClosedRangePot3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.CollarPoincareDensity3D
open MathlibExt.Analysis.Scattering.UCOnTau3D

variable {ch : ScatChart} {r : ℝ}

/-! ## From `μ_r` to Lebesgue measure on compacts of the region -/

/-- `μ_r`-a.e. statements hold Lebesgue-a.e. on the region. -/
lemma ae_region_of_ae {P : E3 → Prop} (h : ∀ᵐ z ∂ch.measureF r, P z) :
    ∀ᵐ z, z ∈ ch.region → P z := by
  rw [ScatChart.measureF,
    ae_withDensity_iff (ch.measurable_dens r).coe_nnreal_ennreal] at h
  filter_upwards [h] with z hz hzr
  apply hz
  have hw : 0 < ch.weight r z := Real.rpow_pos_of_pos (ch.x_pos z hzr) _
  rw [ScatChart.dens, Set.indicator_of_mem hzr]
  simpa using hw

lemma continuousOn_weight : ContinuousOn (ch.weight r) ch.region :=
  ch.contDiffOn_x.continuousOn.rpow_const fun z hz => Or.inl (ch.x_pos z hz).ne'

/-- A `μ_r`-a.e. strongly measurable function is a.e. strongly measurable for Lebesgue measure on
a measurable subset of the region. -/
lemma aesm_restrict {E : Type*} [NormedAddCommGroup E] {f : E3 → E}
    (hf : AEStronglyMeasurable f (ch.measureF r)) {K : Set E3} (hK : MeasurableSet K)
    (hKr : K ⊆ ch.region) : AEStronglyMeasurable f (volume.restrict K) :=
  ⟨hf.mk f, hf.stronglyMeasurable_mk, (ae_restrict_iff' hK).2
    ((ae_region_of_ae hf.ae_eq_mk).mono fun _ hz hzK => hz (hKr hzK))⟩

/-- On a compact `K` in the region, the Lebesgue `L¹(K)` norm is bounded by the `L²(μ_r)` norm. -/
lemma lintegral_le_eLpNorm (E : Type*) [NormedAddCommGroup E] {K : Set E3} (hK : IsCompact K)
    (hKr : K ⊆ ch.region) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ f : E3 → E, AEStronglyMeasurable f (ch.measureF r) →
      ∫⁻ z in K, ‖f z‖ₑ ≤ C * eLpNorm f 2 (ch.measureF r) := by
  have hwK : ContinuousOn (ch.weight r) K := continuousOn_weight.mono hKr
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (hwK.inv₀ fun z hz => (Real.rpow_pos_of_pos (ch.x_pos z (hKr hz)) _).ne')
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hwK
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hνK : ch.measureF r K ≠ ∞ := by
    rw [ScatChart.measureF, withDensity_apply _ hKm]
    refine ne_top_of_le_ne_top (b := ∫⁻ _ in K, ENNReal.ofReal M) ?_ ?_
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
    · refine setLIntegral_mono measurable_const fun z hz => ?_
      rw [ScatChart.dens, Set.indicator_of_mem (hKr hz)]
      change ENNReal.ofReal (ch.weight r z) ≤ _
      exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z hz))
  set e : ℝ := 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal
  have he : 0 ≤ e := by simp [e]; norm_num
  refine ⟨ENNReal.ofReal B * ch.measureF r K ^ e,
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg he hνK),
    fun f hf => ?_⟩
  have h1 : ∫⁻ z in K, ‖f z‖ₑ ≤ ENNReal.ofReal B * ∫⁻ z, ‖f z‖ₑ ∂((ch.measureF r).restrict K) := by
    rw [ScatChart.measureF, restrict_withDensity hKm,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _
        (ch.measurable_dens r).coe_nnreal_ennreal (Eventually.of_forall fun _ => by simp),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono_ae' hKm (Eventually.of_forall fun z hz => ?_) |>.trans_eq' rfl
    have hw : 0 < ch.weight r z := Real.rpow_pos_of_pos (ch.x_pos z (hKr hz)) _
    have hBz : (ch.weight r z)⁻¹ ≤ B := (le_abs_self _).trans (by simpa using hB z hz)
    have h1B : 1 ≤ B * ch.weight r z := by
      rw [inv_le_iff_one_le_mul₀' hw] at hBz; linarith
    simp only [Pi.mul_apply, ScatChart.dens, Set.indicator_of_mem (hKr hz)]
    change ‖f z‖ₑ ≤ ENNReal.ofReal B * (ENNReal.ofReal (ch.weight r z) * ‖f z‖ₑ)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB z hz)
    rw [← mul_assoc, ← ENNReal.ofReal_mul hB0]
    calc ‖f z‖ₑ = 1 * ‖f z‖ₑ := (one_mul _).symm
      _ ≤ ENNReal.ofReal (B * ch.weight r z) * ‖f z‖ₑ := by
        gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal h1B
  have h2 : ∫⁻ z, ‖f z‖ₑ ∂((ch.measureF r).restrict K) ≤
      eLpNorm f 2 (ch.measureF r) * ch.measureF r K ^ e := by
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
      (hf.restrict (s := K))
    rw [← eLpNorm_one_eq_lintegral_eNorm hf.restrict]
    refine h.trans ?_
    rw [Measure.restrict_apply_univ]
    exact mul_le_mul_of_nonneg_right
      (eLpNorm_mono_measure f Measure.restrict_le_self) zero_le
  calc ∫⁻ z in K, ‖f z‖ₑ
        ≤ ENNReal.ofReal B * (eLpNorm f 2 (ch.measureF r) * ch.measureF r K ^ e) :=
        h1.trans (by gcongr)
    _ = ENNReal.ofReal B * ch.measureF r K ^ e * eLpNorm f 2 (ch.measureF r) := by ring


/-- The `L¹(K)` norm of anything pointwise dominated on `K` by an `L²(μ_r)` function. -/
lemma lintegral_le_of_le (E E' : Type*) [NormedAddCommGroup E] [NormedAddCommGroup E']
    {K : Set E3} (hK : IsCompact K) (hKr : K ⊆ ch.region) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (f : E3 → E) (h : E3 → E') (c : ℝ), 0 ≤ c →
      AEStronglyMeasurable h (ch.measureF r) → (∀ᵐ z, z ∈ K → ‖f z‖ ≤ c * ‖h z‖) →
      ∫⁻ z in K, ‖f z‖ₑ ≤ ENNReal.ofReal c * (C * eLpNorm h 2 (ch.measureF r)) := by
  obtain ⟨C, hC, hCb⟩ := lintegral_le_eLpNorm (r := r) E' hK hKr
  refine ⟨C, hC, fun f h c hc hh hle => ?_⟩
  calc ∫⁻ z in K, ‖f z‖ₑ ≤ ∫⁻ z in K, ENNReal.ofReal c * ‖h z‖ₑ := by
        refine lintegral_mono_ae ((ae_restrict_iff' hK.isClosed.measurableSet).2
          (hle.mono fun z hz hzK => ?_))
        rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul hc]
        exact ENNReal.ofReal_le_ofReal (hz hzK)
    _ = ENNReal.ofReal c * ∫⁻ z in K, ‖h z‖ₑ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal c * (C * eLpNorm h 2 (ch.measureF r)) := by gcongr; exact hCb h hh

/-- **`L²(μ_r)` convergence gives `L¹_loc` convergence** on an open `U` in the region, for anything
dominated on each compact by a multiple of the `L²` difference. -/
lemma l1loc_of_tendsto {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {U : Set E3} (hUr : U ⊆ ch.region) {fs : ℕ → Lp E' 2 (ch.measureF r)}
    {f : Lp E' 2 (ch.measureF r)} (hlim : Tendsto fs atTop (𝓝 f)) {w : ℕ → E3 → E}
    {w₀ : E3 → E} (hw : ∀ K ⊆ U, IsCompact K → ∃ c : ℝ, 0 ≤ c ∧
      ∀ n, ∀ᵐ z, z ∈ K → ‖w n z - w₀ z‖ ≤ c * ‖fs n z - f z‖) :
    L1locTendsto w w₀ U := by
  intro K hKU hK
  obtain ⟨C, hC, hb⟩ := lintegral_le_of_le (r := r) E E' hK (hKU.trans hUr)
  obtain ⟨c, hc, hcK⟩ := hw K hKU hK
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm' fs f).1 hlim
  have hlim2 : Tendsto (fun n => ENNReal.ofReal c *
      (C * eLpNorm (⇑(fs n) - ⇑f) 2 (ch.measureF r))) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ht (Or.inr hC))
      (Or.inr ENNReal.ofReal_ne_top) (a := ENNReal.ofReal c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim2 (fun _ => bot_le)
    fun n => ?_
  exact hb _ _ c hc ((Lp.aestronglyMeasurable (fs n)).sub (Lp.aestronglyMeasurable f)) (hcK n)

/-- Local integrability on an open `U` in the region, for anything dominated on each compact by a
multiple of an `L²(μ_r)` function. -/
lemma locallyIntegrableOn_of_le {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E']
    {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region) {f : E3 → E}
    (hf : ∀ K ⊆ U, IsCompact K → AEStronglyMeasurable f (volume.restrict K)) {h : E3 → E'}
    (hh : MemLp h 2 (ch.measureF r))
    (hle : ∀ K ⊆ U, IsCompact K → ∃ c : ℝ, 0 ≤ c ∧ ∀ᵐ z, z ∈ K → ‖f z‖ ≤ c * ‖h z‖) :
    LocallyIntegrableOn f U := by
  rw [locallyIntegrableOn_iff hU.isLocallyClosed]
  intro K hKU hK
  obtain ⟨C, hC, hb⟩ := lintegral_le_of_le (r := r) E E' hK (hKU.trans hUr)
  obtain ⟨c, hc, hcK⟩ := hle K hKU hK
  refine ⟨hf K hKU hK, ?_⟩
  exact (hb f h c hc hh.aestronglyMeasurable hcK).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top hC.lt_top hh.eLpNorm_lt_top))

/-! ## The Euclidean gradient from a frame gradient -/

/-- `ℂ^(3×3)`, where frame gradients live. -/
abbrev GradT := EuclideanSpace ℂ (Fin 3 × Fin 3)

/-- At one point: `Σᵢ θⁱ ⊗ a_{ij}`. -/
def eucGradAt (t : Fin 3 → (E3 →L[ℝ] ℝ)) (a : GradT) (j : Fin 3) : E3 →L[ℝ] ℂ :=
  ∑ i, (t i).smulRight (a (i, j))

/-- The Euclidean gradient of the `j`-th component recovered from a frame gradient `g` with a
coframe `θ`: `Gⱼ(z) = Σᵢ θⁱ(z) ⊗ g_{ij}(z)`. -/
def eucGrad (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (g : E3 → GradT) (j : Fin 3) (z : E3) :
    E3 →L[ℝ] ℂ :=
  eucGradAt (θ z) (g z) j

lemma norm_eucGradAt_sub_le (t : Fin 3 → (E3 →L[ℝ] ℝ)) (a b : GradT) (j : Fin 3) :
    ‖eucGradAt t a j - eucGradAt t b j‖ ≤ (∑ i, ‖t i‖) * ‖a - b‖ := by
  have e : eucGradAt t a j - eucGradAt t b j = ∑ i, (t i).smulRight ((a - b) (i, j)) := by
    simp only [eucGradAt, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ContinuousLinearMap.ext fun u => ?_
    simp [smul_sub]
  rw [e, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  gcongr
  exact PiLp.norm_apply_le _ _

lemma norm_eucGradAt_le (t : Fin 3 → (E3 →L[ℝ] ℝ)) (a : GradT) (j : Fin 3) :
    ‖eucGradAt t a j‖ ≤ (∑ i, ‖t i‖) * ‖a‖ := by
  have h0 : eucGradAt t 0 j = 0 := by simp [eucGradAt]
  simpa [h0] using norm_eucGradAt_sub_le t a 0 j

/-- With a coframe, the Euclidean derivative of a `C¹` component is `eucGrad` of `gradVec`. -/
lemma fderiv_eq_eucGrad {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} {U : Set E3} (hθ : IsCoframe ch θ U)
    (v : E3 → Vec3C) (j : Fin 3) {z : E3} (hz : z ∈ U) :
    fderiv ℝ (fun y => v y j) z = eucGrad θ (gradVec ch v) j z := by
  refine ContinuousLinearMap.ext fun u => ?_
  conv_lhs => rw [hθ.span z hz u]
  simp [eucGrad, eucGradAt, gradVec, ScatChart.frameD, map_sum, map_smul]

/-! ## The bridge -/

/-- The weak field of `x ∈ Dom` with frame gradient `g`: components `x.1`, gradients
`eucGrad θ g`. -/
def domField (θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)) (x : ch.L2F1 r × ch.L2F r)
    (g : Lp GradT 2 (ch.measureF r)) : E3 → WField :=
  fun z => ((x.1 : E3 → Vec3C) z, fun j => eucGrad θ (⇑g) j z)

/-- **The bridge (REVIEW_1718, join 4).** If `g` is a frame gradient of `x ∈ Dom` (`IsDomGrad`)
and `θ` is a continuous coframe of the chart on an open `U ⊆ region`, then `x.1` is admissible on
`U` with weak gradient `eucGrad θ g`: locally integrable components and gradients, related weakly
(`AdmOn U`, what #1718's `hadm` takes). -/
theorem admOn_of_isDomGrad {F : ℝ} {x : ch.L2F1 r × ch.L2F r} {g : Lp GradT 2 (ch.measureF r)}
    (hg : IsDomGrad ch F r x g) {U : Set E3} (hU : IsOpen U) (hUr : U ⊆ ch.region)
    {θ : E3 → Fin 3 → (E3 →L[ℝ] ℝ)} (hθ : IsCoframe ch θ U)
    (hθc : ∀ i, ContinuousOn (fun z => θ z i) U) : AdmOn U (domField θ x g) := by
  obtain ⟨xs, vs, gs, hs, hxl, hgl⟩ := hg
  have hKm : ∀ {K : Set E3}, IsCompact K → MeasurableSet K := fun hK => hK.isClosed.measurableSet
  have hθb : ∀ K ⊆ U, IsCompact K → ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ K, ∑ i, ‖θ z i‖ ≤ c := by
    intro K hKU hK
    obtain ⟨c, hc⟩ := hK.exists_bound_of_continuousOn
      (continuousOn_finsetSum _ fun i _ => ((hθc i).mono hKU).norm)
    exact ⟨max c 0, le_max_right _ _, fun z hz =>
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hc z hz).trans (le_max_left _ _))⟩
  have hx1 : Tendsto (fun n => (xs n).1) atTop (𝓝 x.1) := (continuous_fst.tendsto x).comp hxl
  have hv : ∀ n, ∀ᵐ z, z ∈ ch.region → ((xs n).1 : E3 → Vec3C) z = vs n z :=
    fun n => ae_region_of_ae (hs n).2.1
  have hgv : ∀ n, ∀ᵐ z, z ∈ ch.region → (gs n : E3 → GradT) z = gradVec ch (vs n) z :=
    fun n => ae_region_of_ae (hs n).2.2.2
  intro j
  have hcomp : Continuous fun v : Vec3C => v j := by fun_prop
  have hcd : ∀ n, ContDiff ℝ 1 fun z => vs n z j :=
    fun n => (ScatPoincare3D.test_comp (hs n).1 j).1
  have hw₀ : LocallyIntegrableOn (fun z => (x.1 : E3 → Vec3C) z j) U := by
    refine locallyIntegrableOn_of_le (r := r) hU hUr (fun K hKU hK => ?_) (Lp.memLp x.1)
      fun K _ _ => ⟨1, zero_le_one, Eventually.of_forall fun z _ => ?_⟩
    · exact aesm_restrict (hcomp.comp_aestronglyMeasurable (Lp.aestronglyMeasurable x.1))
        (hKm hK) (hKU.trans hUr)
    · rw [one_mul]; exact PiLp.norm_apply_le _ _
  have hG₀ : LocallyIntegrableOn (fun z => eucGrad θ (⇑g) j z) U := by
    refine locallyIntegrableOn_of_le (r := r) hU hUr (fun K hKU hK => ?_) (Lp.memLp g)
      fun K hKU hK => ?_
    · change AEStronglyMeasurable (fun z => ∑ i, (θ z i).smulRight (g z (i, j))) _
      refine Finset.aestronglyMeasurable_fun_sum _ fun i _ => ?_
      have hgc : Continuous fun a : GradT => a (i, j) := by fun_prop
      exact (ContinuousLinearMap.smulRightL ℝ E3 ℂ).aestronglyMeasurable_comp₂
        (((hθc i).mono hKU).aestronglyMeasurable (hKm hK))
        (aesm_restrict (hgc.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)) (hKm hK)
          (hKU.trans hUr))
    · obtain ⟨c, hc, hcb⟩ := hθb K hKU hK
      exact ⟨c, hc, Eventually.of_forall fun z hz => (norm_eucGradAt_le _ _ _).trans
        (mul_le_mul_of_nonneg_right (hcb z hz) (norm_nonneg _))⟩
  refine ⟨hw₀, hG₀, ?_⟩
  refine hasWeakGradOn_of_tendsto (w := fun n z => vs n z j)
    (G := fun n z => fderiv ℝ (fun y => vs n y j) z)
    (fun n => (hcd n).continuous.locallyIntegrable.locallyIntegrableOn _)
    (fun n => ((hcd n).continuous_fderiv one_ne_zero).locallyIntegrable.locallyIntegrableOn _)
    hw₀ hG₀ (fun n => hasWeakGradOn_of_contDiff (hcd n) U) ?_ ?_
  · refine l1loc_of_tendsto (r := r) hUr hx1 fun K hKU _ => ⟨1, zero_le_one, fun n =>
      (hv n).mono fun z hz hzK => ?_⟩
    rw [one_mul, ← hz (hUr (hKU hzK))]
    calc ‖((xs n).1 : E3 → Vec3C) z j - (x.1 : E3 → Vec3C) z j‖
        = ‖(((xs n).1 : E3 → Vec3C) z - (x.1 : E3 → Vec3C) z) j‖ := by simp
      _ ≤ _ := PiLp.norm_apply_le _ _
  · refine l1loc_of_tendsto (r := r) hUr hgl fun K hKU hK => ?_
    obtain ⟨c, hc, hcb⟩ := hθb K hKU hK
    refine ⟨c, hc, fun n => (hgv n).mono fun z hz hzK => ?_⟩
    change ‖fderiv ℝ (fun y => vs n y j) z - eucGradAt (θ z) (g z) j‖ ≤ _
    rw [fderiv_eq_eucGrad hθ (vs n) j (hKU hzK), eucGrad, ← hz (hUr (hKU hzK))]
    exact (norm_eucGradAt_sub_le _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (hcb z hzK) (norm_nonneg _))

/-! ## The polar cap chart -/

section Polar

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (xc s₀ polarCapChart Form3D)
open MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D (polarCoframe isCoframe_polarCapChart
  contDiffOn_polarCoframe)

variable {O : E3 ≃ₗᵢ[ℝ] E3} {rr d η η₂ : ℝ} {Gm : Form3D} {hs : 0 < s₀ rr d η}
  {hGm : ThinCapDefs3D.SmoothMetric Gm}

/-- **The Dom gradient is admissible on the polar cap.** Under `polar_dom_grad`'s hypotheses every
`x ∈ Dom` has a frame gradient `g` with `‖g‖ ≤ √K ‖x.2‖`, and `x.1` is `AdmOn region` with weak
gradient `eucGrad polarCoframe g`. This instantiates #1718's `hadm` for 5d's `v₂ ∈ Dom`. -/
theorem polar_dom_admOn (hd : 0 < d) (hr : 0 < rr) (hη₂ : 0 ≤ η₂)
    (hc : (rr + η₂) ^ 2 < s₀ rr d η ^ 2 + d ^ 2 * rr ^ 2) (r : ℝ) :
    ∃ F₀ > 0, ∀ F ≥ F₀, ∀ R ≥ 1, ∃ K : ℝ, 0 ≤ K ∧ ∀ ξ : ℝ, 136 * R * ξ ≤ 1 →
      (∀ z ∈ (polarCapChart O rr d η η₂ Gm hs hGm).region, xc rr d η z ≤ ξ) →
      ∀ x ∈ Dom (polarCapChart O rr d η η₂ Gm hs hGm) F r,
        ∃ g, IsDomGrad (polarCapChart O rr d η η₂ Gm hs hGm) F r x g ∧ ‖g‖ ≤ √K * ‖x.2‖ ∧
          AdmOn (polarCapChart O rr d η η₂ Gm hs hGm).region
            (domField (polarCoframe rr d η) x g) := by
  obtain ⟨F₀, hF₀, h⟩ := polar_dom_grad (O := O) (Gm := Gm) (hs := hs) (hGm := hGm)
    hd hr hη₂ hc r
  refine ⟨F₀, hF₀, fun F hF R hR => ?_⟩
  obtain ⟨K, hK, hK'⟩ := h F hF R hR
  refine ⟨K, hK, fun ξ hξ hreg x hx => ?_⟩
  obtain ⟨⟨g, hg, hb⟩, _⟩ := hK' ξ hξ hreg x hx
  exact ⟨g, hg, hb, admOn_of_isDomGrad hg (polarCapChart O rr d η η₂ Gm hs hGm).isOpen_region
    subset_rfl isCoframe_polarCapChart fun i => (contDiffOn_polarCoframe (n := 0) i).continuousOn⟩

end Polar

end MathlibExt.Analysis.Scattering.DomGradWeak3D
