/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugePot3D
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DistLEIntegral
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# MS8a-G2: the shell bound (Hardy along rays)

For a `C¹` function `ψ` on `ℝ³` that tends to `0` along every ray and `0 < a ≤ b < c`,

`∫_{b < |x| < c} |ψ|² ≤ (c² − b²)/2 · ∫_{|x| > a} ‖Dψ‖²` (`lintegral_shell_le`).

On a ray, `|ψ(ru)| ≤ ∫_r^∞ ‖Dψ(tu)‖ dt` (`enorm_le_lintegral_deriv`), Cauchy–Schwarz with the
weight `t²` gives `|ψ(ru)|² ≤ r⁻¹ ∫_r^∞ t² ‖Dψ(tu)‖² dt` (`sq_lintegral_Ioi_le`), and polar
coordinates (`lintegral_polar3`) put the rays back together. Only the gradient OUTSIDE `B_a`
enters, which is where `H = 0`, so there `∇ψ_S = −(H − ∇ψ_S)`.

The finite gauge `ψ_S` tends to `0` along rays (`tendsto_habPsiC_ray`): each piece is an `L¹`
function convolved with a Schwartz kernel.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

open MeasureTheory Set Filter Real Topology
open scoped ENNReal LineDeriv SchwartzMap FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D

/-! ## 1. Polar coordinates -/

/-- The surface measure on `S² ⊂ ℝ³`. -/
noncomputable abbrev sph3 : Measure (Metric.sphere (0 : R3) 1) := (volume : Measure R3).toSphere

/-- `∫ H = ∫_{S²} ∫_0^∞ t² H(tu) dt dσ(u)`. -/
theorem lintegral_polar3 (H : R3 → ℝ≥0∞) (hH : Measurable H) :
    ∫⁻ k, H k = ∫⁻ u, (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) * H (t • (u : R3))) ∂sph3 := by
  have hmp := Measure.measurePreserving_homeomorphUnitSphereProd (volume : Measure R3)
  rw [finrank_euclideanSpace_fin] at hmp
  have hc : MeasurableSet ({0}ᶜ : Set R3) := (measurableSet_singleton 0).compl
  calc ∫⁻ k, H k = ∫⁻ k in ({0}ᶜ : Set R3), H k := by
        rw [restrict_compl_singleton]
    _ = ∫⁻ x : ({0}ᶜ : Set R3), H x ∂((volume : Measure R3).comap (↑)) :=
        (lintegral_subtype_comap hc _).symm
    _ = ∫⁻ p, H ((homeomorphUnitSphereProd R3).symm p)
          ∂((volume : Measure R3).toSphere.prod (Measure.volumeIoiPow 2)) := by
        rw [← hmp.lintegral_comp_emb (homeomorphUnitSphereProd R3).measurableEmbedding]
        simp
    _ = ∫⁻ u, (∫⁻ t, H ((t : ℝ) • (u : R3)) ∂(Measure.volumeIoiPow 2)) ∂sph3 := by
        rw [lintegral_prod]
        · rfl
        · exact (hH.comp (by fun_prop)).aemeasurable
    _ = _ := by
        refine lintegral_congr fun u ↦ ?_
        rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
          (f := fun r : Ioi (0 : ℝ) ↦ ENNReal.ofReal ((r : ℝ) ^ 2)) (by fun_prop)
          (g := fun t : Ioi (0 : ℝ) ↦ H ((t : ℝ) • (u : R3))) (hH.comp (by fun_prop))]
        exact lintegral_subtype_comap measurableSet_Ioi
          (fun t : ℝ ↦ ENNReal.ofReal (t ^ 2) * H (t • (u : R3)))

/-! ## 2. One ray -/

/-- A `C¹` function on `ℝ` that tends to `0` at `+∞` is bounded by the tail integral of its
derivative. -/
theorem enorm_le_lintegral_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 1 f)
    (hlim : Tendsto f atTop (𝓝 0)) (r : ℝ) :
    ‖f r‖ₑ ≤ ∫⁻ t in Ioi r, ‖deriv f t‖ₑ := by
  set L := ∫⁻ t in Ioi r, ‖deriv f t‖ₑ
  have hdc : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hstep : ∀ R, r ≤ R → ‖f r‖ₑ ≤ ‖f R‖ₑ + L := by
    intro R hR
    have h1 : ‖f R - f r‖ ≤ ∫ t in r..R, ‖deriv f t‖ :=
      norm_sub_le_integral_of_norm_deriv_le_of_le hR hf.continuous.continuousOn
        (hf.differentiable one_ne_zero).differentiableOn (Eventually.of_forall fun _ _ => le_rfl)
        (hdc.norm.intervalIntegrable r R)
    rw [intervalIntegral.integral_of_le hR] at h1
    have h2 : ‖f R - f r‖ₑ ≤ L := by
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      rw [ofReal_integral_eq_lintegral_ofReal
        ((hdc.norm.integrableOn_Icc (a := r) (b := R)).mono_set Ioc_subset_Icc_self)
        (Eventually.of_forall fun _ => norm_nonneg _)]
      refine (lintegral_mono_set Ioc_subset_Ioi_self).trans (le_of_eq ?_)
      exact lintegral_congr fun t => ofReal_norm _
    calc ‖f r‖ₑ = ‖f R - (f R - f r)‖ₑ := by rw [sub_sub_cancel]
      _ ≤ ‖f R‖ₑ + ‖f R - f r‖ₑ := eNorm_sub_le
      _ ≤ ‖f R‖ₑ + L := by gcongr
  have ht : Tendsto (fun R => ‖f R‖ₑ + L) atTop (𝓝 (0 + L)) := by
    have := (continuous_eNorm.tendsto (0 : ℂ)).comp hlim
    rw [eNorm_zero] at this
    exact this.add tendsto_const_nhds
  rw [zero_add] at ht
  exact ge_of_tendsto ht ((eventually_ge_atTop r).mono fun R hR => hstep R hR)

/-- The derivative along a ray. -/
theorem hasDerivAt_ray {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) (u : R3) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ψ (s • u)) (fderiv ℝ ψ (t • u) u) t := by
  have h := ((hψ.differentiable one_ne_zero) (t • u)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const u)
  simp only [one_smul] at h
  exact h

theorem enorm_ray_le {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ) {u : R3} (hu : ‖u‖ = 1)
    (hlim : Tendsto (fun t : ℝ => ψ (t • u)) atTop (𝓝 0)) (r : ℝ) :
    ‖ψ (r • u)‖ₑ ≤ ∫⁻ t in Ioi r, ‖fderiv ℝ ψ (t • u)‖ₑ := by
  have hf : ContDiff ℝ 1 (fun s : ℝ => ψ (s • u)) :=
    hψ.comp (contDiff_id.smul contDiff_const)
  refine (enorm_le_lintegral_deriv hf hlim r).trans (lintegral_mono fun t => ?_)
  rw [(hasDerivAt_ray hψ u t).deriv]
  have := (fderiv ℝ ψ (t • u)).le_opNorm u
  rw [hu, mul_one] at this
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal this

/-! ## 3. Cauchy–Schwarz with the weight `t²` -/

theorem lintegral_Ioi_inv_sq {r : ℝ} (hr : 0 < r) :
    ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal r⁻¹ := by
  have hi : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi r) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hr
  have e : ∀ t ∈ Ioi r, ENNReal.ofReal (t ^ 2)⁻¹ = ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := hr.trans ht
    rw [Real.rpow_neg ht0.le, Real.rpow_two]
  rw [setLIntegral_congr_fun measurableSet_Ioi e,
    ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioi).mono fun t ht => Real.rpow_nonneg (hr.trans ht).le _),
    integral_Ioi_rpow_of_lt (by norm_num) hr]
  congr 1
  rw [show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  ring

theorem sq_lintegral_Ioi_le {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ t in Ioi r, g t) ^ 2 ≤
      ENNReal.ofReal r⁻¹ * ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ 2) * g t ^ 2 := by
  set w : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal t
  have hsplit : ∫⁻ t in Ioi r, g t =
      ∫⁻ t in Ioi r, ((fun t => (w t)⁻¹) * fun t => w t * g t) t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hr.trans ht
    simp only [Pi.mul_apply, w]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using ht0) ENNReal.ofReal_ne_top, one_mul]
  have hw : Measurable w := ENNReal.measurable_ofReal
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioi r)) Real.HolderConjugate.two_two
    (f := fun t => (w t)⁻¹) (g := fun t => w t * g t) hw.inv.aemeasurable (hw.mul hg).aemeasurable
  rw [← hsplit] at hH
  have hA : ∫⁻ t in Ioi r, (w t)⁻¹ ^ (2 : ℝ) = ENNReal.ofReal r⁻¹ := by
    rw [← lintegral_Ioi_inv_sq hr]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hr.trans ht
    simp only [w]
    rw [ENNReal.rpow_two, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow ht0.le,
      ENNReal.inv_pow]
  have hB : ∫⁻ t in Ioi r, (w t * g t) ^ (2 : ℝ) =
      ∫⁻ t in Ioi r, ENNReal.ofReal (t ^ 2) * g t ^ 2 := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hr.trans ht
    simp only [w]
    rw [ENNReal.rpow_two, mul_pow, ← ENNReal.ofReal_pow ht0.le]
  rw [hA, hB] at hH
  calc (∫⁻ t in Ioi r, g t) ^ 2
      ≤ ((ENNReal.ofReal r⁻¹) ^ (1 / 2 : ℝ) *
          (∫⁻ t in Ioi r, ENNReal.ofReal (t ^ 2) * g t ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

/-! ## 4. The shell bound -/

/-- **Shell bound (Hardy along rays).** For `ψ ∈ C¹` tending to `0` along every ray and
`0 < a ≤ b ≤ c`: `∫_{b<|x|<c} |ψ|² ≤ (c² − b²)/2 · ∫_{|x|>a} ‖Dψ‖²`. -/
theorem lintegral_shell_le {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hlim : ∀ u : R3, ‖u‖ = 1 → Tendsto (fun t : ℝ => ψ (t • u)) atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ‖fderiv ℝ ψ x‖ₑ ^ 2 := by
  have hb : 0 < b := ha.trans_le hab
  have hmS : MeasurableSet {x : R3 | b < ‖x‖ ∧ ‖x‖ < c} :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hmA : MeasurableSet {x : R3 | a < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have hψm : Measurable fun x => ‖ψ x‖ₑ ^ 2 := (hψ.continuous.measurable.eNorm).pow_const 2
  have hDc : Continuous (fderiv ℝ ψ) := hψ.continuous_fderiv one_ne_zero
  have hDm : Measurable fun x => ‖fderiv ℝ ψ x‖ₑ ^ 2 := (hDc.measurable.eNorm).pow_const 2
  rw [← lintegral_indicator hmS, ← lintegral_indicator hmA,
    lintegral_polar3 _ (hψm.indicator hmS), lintegral_polar3 _ (hDm.indicator hmA),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun u => ?_
  have hu : ‖(u : R3)‖ = 1 := by simp
  set J := ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ 2) * ‖fderiv ℝ ψ (t • (u : R3))‖ₑ ^ 2
  have hnorm : ∀ t : ℝ, 0 < t → ‖t • (u : R3)‖ = t := fun t ht => by
    rw [norm_smul, hu, mul_one, Real.norm_eq_abs, abs_of_pos ht]
  -- the right side is `(c² − b²)/2 · J`
  have hR : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
      {x : R3 | a < ‖x‖}.indicator (fun x => ‖fderiv ℝ ψ x‖ₑ ^ 2) (t • (u : R3)) = J := by
    rw [show J = ∫⁻ t in Ioi (0 : ℝ), (Ioi a).indicator
        (fun t => ENNReal.ofReal (t ^ 2) * ‖fderiv ℝ ψ (t • (u : R3))‖ₑ ^ 2) t from ?_]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      by_cases h : a < t
      · rw [indicator_of_mem (show t • (u : R3) ∈ {x : R3 | a < ‖x‖} by
          simp only [Set.mem_ofPred_eq, hnorm t ht]; exact h), indicator_of_mem (show t ∈ Ioi a from h)]
      · rw [indicator_of_notMem (show t • (u : R3) ∉ {x : R3 | a < ‖x‖} by
          simp only [Set.mem_ofPred_eq, hnorm t ht]; exact h),
          indicator_of_notMem (show t ∉ Ioi a from h), mul_zero]
    · rw [setLIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left ha.le]
  rw [hR]
  -- the left side
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ENNReal.ofReal (t ^ 2) *
      {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}.indicator (fun x => ‖ψ x‖ₑ ^ 2) (t • (u : R3)) ≤
        (Ioo b c).indicator (fun t => ENNReal.ofReal t) t * J := by
    intro t (ht : 0 < t)
    by_cases h : b < t ∧ t < c
    · rw [indicator_of_mem (show t • (u : R3) ∈ {x : R3 | b < ‖x‖ ∧ ‖x‖ < c} by
        simp only [Set.mem_ofPred_eq, hnorm t ht]; exact h), indicator_of_mem (show t ∈ Ioo b c from h)]
      have hray := enorm_ray_le hψ hu (hlim _ hu) t
      have hcs := sq_lintegral_Ioi_le ht
        (g := fun s => ‖fderiv ℝ ψ (s • (u : R3))‖ₑ)
        ((hDc.measurable.eNorm).comp (measurable_id.smul_const _))
      have hJ : ∫⁻ s in Ioi t, ENNReal.ofReal (s ^ 2) * ‖fderiv ℝ ψ (s • (u : R3))‖ₑ ^ 2 ≤ J :=
        lintegral_mono_set (Ioi_subset_Ioi (hab.trans h.1.le))
      calc ENNReal.ofReal (t ^ 2) * ‖ψ (t • (u : R3))‖ₑ ^ 2
          ≤ ENNReal.ofReal (t ^ 2) * (ENNReal.ofReal t⁻¹ * J) := by
            gcongr
            exact (pow_le_pow_left₀ zero_le hray 2).trans (hcs.trans (by gcongr))
        _ = ENNReal.ofReal t * J := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            field_simp
    · rw [indicator_of_notMem (show t • (u : R3) ∉ {x : R3 | b < ‖x‖ ∧ ‖x‖ < c} by
        simp only [Set.mem_ofPred_eq, hnorm t ht]; exact h), indicator_of_notMem
        (show t ∉ Ioo b c from h), mul_zero, zero_mul]
  refine (setLIntegral_mono' measurableSet_Ioi hpt).trans (le_of_eq ?_)
  rw [lintegral_mul_const _ (ENNReal.measurable_ofReal.indicator measurableSet_Ioo),
    setLIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_left.2 (Ioo_subset_Ioi_self.trans (Ioi_subset_Ioi hb.le))]
  congr 1
  have hi : IntegrableOn (fun t : ℝ => t) (Ioo b c) :=
    (continuous_id.integrableOn_Icc (a := b) (b := c)).mono_set Ioo_subset_Icc_self
  have hI := ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ => t) hi
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => hb.le.trans ht.1.le)
  rw [← hI, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hbc, integral_id]

/-! ## 5. The gradient in coordinates -/

theorem norm_clm_sq_le (L : R3 →L[ℝ] ℂ) :
    ‖L‖ ^ 2 ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ ^ 2 := by
  set S := ∑ j, ‖L (EuclideanSpace.single j 1)‖ ^ 2
  have hS : 0 ≤ S := by positivity
  have hb : ∀ v : R3, ‖L v‖ ≤ Real.sqrt S * ‖v‖ := by
    intro v
    have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
      ext i; simp [Pi.single_apply]
    have h1 : ‖L v‖ ≤ ∑ j, ‖v j‖ * ‖L (EuclideanSpace.single j 1)‖ := by
      conv_lhs => rw [hv]
      rw [map_sum]
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
      rw [map_smul, norm_smul]
    have h2 : (∑ j, ‖v j‖ * ‖L (EuclideanSpace.single j 1)‖) ^ 2 ≤ ‖v‖ ^ 2 * S := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have h3 : ‖L v‖ ^ 2 ≤ (Real.sqrt S * ‖v‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hS]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  have := L.opNorm_le_bound (Real.sqrt_nonneg S) hb
  calc ‖L‖ ^ 2 ≤ Real.sqrt S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = S := Real.sq_sqrt hS

theorem enorm_fderiv_sq_le (ψ : R3 → ℂ) (x : R3) :
    ‖fderiv ℝ ψ x‖ₑ ^ 2 ≤ ∑ j, ‖pd j ψ x‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  have e : ∑ j, ‖pd j ψ x‖ₑ ^ 2 = ENNReal.ofReal (∑ j, ‖pd j ψ x‖ ^ 2) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [e]
  exact ENNReal.ofReal_le_ofReal (norm_clm_sq_le _)

/-- **Shell bound with the coordinate gradient.** -/
theorem lintegral_shell_le_pd {ψ : R3 → ℂ} (hψ : ContDiff ℝ 1 ψ)
    (hlim : ∀ u : R3, ‖u‖ = 1 → Tendsto (fun t : ℝ => ψ (t • u)) atTop (𝓝 0))
    {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖ψ x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ∑ j, ‖pd j ψ x‖ₑ ^ 2 :=
  (lintegral_shell_le hψ hlim ha hab hbc).trans
    (by gcongr with x; exact enorm_fderiv_sq_le ψ x)

/-! ## 6. The finite gauge tends to `0` along rays -/

theorem convK_eq_integral_sub (K f : R3 → ℂ) (x : R3) :
    convK K f x = ∫ y, K (x - y) * f y := by
  rw [← integral_sub_left_eq_self (fun y => K (x - y) * f y) volume x]
  simp only [sub_sub_cancel]
  rfl

theorem tendsto_smul_sub_cocompact {N : ℝ} (hN : 0 < N) {u : R3} (hu : u ≠ 0) (y : R3) :
    Tendsto (fun t : ℝ => N • (t • u - y)) atTop (Filter.cocompact R3) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hlow : Tendsto (fun t : ℝ => N * (t * ‖u‖ - ‖y‖)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_mul_const hu0)).const_mul_atTop hN
  refine tendsto_atTop_mono (fun t => ?_) hlow
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN]
  gcongr
  calc t * ‖u‖ - ‖y‖ ≤ ‖t • u‖ - ‖y‖ := by
        gcongr; rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right
          (le_abs_self t) (norm_nonneg _)
    _ ≤ ‖t • u - y‖ := norm_sub_norm_le _ _

theorem tendsto_convK_dil_ray (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) {u : R3} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => convK (dil N κ) f (t • u)) atTop (𝓝 0) := by
  simp_rw [convK_eq_integral_sub]
  have hK : Continuous (dil N κ) := by
    unfold dil; exact (continuous_const (y := N ^ 3)).smul (κ.continuous.comp (continuous_const_smul (N : ℝ)))
  set C := N ^ 3 * ‖κ.toBoundedContinuousFunction‖
  have hKb : ∀ z, ‖dil N κ z‖ ≤ C := by
    intro z
    rw [dil, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left ((κ.toBoundedContinuousFunction.norm_coe_le_norm (N • z)).trans_eq'
      (by simp)) (by positivity)
  have h0 : (0 : ℂ) = ∫ _ : R3, (0 : ℂ) := by simp
  rw [h0]
  refine tendsto_integral_filter_of_dominated_convergence (fun y => C * ‖f y‖)
    (Eventually.of_forall fun t => ?_) (Eventually.of_forall fun t => ?_) (hf.norm.const_mul C) ?_
  · exact ((hK.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).mul hf.1
  · refine Eventually.of_forall fun y => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKb _) (norm_nonneg _)
  · refine Eventually.of_forall fun y => ?_
    have hk : Tendsto (fun t : ℝ => dil N κ (t • u - y)) atTop (𝓝 0) := by
      have := (κ.tendsto_cocompact.comp (tendsto_smul_sub_cocompact hN hu y)).const_smul (N ^ 3)
      simpa [dil, Function.comp_def] using this
    simpa using hk.mul_const (f y)

/-- **`ψ_S → 0` along every ray.** -/
theorem tendsto_habPsiC_ray (S : Finset ℤ) {H : Fin 3 → R3 → ℂ} (hH : ∀ l, Integrable (H l))
    {u : R3} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ => habPsiC S H (t • u)) atTop (𝓝 0) := by
  unfold habPsiC
  rw [show (0 : ℂ) = ∑ k ∈ S, ∑ l : Fin 3, ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * 0 by simp]
  refine tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ => ?_
  exact (tendsto_convK_dil_ray (lpEll l) (zpow_pos two_pos k) (hH l) hu).const_mul _

/-- **G2 for the finite gauge.** -/
theorem lintegral_shell_habPsiC_le (S : Finset ℤ) {H : Fin 3 → R3 → ℂ}
    (hH : ∀ l, Integrable (H l)) {a b c : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) :
    ∫⁻ x in {x : R3 | b < ‖x‖ ∧ ‖x‖ < c}, ‖habPsiC S H x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((c ^ 2 - b ^ 2) / 2) *
        ∫⁻ x in {x : R3 | a < ‖x‖}, ∑ j, ‖pd j (habPsiC S H) x‖ₑ ^ 2 :=
  lintegral_shell_le_pd ((contDiff_habPsiC S hH).of_le (by norm_num))
    (fun u hu => tendsto_habPsiC_ray S hH (by rintro rfl; simp at hu)) ha hab hbc

end MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
