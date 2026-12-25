/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12MollifiedFamily3D
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Group.Prod

/-!
# `L²` convergence of the mollified family (RC1 rung R3c, part 3b-1)

For the even mollifier `ρ_T = molKer T` (radius `ε = molEps T → 0`) of `W12MollifiedFamily3D`:

* `norm_sq_molH_le_integral`: `|ρ_T ⋆ f|² ≤ ρ_T ⋆ |f|²` pointwise (Cauchy–Schwarz, `∫ ρ_T = 1`);
* `memLp_molH_and_integral_sq_le`: Young's `L²` contraction `‖ρ_T ⋆ f‖₂ ≤ ‖f‖₂`;
* `tendsto_integral_sq_molH_sub`: `‖ρ_T ⋆ f - f‖₂ → 0` as `T → ∞`, for every `f ∈ L²(ℝ³)`.

The argument is the one of `BoxMollifierCaccioppoli3D` (`tendsto_integral_norm_sq_mollify_sub`,
for its own kernel), transported to `molKer`: density of compactly supported continuous functions,
uniform continuity, and the contraction.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D

open MeasureTheory Filter Set Metric Topology
open scoped ENNReal

open MathlibExt.Analysis.Scattering.W12MollifiedFamily3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem continuous_molKer (T : ℝ) : Continuous (molKer T) :=
  (contDiff_molKer T (n := 0)).continuous

lemma molH_eq_zero_of_norm_ge (T : ℝ) {R : ℝ} {f : R3 → ℝ}
    (hf : ∀ w : R3, R ≤ ‖w‖ → f w = 0) {z : R3} (hz : R + molEps T ≤ ‖z‖) :
    molH T f z = 0 := by
  rw [molH_apply]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun w ↦ ?_)
  by_cases hw : molEps T ≤ ‖w‖
  · simp [molKer_eq_zero_of_le T hw]
  · have hzw : R ≤ ‖z - w‖ := by
      have h1 := norm_sub_norm_le z w
      linarith
    simp [hf _ hzw]

lemma norm_sq_molH_le_integral (T : ℝ) {f : R3 → ℝ}
    (hf : MemLp f 2 volume) (z : R3) :
    ‖molH T f z‖ ^ 2 ≤ ∫ w : R3, molKer T w * ‖f (z - w)‖ ^ 2 := by
  have hf_sub : MemLp (fun w : R3 ↦ f (z - w)) 2 volume := by
    have hmp : MeasurePreserving (fun w : R3 ↦ z - w) volume volume :=
      Measure.measurePreserving_sub_left volume z
    exact hf.comp_measurePreserving hmp
  have hsq_int : Integrable (fun w : R3 ↦ ‖f (z - w)‖ ^ 2) volume := hf_sub.norm.integrable_sq
  obtain ⟨M, hM⟩ := ((continuous_molKer T)).bounded_above_of_compact_support
    (hasCompactSupport_molKer T)
  have hrad_bdd : ∀ w : R3, molKer T w ≤ M := fun w ↦ by
    have := hM w
    rwa [Real.norm_eq_abs, abs_of_nonneg (molKer_nonneg T w)] at this
  have hM_nn : 0 ≤ M := le_trans (molKer_nonneg T 0) (hrad_bdd 0)
  have hprod_sq_int : Integrable (fun w : R3 ↦ molKer T w * ‖f (z - w)‖ ^ 2) volume := by
    refine hsq_int.const_mul M |>.mono'
      (((continuous_molKer T).aestronglyMeasurable).mul
        (hf_sub.aestronglyMeasurable.norm.pow 2)) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKer_nonneg T w) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hrad_bdd w) (sq_nonneg _)
  have hprod_int : Integrable (fun w : R3 ↦ molKer T w * ‖f (z - w)‖) volume := by
    have hdom : Integrable (fun w : R3 ↦ molKer T w + molKer T w * ‖f (z - w)‖ ^ 2) volume :=
      (integrable_molKer T).add hprod_sq_int
    refine hdom.mono'
      (((continuous_molKer T).aestronglyMeasurable).mul
        hf_sub.aestronglyMeasurable.norm) ?_
    refine Eventually.of_forall fun w ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKer_nonneg T w) (norm_nonneg _))]
    have h1 : ‖f (z - w)‖ ≤ 1 + ‖f (z - w)‖ ^ 2 := by nlinarith [norm_nonneg (f (z - w))]
    nlinarith [molKer_nonneg T w]
  have hnorm_le : ‖molH T f z‖ ≤ ∫ w : R3, molKer T w * ‖f (z - w)‖ := by
    rw [molH_apply]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (molKer_nonneg T w)]
  have hcs : (∫ w : R3, molKer T w * ‖f (z - w)‖) ^ 2 ≤
      (∫ w : R3, molKer T w) * (∫ w : R3, molKer T w * ‖f (z - w)‖ ^ 2) := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ w : R3, molKer T w) +
        2 * t * (∫ w : R3, molKer T w * ‖f (z - w)‖) +
        (∫ w : R3, molKer T w * ‖f (z - w)‖ ^ 2) := by
      intro t
      have hnn : 0 ≤ ∫ w : R3, molKer T w * (t + ‖f (z - w)‖) ^ 2 :=
        integral_nonneg fun w ↦ mul_nonneg (molKer_nonneg T w) (sq_nonneg _)
      have hexp : (fun w : R3 ↦ molKer T w * (t + ‖f (z - w)‖) ^ 2) =
          fun w : R3 ↦ (t ^ 2 * molKer T w + 2 * t * (molKer T w * ‖f (z - w)‖)) +
            molKer T w * ‖f (z - w)‖ ^ 2 := by
        ext w; ring
      have ha1 : Integrable (fun w : R3 ↦ t ^ 2 * molKer T w) volume :=
        (integrable_molKer T).const_mul (t ^ 2)
      have ha2 : Integrable (fun w : R3 ↦ 2 * t * (molKer T w * ‖f (z - w)‖)) volume :=
        hprod_int.const_mul (2 * t)
      have ha12 : Integrable (fun w : R3 ↦
          t ^ 2 * molKer T w + 2 * t * (molKer T w * ‖f (z - w)‖)) volume := ha1.add ha2
      rw [hexp, integral_add ha12 hprod_sq_int,
        integral_add ha1 ha2,
        integral_const_mul, integral_const_mul] at hnn
      exact hnn
    have h1 := hquad (-(∫ w : R3, molKer T w * ‖f (z - w)‖))
    rw [integral_molKer T] at h1 ⊢
    nlinarith
  rw [integral_molKer T, one_mul] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs

/-- **Young `L²` contraction for mollification:** `molH T` maps `L²(R3)` into `L²(R3)`
with `‖molH T f‖_{L²}² ≤ ‖f‖_{L²}²`. -/
theorem memLp_molH_and_integral_sq_le (T : ℝ) {f : R3 → ℝ}
    (hf : MemLp f 2 volume) :
    MemLp (molH T f) 2 volume ∧
      (∫ z : R3, ‖molH T f z‖ ^ 2) ≤ ∫ z : R3, ‖f z‖ ^ 2 := by
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable (by norm_num)
  have hm_cont : Continuous (molH T f) := (contDiff_molH T hf_loc (n := 0)).continuous
  have hsq_int : Integrable (fun z : R3 ↦ ‖f z‖ ^ 2) volume := hf.norm.integrable_sq
  have hprod_int : Integrable (fun p : R3 × R3 ↦ molKer T p.2 * ‖f (p.1 - p.2)‖ ^ 2)
      (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : R3 × R3 ↦ molKer T p.2 * ‖f (p.1 - p.2)‖ ^ 2)
        (volume.prod volume) := by
      have h1 : AEStronglyMeasurable (fun p : R3 × R3 ↦ molKer T p.2) (volume.prod volume) :=
        ((continuous_molKer T).comp continuous_snd).aestronglyMeasurable
      have hmp_sub : MeasurePreserving (fun p : R3 × R3 ↦ (p.1 - p.2, p.2))
          (volume.prod volume) (volume.prod volume) :=
        measurePreserving_sub_prod volume volume
      have h2 : AEStronglyMeasurable (fun p : R3 × R3 ↦ ‖f (p.1 - p.2)‖ ^ 2)
          (volume.prod volume) := by
        have hbase : AEStronglyMeasurable (fun p : R3 × R3 ↦ ‖f p.1‖ ^ 2) (volume.prod volume) :=
          (hf.aestronglyMeasurable.norm.pow 2).comp_fst
        exact hbase.comp_measurePreserving hmp_sub
      exact h1.mul h2
    refine (integrable_prod_iff' hmeas).mpr ⟨Eventually.of_forall fun w ↦ ?_, ?_⟩
    · have hmp : MeasurePreserving (fun z : R3 ↦ z - w) volume volume :=
        measurePreserving_sub_right volume w
      have hsub_sq : Integrable (fun z : R3 ↦ ‖f (z - w)‖ ^ 2) volume :=
        (hf.comp_measurePreserving hmp).norm.integrable_sq
      exact hsub_sq.const_mul (molKer T w)
    · have heq : (fun w : R3 ↦ ∫ z : R3, ‖molKer T w * ‖f (z - w)‖ ^ 2‖) =
          fun w : R3 ↦ molKer T w * ∫ z : R3, ‖f z‖ ^ 2 := by
        ext w
        have hpt : (fun z : R3 ↦ ‖molKer T w * ‖f (z - w)‖ ^ 2‖) =
            fun z : R3 ↦ molKer T w * ‖f (z - w)‖ ^ 2 := by
          ext z
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (molKer_nonneg T w) (sq_nonneg _))]
        rw [hpt, integral_const_mul,
          integral_sub_right_eq_self (fun z : R3 ↦ ‖f z‖ ^ 2) w]
      rw [heq]
      exact (integrable_molKer T).mul_const _
  have hRHS_eq : (∫ z : R3, ∫ w : R3, molKer T w * ‖f (z - w)‖ ^ 2) = ∫ z : R3, ‖f z‖ ^ 2 := by
    rw [integral_integral_swap hprod_int]
    have hinner : (fun w : R3 ↦ ∫ z : R3, molKer T w * ‖f (z - w)‖ ^ 2) =
        fun w : R3 ↦ molKer T w * ∫ z : R3, ‖f z‖ ^ 2 := by
      ext w
      rw [integral_const_mul,
        integral_sub_right_eq_self (fun z : R3 ↦ ‖f z‖ ^ 2) w]
    rw [hinner, integral_mul_const, integral_molKer T, one_mul]
  have hdom_int : Integrable (fun z : R3 ↦ ∫ w : R3, molKer T w * ‖f (z - w)‖ ^ 2) volume :=
    hprod_int.integral_prod_left
  have hm_sq_int : Integrable (fun z : R3 ↦ ‖molH T f z‖ ^ 2) volume := by
    refine hdom_int.mono' (hm_cont.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact norm_sq_molH_le_integral T hf z
  have hm_memLp : MemLp (molH T f) 2 volume :=
    (memLp_two_iff_integrable_sq_norm hm_cont.aestronglyMeasurable).mpr hm_sq_int
  have hle : (∫ z : R3, ‖molH T f z‖ ^ 2) ≤ ∫ z : R3, ‖f z‖ ^ 2 := by
    rw [← hRHS_eq]
    exact integral_mono hm_sq_int hdom_int (norm_sq_molH_le_integral T hf)
  exact ⟨hm_memLp, hle⟩

lemma molH_sub (T : ℝ) {f g : R3 → ℝ} (hf : MemLp f 2 volume)
    (hg : MemLp g 2 volume) (z : R3) :
    molH T (fun w ↦ f w - g w) z = molH T f z - molH T g z := by
  have hint_fn : ∀ h : R3 → ℝ, MemLp h 2 volume →
      Integrable (fun w : R3 ↦ molKer T w * h (z - w)) volume := by
    intro h hh
    have hh_sub : MemLp (fun w : R3 ↦ h (z - w)) 2 volume :=
      hh.comp_measurePreserving (Measure.measurePreserving_sub_left volume z)
    have hrad_l2 : MemLp (fun w : R3 ↦ molKer T w) 2 volume :=
      (continuous_molKer T).memLp_of_hasCompactSupport (hasCompactSupport_molKer T)
    exact hrad_l2.integrable_mul hh_sub
  rw [molH_apply, molH_apply, molH_apply]
  have hpt : (fun w : R3 ↦ molKer T w * (f (z - w) - g (z - w))) =
      fun w : R3 ↦ molKer T w * f (z - w) - molKer T w * g (z - w) := by
    ext w; ring
  rw [hpt, integral_sub (hint_fn f hf) (hint_fn g hg)]

/-- **`L²` convergence of mollification:** for every `f ∈ L²(R3)`,
`∫ ‖molH T f z - f z‖² dz → 0` as `T → ∞`. -/
theorem tendsto_integral_sq_molH_sub {f : R3 → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun T : ℝ ↦ ∫ z : R3, ‖molH T f z - f z‖ ^ 2) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have hη_pos : 0 < Real.sqrt (δ / 10) := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨g, hg_cs, hfg_eLp, hg_cont, hg_memLp⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ℝ≥0∞) ≠ ∞)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hfg_sq : (∫ z : R3, ‖f z - g z‖ ^ 2) ≤ δ / 10 := by
    have h1 : (∫ z : R3, ‖f z - g z‖ ^ 2) = (eLpNorm (f - g) 2 volume).toReal ^ 2 := by
      have hmem : MemLp (f - g) 2 volume := hf.sub hg_memLp
      rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
      have hnn : 0 ≤ ∫ z : R3, ‖(f - g) z‖ ^ (2 : ℝ) :=
        integral_nonneg fun z ↦ Real.rpow_nonneg (norm_nonneg _) _
      simp only [ENNReal.toReal_ofNat]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _), ← Real.rpow_natCast,
        ← Real.rpow_mul hnn]
      norm_num
    rw [h1]
    have htoReal : (eLpNorm (f - g) 2 volume).toReal ≤ Real.sqrt (δ / 10) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hfg_eLp
      rwa [ENNReal.toReal_ofReal hη_pos.le] at this
    calc (eLpNorm (f - g) 2 volume).toReal ^ 2
        ≤ (Real.sqrt (δ / 10)) ^ 2 := pow_le_pow_left₀ ENNReal.toReal_nonneg htoReal 2
      _ = δ / 10 := Real.sq_sqrt (by positivity)
  obtain ⟨R, hR⟩ := hg_cs.isCompact.isBounded.subset_closedBall (0 : R3)
  let R₁ : ℝ := max R 0 + 1
  have hR₁_pos : 0 < R₁ := by positivity
  let V : ℝ := (volume (closedBall (0 : R3) (R₁ + 1))).toReal
  have hV_nn : 0 ≤ V := ENNReal.toReal_nonneg
  have hηg_pos : 0 < Real.sqrt (δ / (10 * (V + 1))) := Real.sqrt_pos.mpr (by positivity)
  have hg_uc : UniformContinuous g := hg_cs.uniformContinuous_of_continuous hg_cont
  obtain ⟨r, hr_pos, hr_uc⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hηg_pos
  have hIoo : ∀ᶠ T in atTop, molEps T < min 1 r :=
    tendsto_molEps.eventually (gt_mem_nhds (lt_min zero_lt_one hr_pos))
  filter_upwards [hIoo] with T hε
  have hε_pos : 0 < molEps T := molEps_pos T
  have hε_le1 : molEps T ≤ 1 := (lt_of_lt_of_le hε (min_le_left _ _)).le
  have hε_ltr : molEps T < r := lt_of_lt_of_le hε (min_le_right _ _)
  have hgg_pt : ∀ z : R3, ‖molH T g z - g z‖ ≤ Real.sqrt (δ / (10 * (V + 1))) := by
    intro z
    have hsub : molH T g z - g z = ∫ w : R3, molKer T w * (g (z - w) - g z) := by
      rw [molH_apply]
      have hg_int : Integrable (fun w : R3 ↦ molKer T w * g (z - w)) volume := by
        have hcont : Continuous (fun w : R3 ↦ molKer T w * g (z - w)) :=
          (continuous_molKer T).mul
            (hg_cont.comp (continuous_const.sub continuous_id))
        have hcs : HasCompactSupport (fun w : R3 ↦ molKer T w * g (z - w)) :=
          HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_molKer T).isCompact
            fun w hw ↦ by
              by_contra hnot
              exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
        exact hcont.integrable_of_hasCompactSupport hcs
      have hconst_int : Integrable (fun w : R3 ↦ molKer T w * g z) volume :=
        (integrable_molKer T).mul_const (g z)
      have h1 : (∫ w : R3, molKer T w * g z) = g z := by
        rw [integral_mul_const, integral_molKer T, one_mul]
      conv_lhs => rw [← h1]
      rw [← integral_sub hg_int hconst_int]
      refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
      dsimp only; ring
    rw [hsub]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hbd : ∀ w : R3, ‖molKer T w * (g (z - w) - g z)‖ ≤
        molKer T w * Real.sqrt (δ / (10 * (V + 1))) := by
      intro w
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (molKer_nonneg T w)]
      by_cases hw : molEps T ≤ ‖w‖
      · rw [molKer_eq_zero_of_le T hw, zero_mul, zero_mul]
      · refine mul_le_mul_of_nonneg_left ?_ (molKer_nonneg T w)
        have hdist : dist (z - w) z < r := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          linarith
        rw [← dist_eq_norm]
        exact (hr_uc hdist).le
    have hnorm_int : Integrable (fun w : R3 ↦ ‖molKer T w * (g (z - w) - g z)‖) volume := by
      have hcont : Continuous (fun w : R3 ↦ ‖molKer T w * (g (z - w) - g z)‖) :=
        ((continuous_molKer T).mul
          ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
      have hcs : HasCompactSupport (fun w : R3 ↦ ‖molKer T w * (g (z - w) - g z)‖) :=
        HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_molKer T).isCompact
          fun w hw ↦ by
            by_contra hnot
            exact hw (by simp [image_eq_zero_of_notMem_tsupport hnot])
      exact hcont.integrable_of_hasCompactSupport hcs
    calc ∫ w : R3, ‖molKer T w * (g (z - w) - g z)‖
        ≤ ∫ w : R3, molKer T w * Real.sqrt (δ / (10 * (V + 1))) :=
          integral_mono hnorm_int ((integrable_molKer T).mul_const _) hbd
      _ = Real.sqrt (δ / (10 * (V + 1))) := by
          rw [integral_mul_const, integral_molKer T, one_mul]
  have hgg_van : ∀ z : R3, R₁ + 1 < ‖z‖ → molH T g z - g z = 0 := by
    intro z hz
    have hg0 : ∀ w : R3, R₁ ≤ ‖w‖ → g w = 0 := fun w hw ↦ by
      by_contra hne
      have hmem := hR (subset_tsupport g hne)
      rw [mem_closedBall_zero_iff] at hmem
      linarith [le_max_left R 0]
    rw [molH_eq_zero_of_norm_ge T hg0 (by linarith), hg0 z (by linarith), sub_self]
  have hgg_sq : (∫ z : R3, ‖molH T g z - g z‖ ^ 2) ≤ δ / 10 := by
    have hmem_mg : MemLp (molH T g) 2 volume :=
      (memLp_molH_and_integral_sq_le T hg_memLp).1
    have hint_gg : Integrable (fun z : R3 ↦ ‖molH T g z - g z‖ ^ 2) volume :=
      (hmem_mg.sub hg_memLp).norm.integrable_sq
    let B : Set R3 := closedBall (0 : R3) (R₁ + 1)
    have hB_meas : MeasurableSet B := isClosed_closedBall.measurableSet
    have hB_fin : volume B ≠ ⊤ := measure_closedBall_lt_top.ne
    have hdom_B : Integrable (Set.indicator B (fun _ : R3 ↦ δ / (10 * (V + 1)))) volume :=
      (integrable_indicator_iff hB_meas).mpr
        (integrableOn_const (C := δ / (10 * (V + 1))) (hs := hB_fin))
    have hle_B : ∀ z : R3, ‖molH T g z - g z‖ ^ 2 ≤
        Set.indicator B (fun _ : R3 ↦ δ / (10 * (V + 1))) z := by
      intro z
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]
        calc ‖molH T g z - g z‖ ^ 2
            ≤ (Real.sqrt (δ / (10 * (V + 1)))) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hgg_pt z) 2
          _ = δ / (10 * (V + 1)) := Real.sq_sqrt (by positivity)
      · rw [Set.indicator_of_notMem hz]
        have hgt : R₁ + 1 < ‖z‖ := by
          change z ∉ closedBall (0 : R3) (R₁ + 1) at hz
          rw [mem_closedBall_zero_iff, not_le] at hz
          exact hz
        rw [hgg_van z hgt, norm_zero, sq, mul_zero]
    calc ∫ z : R3, ‖molH T g z - g z‖ ^ 2
        ≤ ∫ z : R3, Set.indicator B (fun _ : R3 ↦ δ / (10 * (V + 1))) z :=
          integral_mono hint_gg hdom_B hle_B
      _ = V * (δ / (10 * (V + 1))) := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, Measure.real]
      _ ≤ (V + 1) * (δ / (10 * (V + 1))) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = δ / 10 := by field_simp [show V + 1 ≠ 0 by positivity]
  have hmem_mf := (memLp_molH_and_integral_sq_le T hf).1
  have hmem_mg := (memLp_molH_and_integral_sq_le T hg_memLp).1
  have hmem_mfg := (memLp_molH_and_integral_sq_le T (hf.sub hg_memLp))
  have htri : ∀ z : R3, ‖molH T f z - f z‖ ^ 2 ≤
      3 * ‖molH T (fun w ↦ f w - g w) z‖ ^ 2 +
        3 * ‖molH T g z - g z‖ ^ 2 + 3 * ‖f z - g z‖ ^ 2 := by
    intro z
    have hdec : molH T f z - f z =
        molH T (fun w ↦ f w - g w) z + (molH T g z - g z) - (f z - g z) := by
      rw [molH_sub T hf hg_memLp z]; ring
    have hn : ‖molH T f z - f z‖ ≤
        ‖molH T (fun w ↦ f w - g w) z‖ + ‖molH T g z - g z‖ + ‖f z - g z‖ := by
      rw [hdec]
      linarith [norm_sub_le (molH T (fun w ↦ f w - g w) z + (molH T g z - g z)) (f z - g z),
        norm_add_le (molH T (fun w ↦ f w - g w) z) (molH T g z - g z)]
    have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * a ^ 2 + 3 * b ^ 2 + 3 * c ^ 2 := fun a b c ↦ by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
    exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans (hsq3 _ _ _)
  have hint1 : Integrable (fun z : R3 ↦ ‖molH T (fun w ↦ f w - g w) z‖ ^ 2) volume :=
    hmem_mfg.1.norm.integrable_sq
  have hint2 : Integrable (fun z : R3 ↦ ‖molH T g z - g z‖ ^ 2) volume :=
    (hmem_mg.sub hg_memLp).norm.integrable_sq
  have hint3 : Integrable (fun z : R3 ↦ ‖f z - g z‖ ^ 2) volume :=
    (hf.sub hg_memLp).norm.integrable_sq
  have hint_lhs : Integrable (fun z : R3 ↦ ‖molH T f z - f z‖ ^ 2) volume :=
    (hmem_mf.sub hf).norm.integrable_sq
  have hle_tot : (∫ z : R3, ‖molH T f z - f z‖ ^ 2) ≤
      3 * (∫ z : R3, ‖molH T (fun w ↦ f w - g w) z‖ ^ 2) +
        3 * (∫ z : R3, ‖molH T g z - g z‖ ^ 2) +
        3 * (∫ z : R3, ‖f z - g z‖ ^ 2) := by
    have ha1 : Integrable (fun z : R3 ↦ 3 * ‖molH T (fun w ↦ f w - g w) z‖ ^ 2) volume :=
      hint1.const_mul 3
    have ha2 : Integrable (fun z : R3 ↦ 3 * ‖molH T g z - g z‖ ^ 2) volume :=
      hint2.const_mul 3
    have ha3 : Integrable (fun z : R3 ↦ 3 * ‖f z - g z‖ ^ 2) volume :=
      hint3.const_mul 3
    have ha12 : Integrable (fun z : R3 ↦
        3 * ‖molH T (fun w ↦ f w - g w) z‖ ^ 2 + 3 * ‖molH T g z - g z‖ ^ 2) volume :=
      ha1.add ha2
    have hmono : (∫ z : R3, ‖molH T f z - f z‖ ^ 2) ≤
        ∫ z : R3, (3 * ‖molH T (fun w ↦ f w - g w) z‖ ^ 2 +
          3 * ‖molH T g z - g z‖ ^ 2) + 3 * ‖f z - g z‖ ^ 2 :=
      integral_mono hint_lhs (ha12.add ha3) htri
    rw [integral_add ha12 ha3, integral_add ha1 ha2,
      integral_const_mul, integral_const_mul,
      integral_const_mul] at hmono
    exact hmono
  have hnn : 0 ≤ ∫ z : R3, ‖molH T f z - f z‖ ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  have hyoung : (∫ z : R3, ‖molH T (fun w ↦ f w - g w) z‖ ^ 2) ≤
      ∫ z : R3, ‖f z - g z‖ ^ 2 := hmem_mfg.2
  linarith

end MathlibExt.Analysis.Scattering.W12MollifiedL2Limit3D
