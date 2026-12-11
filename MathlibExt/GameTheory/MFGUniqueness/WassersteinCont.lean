/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
public import MathlibExt.GameTheory.MFGUniqueness.Limit
public import MathlibExt.GameTheory.MFGUniqueness.MomentBounds

/-!
# `W₁`-continuity of `t ↦ μ t` for a classical MFG solution (rung V5)

* `wasserstein_one_le_lintegral_density`: for probability measures with densities `f`, `g` with
  respect to an s-finite measure `ρ` on a normed space, `W₁(μ, ν) ≤ ∫ ‖x‖ (|f - g|) dρ`, via the
  coupling `diag_#(min f g) + δ⁻¹ (f - g)⁺ ⊗ (g - f)⁺`, `δ = ∫ (f - g)⁺`.
* `tendsto_wasserstein_sol`: for a solution under the Wanted's hypotheses, `W₁(μ t, μ t₀) → 0`
  as `t → t₀` within `[0, T]` (Scheffé `L¹` convergence plus the uniform first-moment tails of
  `MomentBounds.lean`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
open MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
open MathlibExt.MeasureTheory.OptimalTransport.KantorovichWanted (IsCoupling)
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExt.GameTheory.MFGUniqueness

section Coupling

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E]

/-- The coupling keeping the common mass `min f g` in place and moving the rest independently. -/
noncomputable def minCoupling (ρ : Measure E) (f g : E → ℝ≥0∞) : Measure (E × E) :=
  (ρ.withDensity fun x => min (f x) (g x)).map (fun x => (x, x)) +
    (∫⁻ x, (f x - g x) ∂ρ)⁻¹ •
      ((ρ.withDensity fun x => f x - g x).prod (ρ.withDensity fun x => g x - f x))

theorem min_add_tsub_self (a b : ℝ≥0∞) : min a b + (a - b) = a := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, tsub_eq_zero_of_le h, add_zero]
  · rw [min_eq_right h, add_tsub_cancel_of_le h]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem lintegral_tsub_comm (ρ : Measure E) {f g : E → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    ∫⁻ x, (g x - f x) ∂ρ = ∫⁻ x, (f x - g x) ∂ρ := by
  have hmin : Measurable fun x => min (f x) (g x) := hf.min hg
  have e1 : ∫⁻ x, f x ∂ρ = ∫⁻ x, min (f x) (g x) ∂ρ + ∫⁻ x, (f x - g x) ∂ρ := by
    rw [← lintegral_add_left hmin]; simp only [min_add_tsub_self]
  have e2 : ∫⁻ x, g x ∂ρ = ∫⁻ x, min (f x) (g x) ∂ρ + ∫⁻ x, (g x - f x) ∂ρ := by
    rw [← lintegral_add_left hmin]
    congr 1; funext x; rw [min_comm]; exact (min_add_tsub_self _ _).symm
  have hne : ∫⁻ x, min (f x) (g x) ∂ρ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hf1]; exact ENNReal.one_ne_top)
      (lintegral_mono fun x => min_le_left _ _)
  rw [hf1] at e1; rw [hg1] at e2
  exact (ENNReal.add_right_inj hne).1 (e2.symm.trans e1)

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem withDensity_eq_zero_of_lintegral (ρ : Measure E) {a : E → ℝ≥0∞}
    (ha : ∫⁻ x, a x ∂ρ = 0) : ρ.withDensity a = 0 := by
  ext s hs
  rw [withDensity_apply _ hs]
  exact (le_antisymm ((setLIntegral_le_lintegral s a).trans ha.le) bot_le).trans (by simp)

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem inv_mul_smul_eq (ρ : Measure E) {a : E → ℝ≥0∞} (hfin : ∫⁻ x, a x ∂ρ ≠ ∞) :
    (∫⁻ x, a x ∂ρ)⁻¹ • ((∫⁻ x, a x ∂ρ) • ρ.withDensity a) = ρ.withDensity a := by
  by_cases h0 : ∫⁻ x, a x ∂ρ = 0
  · rw [withDensity_eq_zero_of_lintegral ρ h0, smul_zero, smul_zero]
  · rw [smul_smul, ENNReal.inv_mul_cancel h0 hfin, one_smul]

variable (ρ : Measure E) [SFinite ρ]

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem minCoupling_map_fst {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    (minCoupling ρ f g).map Prod.fst = ρ.withDensity f := by
  have hd : Measurable fun x : E => (x, x) := by fun_prop
  rw [minCoupling, Measure.map_add _ _ measurable_fst, Measure.map_smul,
    Measure.map_map measurable_fst hd, Measure.map_fst_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_tsub_comm ρ hf hg hf1 hg1]
  have hfin : ∫⁻ x, (f x - g x) ∂ρ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hf1]; exact ENNReal.one_ne_top)
      (lintegral_mono fun x => tsub_le_self)
  rw [inv_mul_smul_eq ρ hfin, Function.comp_def, Measure.map_id' ,
    ← withDensity_add_left (hf.min hg)]
  · congr 1; funext x; exact min_add_tsub_self _ _
  · exact measurable_fst.aemeasurable

omit [NormedAddCommGroup E] [BorelSpace E] [SecondCountableTopology E] in
theorem minCoupling_map_snd {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    (minCoupling ρ f g).map Prod.snd = ρ.withDensity g := by
  have hd : Measurable fun x : E => (x, x) := by fun_prop
  rw [minCoupling, Measure.map_add _ _ measurable_snd, Measure.map_smul,
    Measure.map_map measurable_snd hd, Measure.map_snd_prod,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← lintegral_tsub_comm ρ hf hg hf1 hg1]
  have hfin : ∫⁻ x, (g x - f x) ∂ρ ≠ ∞ :=
    ne_top_of_le_ne_top (by rw [hg1]; exact ENNReal.one_ne_top)
      (lintegral_mono fun x => tsub_le_self)
  rw [inv_mul_smul_eq ρ hfin, Function.comp_def, Measure.map_id',
    ← withDensity_add_left (hf.min hg)]
  · congr 1; funext x; show min (f x) (g x) + (g x - f x) = g x
    rw [min_comm]; exact min_add_tsub_self _ _
  · exact measurable_snd.aemeasurable

theorem lintegral_edist_minCoupling_le {f g : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∫⁻ x, f x ∂ρ = 1) (hg1 : ∫⁻ x, g x ∂ρ = 1) :
    ∫⁻ z, edist z.1 z.2 ∂(minCoupling ρ f g) ≤
      ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ := by
  have hd : Measurable fun x : E => (x, x) := by fun_prop
  have hed : Measurable fun z : E × E => edist z.1 z.2 := measurable_edist
  have ha : Measurable fun x => f x - g x := hf.sub hg
  have hb : Measurable fun x => g x - f x := hg.sub hf
  set δ := ∫⁻ x, (f x - g x) ∂ρ with hδ
  have hδ' : ∫⁻ x, (g x - f x) ∂ρ = δ := lintegral_tsub_comm ρ hf hg hf1 hg1
  set μa := ρ.withDensity fun x => f x - g x
  set μb := ρ.withDensity fun x => g x - f x
  have hμa : μa univ = δ := by
    simp only [μa, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hδ.symm
  have hμb : μb univ = δ := by
    simp only [μb, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hδ']
  have hA : ∫⁻ x, ‖x‖ₑ ∂μa = ∫⁻ x, ‖x‖ₑ * (f x - g x) ∂ρ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ ha (by fun_prop)]
    congr 1; funext x; simp [mul_comm]
  have hB : ∫⁻ x, ‖x‖ₑ ∂μb = ∫⁻ x, ‖x‖ₑ * (g x - f x) ∂ρ := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hb (by fun_prop)]
    congr 1; funext x; simp [mul_comm]
  have hprod : ∫⁻ z, edist z.1 z.2 ∂(μa.prod μb) ≤
      δ * ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ := by
    calc ∫⁻ z, edist z.1 z.2 ∂(μa.prod μb)
        ≤ ∫⁻ z, (‖z.1‖ₑ + ‖z.2‖ₑ) ∂(μa.prod μb) := by
          refine lintegral_mono fun z => ?_
          rw [eDist_eq_eNorm_sub]; exact eNorm_sub_le
      _ = ∫⁻ z, ‖z.1‖ₑ ∂(μa.prod μb) + ∫⁻ z, ‖z.2‖ₑ ∂(μa.prod μb) :=
          lintegral_add_left (measurable_eNorm.comp measurable_fst) _
      _ = δ * ∫⁻ x, ‖x‖ₑ ∂μa + δ * ∫⁻ x, ‖x‖ₑ ∂μb := by
          rw [← lintegral_map (f := fun x : E => ‖x‖ₑ) (by fun_prop) measurable_fst,
            ← lintegral_map (f := fun x : E => ‖x‖ₑ) (by fun_prop) measurable_snd,
            Measure.map_fst_prod, Measure.map_snd_prod, lintegral_smul_measure,
            lintegral_smul_measure, hμa, hμb, smul_eq_mul, smul_eq_mul]
      _ = δ * ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ := by
          rw [hA, hB, ← mul_add, ← lintegral_add_left (by fun_prop)]
          simp only [mul_add]
  have hdiag : ∫⁻ z, edist z.1 z.2 ∂((ρ.withDensity fun x => min (f x) (g x)).map
      (fun x => (x, x))) = 0 := by
    rw [lintegral_map hed hd]; simp
  rw [minCoupling, lintegral_add_measure, hdiag, zero_add, lintegral_smul_measure]
  calc δ⁻¹ * ∫⁻ z, edist z.1 z.2 ∂(μa.prod μb)
      ≤ δ⁻¹ * (δ * ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ) := by gcongr
    _ ≤ ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ := by
        rw [← mul_assoc]
        refine mul_le_of_le_one_left bot_le ?_
        by_cases h0 : δ = 0
        · simp [h0]
        by_cases ht : δ = ∞
        · simp [ht]
        · rw [ENNReal.inv_mul_cancel h0 ht]

/-- **Coupling bound.** If `μ = f ρ` and `ν = g ρ` are probability measures on a normed space,
then `W₁(μ, ν) ≤ ∫ ‖x‖ |f - g| dρ` (with `|f - g| = (f - g)⁺ + (g - f)⁺` in `ℝ≥0∞`). -/
theorem wasserstein_one_le_lintegral_density {f g : E → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (μ ν : ProbabilityMeasure E) (hμ : (μ : Measure E) = ρ.withDensity f)
    (hν : (ν : Measure E) = ρ.withDensity g) :
    wasserstein 1 μ ν ≤ ∫⁻ x, ‖x‖ₑ * ((f x - g x) + (g x - f x)) ∂ρ := by
  have hf1 : ∫⁻ x, f x ∂ρ = 1 := by
    have := measure_univ (μ := (μ : Measure E))
    rwa [hμ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hg1 : ∫⁻ x, g x ∂ρ = 1 := by
    have := measure_univ (μ := (ν : Measure E))
    rwa [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hfst := minCoupling_map_fst ρ hf hg hf1 hg1
  have hprob : IsProbabilityMeasure (minCoupling ρ f g) := by
    constructor
    have h1 := congrArg (fun m : Measure E => m univ) hfst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, ← hμ, measure_univ] at h1
    simpa using h1
  let π : ProbabilityMeasure (E × E) := ⟨minCoupling ρ f g, hprob⟩
  have hc : IsCoupling μ ν π := by
    refine ⟨?_, ?_⟩
    · show (μ : Measure E) = (minCoupling ρ f g).map Prod.fst
      rw [hfst, hμ]
    · show (ν : Measure E) = (minCoupling ρ f g).map Prod.snd
      rw [minCoupling_map_snd ρ hf hg hf1 hg1, hν]
  refine (wasserstein_le_of_isCoupling zero_le_one hc).trans ?_
  have e : ∀ z : E × E, edist z.1 z.2 ^ (1 : ℝ) = edist z.1 z.2 := fun z => ENNReal.rpow_one _
  rw [show (1 : ℝ) / 1 = 1 by norm_num, ENNReal.rpow_one]
  simp_rw [e]
  exact lintegral_edist_minCoupling_le ρ hf hg hf1 hg1

end Coupling

section Sol

theorem ofReal_tsub_add_tsub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (ENNReal.ofReal a - ENNReal.ofReal b) + (ENNReal.ofReal b - ENNReal.ofReal a) =
      ENNReal.ofReal |a - b| := by
  rw [← ENNReal.ofReal_sub _ hb, ← ENNReal.ofReal_sub _ ha]
  rcases le_total a b with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith : a - b ≤ 0), zero_add,
      abs_of_nonpos (by linarith : a - b ≤ 0), neg_sub]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : b - a ≤ 0), add_zero,
      abs_of_nonneg (by linarith : 0 ≤ a - b)]

/-- Pointwise split of `‖x‖ |a - b|` at radius `R`. -/
theorem enorm_mul_ofReal_abs_le {E : Type*} [NormedAddCommGroup E] (x : E) {a b R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R) :
    ‖x‖ₑ * ENNReal.ofReal |a - b| ≤ ENNReal.ofReal R * ENNReal.ofReal |a - b| +
      {y : E | R ≤ ‖y‖}.indicator
        (fun y => ENNReal.ofReal (‖y‖ * a) + ENNReal.ofReal (‖y‖ * b)) x := by
  rw [← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
  by_cases hx : R ≤ ‖x‖
  · rw [indicator_of_mem (show x ∈ {y : E | R ≤ ‖y‖} from hx),
      ← ENNReal.ofReal_add (mul_nonneg (norm_nonneg _) ha) (mul_nonneg (norm_nonneg _) hb)]
    refine le_add_left (ENNReal.ofReal_le_ofReal ?_)
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [abs_le]; constructor <;> linarith
  · rw [indicator_of_notMem (show x ∉ {y : E | R ≤ ‖y‖} from hx), add_zero,
      ← ENNReal.ofReal_mul hR]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith [not_le.1 hx])
      (abs_nonneg _))

variable {n : ℕ} {F G : (Fin (n + 1) → ℝ) → ProbabilityMeasure (Fin (n + 1) → ℝ) → ℝ}
  {m₀ : (Fin (n + 1) → ℝ) → ℝ} {T : ℝ} {u m : (Fin (n + 1) → ℝ) → ℝ → ℝ}
  {μ : ℝ → ProbabilityMeasure (Fin (n + 1) → ℝ)}

theorem measurable_ofReal_sol_m (h : IsMFGClassicalSolution F G m₀ T u m μ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : Measurable fun x => ENNReal.ofReal (m x s) :=
  ENNReal.measurable_ofReal.comp (continuous_sol_m_slice h hs).measurable

theorem integrable_sol_m (h : IsMFGClassicalSolution F G m₀ T u m μ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : Integrable fun x => m x s := by
  have h0 : 0 ≤ᵐ[volume] fun x => m x s :=
    Eventually.of_forall fun x => (h.2.2.2.2.1 s hs).1 x
  refine ⟨(continuous_sol_m_slice h hs).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal h0, lintegral_sol_m h hs]
  exact ENNReal.one_lt_top

theorem integral_sol_m (h : IsMFGClassicalSolution F G m₀ T u m μ) {s : ℝ}
    (hs : s ∈ Icc 0 T) : ∫ x, m x s = 1 := by
  have h0 : 0 ≤ᵐ[volume] fun x => m x s :=
    Eventually.of_forall fun x => (h.2.2.2.2.1 s hs).1 x
  have := ofReal_integral_eq_lintegral_ofReal (integrable_sol_m h hs) h0
  rw [lintegral_sol_m h hs] at this
  have hnn : 0 ≤ ∫ x, m x s := integral_nonneg fun x => (h.2.2.2.2.1 s hs).1 x
  have := congrArg ENNReal.toReal this
  rwa [ENNReal.toReal_ofReal hnn, ENNReal.toReal_one] at this

/-- `W₁(μ s, μ t) ≤ ∫ ‖x‖ |m(x,s) - m(x,t)| dx`. -/
theorem wasserstein_sol_le (h : IsMFGClassicalSolution F G m₀ T u m μ) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) :
    wasserstein 1 (μ s) (μ t) ≤ ∫⁻ x, ‖x‖ₑ * ENNReal.ofReal |m x s - m x t| := by
  refine (wasserstein_one_le_lintegral_density volume (measurable_ofReal_sol_m h hs)
    (measurable_ofReal_sol_m h ht) (μ s) (μ t) (h.2.2.2.2.1 s hs).2.1
    (h.2.2.2.2.1 t ht).2.1).trans (le_of_eq ?_)
  congr 1; funext x
  rw [ofReal_tsub_add_tsub ((h.2.2.2.2.1 s hs).1 x) ((h.2.2.2.2.1 t ht).1 x)]

/-- The radius-`R` split: `W₁(μ s, μ t) ≤ R ‖m_s - m_t‖₁ + tail_R(m_s) + tail_R(m_t)`. -/
theorem wasserstein_sol_le_split (h : IsMFGClassicalSolution F G m₀ T u m μ) {s t : ℝ}
    (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) {R : ℝ} (hR : 0 ≤ R) :
    wasserstein 1 (μ s) (μ t) ≤ ENNReal.ofReal (R * ∫ x, |m x s - m x t|) +
      ((∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x s)) +
        ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t)) := by
  have hS : MeasurableSet {x : Fin (n + 1) → ℝ | R ≤ ‖x‖} :=
    measurableSet_le measurable_const measurable_norm
  have hcs := continuous_sol_m_slice h hs
  have hct := continuous_sol_m_slice h ht
  have hL1 : ENNReal.ofReal (∫ x, |m x s - m x t|) =
      ∫⁻ x, ENNReal.ofReal |m x s - m x t| :=
    ofReal_integral_eq_lintegral_ofReal ((integrable_sol_m h hs).sub (integrable_sol_m h ht)).abs
      (Eventually.of_forall fun x => abs_nonneg _)
  refine (wasserstein_sol_le h hs ht).trans ?_
  calc ∫⁻ x, ‖x‖ₑ * ENNReal.ofReal |m x s - m x t|
      ≤ ∫⁻ x, (ENNReal.ofReal R * ENNReal.ofReal |m x s - m x t| +
          {y : Fin (n + 1) → ℝ | R ≤ ‖y‖}.indicator
            (fun y => ENNReal.ofReal (‖y‖ * m y s) + ENNReal.ofReal (‖y‖ * m y t)) x) :=
        lintegral_mono fun x => enorm_mul_ofReal_abs_le x ((h.2.2.2.2.1 s hs).1 x)
          ((h.2.2.2.2.1 t ht).1 x) hR
    _ = (ENNReal.ofReal R * ∫⁻ x, ENNReal.ofReal |m x s - m x t|) +
          ((∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x s)) +
            ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t)) := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop),
          lintegral_indicator hS, lintegral_add_left (by fun_prop)]
    _ = ENNReal.ofReal (R * ∫ x, |m x s - m x t|) +
          ((∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x s)) +
            ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t)) := by
        rw [ENNReal.ofReal_mul hR, hL1]

/-- **Scheffé.** `‖m(·, t) - m(·, t₀)‖₁ → 0` as `t → t₀` within `[0, T]`. -/
theorem tendsto_L1_sol_m (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => ∫ x, |m x t - m x t₀|) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  have hev : ∀ᶠ t in 𝓝[Icc 0 T] t₀, t ∈ Icc 0 T := self_mem_nhdsWithin
  have key := tendsto_integral_abs_sub_of_tendsto (l := 𝓝[Icc 0 T] t₀)
    (f := fun t x => m x (clampT T t)) (g := fun x => m x t₀)
    (fun t => integrable_sol_m h (clampT_mem hT t))
    (fun t x => (h.2.2.2.2.1 _ (clampT_mem hT t)).1 x) (integrable_sol_m h ht₀)
    (Eventually.of_forall fun x => (tendsto_slice h.2.1 x ht₀).congr'
      (by filter_upwards [hev] with t ht; rw [clampT_of_mem ht]))
    (by simp only [integral_sol_m h (clampT_mem hT _), integral_sol_m h ht₀]
        exact tendsto_const_nhds)
  refine key.congr' ?_
  filter_upwards [hev] with t ht
  simp only [clampT_of_mem ht]

/-- **V5 (abstract tails).** If the first-moment tails of `m(·, t)` are `≤ K / R` uniformly on
`[0, T]`, then `W₁(μ t, μ t₀) → 0` as `t → t₀` within `[0, T]`. -/
theorem tendsto_wasserstein_sol (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T)
    {K : ℝ} (hK : ∀ t ∈ Icc 0 T, ∀ R > 0,
      ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t) ≤ ENNReal.ofReal (K / R))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => wasserstein 1 (μ t) (μ t₀)) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases hεt : ε = ∞
  · exact Eventually.of_forall fun _ => hεt ▸ le_top
  set e := ε.toReal with he_def
  have he : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  set R := 4 * (|K| + 1) / e with hR_def
  have hR : 0 < R := by positivity
  have hKR : K / R ≤ e / 4 := by
    rw [hR_def, div_div_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : K ≤ |K| + 1 := by linarith [le_abs_self K]
    nlinarith
  have hL := tendsto_L1_sol_m h hT ht₀
  have hsmall : ∀ᶠ t in 𝓝[Icc 0 T] t₀, ∫ x, |m x t - m x t₀| < e / (2 * R) :=
    hL (Iio_mem_nhds (by positivity))
  filter_upwards [hsmall, self_mem_nhdsWithin] with t hLt ht
  refine (wasserstein_sol_le_split h ht ht₀ hR.le).trans ?_
  have h1 : ENNReal.ofReal (R * ∫ x, |m x t - m x t₀|) ≤ ENNReal.ofReal (e / 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [lt_div_iff₀ (by positivity)] at hLt
    nlinarith
  have h2 := (hK t ht R hR).trans (ENNReal.ofReal_le_ofReal hKR)
  have h3 := (hK t₀ ht₀ R hR).trans (ENNReal.ofReal_le_ofReal hKR)
  calc _ ≤ ENNReal.ofReal (e / 2) + (ENNReal.ofReal (e / 4) + ENNReal.ofReal (e / 4)) :=
        add_le_add h1 (add_le_add h2 h3)
    _ = ENNReal.ofReal e := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ = ε := ENNReal.ofReal_toReal hεt

/-- The same, for the real-valued distance used in the Wanted's Lipschitz hypotheses. -/
theorem tendsto_wasserstein_toReal_sol (h : IsMFGClassicalSolution F G m₀ T u m μ) (hT : 0 ≤ T)
    {K : ℝ} (hK : ∀ t ∈ Icc 0 T, ∀ R > 0,
      ∫⁻ x in {x | R ≤ ‖x‖}, ENNReal.ofReal (‖x‖ * m x t) ≤ ENNReal.ofReal (K / R))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_wasserstein_sol h hT hK ht₀)
  simpa [Function.comp_def] using this

/-- **V5, from the Wanted's hypotheses verbatim.** `t ↦ μ t` is `W₁`-continuous on `[0, T]`. -/
theorem tendsto_wasserstein_sol_of_wanted (h : IsMFGClassicalSolution F G m₀ T u m μ)
    (hT : 0 < T) (C₀ : ℝ)
    (hFb : ∀ x (μ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      Integrable (fun y => ‖y‖) (μ : Measure (Fin (n + 1) → ℝ)) → |F x μ| ≤ C₀)
    (hm₀ : (∀ x, 0 ≤ m₀ x) ∧ ∫ x, m₀ x = 1 ∧
      (∃ α ∈ Ioc (0 : ℝ) 1, ∃ C, ∀ x y, |m₀ x - m₀ y| ≤ C * ‖x - y‖ ^ α) ∧
      Integrable (fun x => ‖x‖ ^ 2 * m₀ x))
    (hbd : ∃ B, ∀ x, (∀ t ∈ Icc 0 T, |u x t| ≤ B) ∧
      ∀ t ∈ Ioo 0 T, ‖grad (fun y => u y t) x‖ ≤ B)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 T) :
    Tendsto (fun t => wasserstein 1 (μ t) (μ t₀)) (𝓝[Icc 0 T] t₀) (𝓝 0) ∧
      Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0) := by
  obtain ⟨-, -, K, hK⟩ := stepA_of_wanted h hT C₀ hFb hm₀ hbd
  exact ⟨tendsto_wasserstein_sol h hT.le hK ht₀, tendsto_wasserstein_toReal_sol h hT.le hK ht₀⟩

/-- **Joint continuity of the potential.** Under the Wanted's Lipschitz hypothesis on `F`, a
`W₁`-continuous flow `t ↦ μ t` makes `(x, t) ↦ F x (μ t)` continuous on `ℝᵈ × [0, T]`. -/
theorem continuousOn_F_sol {C₀ : ℝ}
    (hFL : ∀ x₁ x₂ (μ₁ μ₂ : ProbabilityMeasure (Fin (n + 1) → ℝ)),
      |F x₁ μ₁ - F x₂ μ₂| ≤ C₀ * (‖x₁ - x₂‖ + (wasserstein 1 μ₁ μ₂).toReal))
    (hW : ∀ t₀ ∈ Icc 0 T,
      Tendsto (fun t => (wasserstein 1 (μ t) (μ t₀)).toReal) (𝓝[Icc 0 T] t₀) (𝓝 0)) :
    ContinuousOn (fun q : (Fin (n + 1) → ℝ) × ℝ => F q.1 (μ q.2)) (univ ×ˢ Icc 0 T) := by
  rintro ⟨x₀, t₀⟩ ⟨-, ht₀⟩
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have hsnd : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => q.2) (𝓝[univ ×ˢ Icc 0 T] (x₀, t₀))
      (𝓝[Icc 0 T] t₀) :=
    tendsto_nhdsWithin_iff.2 ⟨(continuous_snd.tendsto _).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun q hq => hq.2⟩
  have hfst : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => ‖q.1 - x₀‖)
      (𝓝[univ ×ˢ Icc 0 T] (x₀, t₀)) (𝓝 0) := by
    have : Tendsto (fun q : (Fin (n + 1) → ℝ) × ℝ => ‖q.1 - x₀‖) (𝓝 (x₀, t₀)) (𝓝 ‖x₀ - x₀‖) :=
      ((continuous_fst.sub continuous_const).norm).tendsto _
    simpa using this.mono_left nhdsWithin_le_nhds
  have hbound := (hfst.add ((hW t₀ ht₀).comp hsnd)).const_mul C₀
  rw [add_zero, mul_zero] at hbound
  refine squeeze_zero (fun _ => norm_nonneg _) (fun q => ?_) hbound
  rw [Real.norm_eq_abs]
  exact hFL _ _ _ _

end Sol

end MathlibExt.GameTheory.MFGUniqueness
