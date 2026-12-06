/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The mediation formula for natural direct and indirect effects

This file proves Pearl's mediation formula (`mediation_formula`) for general potential outcomes
`M(x) : Ω → ℳ` and `Y(x, m) : Ω → ℝ` on an arbitrary probability space `(Ω, μ)` with finite
exposure `𝒳`, mediator `ℳ`, and pre-exposure covariate `𝒵` spaces.

Under positivity and the four conditional no-confounding conditions given `Z = z`, every nested
potential outcome expectation `E[Y(x, M(x'))]` decomposes as

`E[Y(x, M(x'))] = ∑_{z, m} E[Y | X = x, M = m, Z = z] P(M = m | X = x', Z = z) P(Z = z)`.

Subtracting for `(x₁, x₀)` vs. `(x₀, x₀)` and `(x₁, x₁)` vs. `(x₁, x₀)` immediately yields the
natural direct effect (NDE) and natural indirect effect (`NIE = TE - NDE`) formulas.

## References

* J. Pearl, *Direct and indirect effects*, Proc. 17th Conf. Uncertainty in Artificial Intelligence
  (2001), 411–420 (arXiv:1301.2300).
* T. J. VanderWeele and S. Vansteelandt, *Conceptual issues concerning mediation, interventions
  and composition*, Stat. Interface 2 (2009), 457–468.
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.MediationFormulaWanted

open MeasureTheory ProbabilityTheory

variable {Ω 𝒳 ℳ 𝒵 : Type*} [MeasurableSpace Ω]
  [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [Fintype ℳ] [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ]
  [Fintype 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]

/-- **Observed mediator.** The observed mediator `M = M(X)`. -/
def observedMediator (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ) (ω : Ω) : ℳ :=
  Mpot (X ω) ω

/-- **Observed outcome.** The observed outcome `Y = Y(X, M(X))`. -/
def observedOutcome (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ) (ω : Ω) : ℝ :=
  Ypot (X ω) (observedMediator X Mpot ω) ω

/-- **Mean of a nested potential outcome.** The mean `E[Y(x, M(x'))]`. -/
noncomputable def nestedMean (μ : Measure Ω) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ)
    (x x' : 𝒳) : ℝ :=
  ∫ ω, Ypot x (Mpot x' ω) ω ∂μ

/-- **Observed conditional mean outcome.** The observed conditional mean
`E[Y | X = x, M = m, Z = z]`. -/
noncomputable def condMeanOutcome (μ : Measure Ω) (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ)
    (Ypot : 𝒳 → ℳ → Ω → ℝ) (Z : Ω → 𝒵) (x : 𝒳) (m : ℳ) (z : 𝒵) : ℝ :=
  ∫ ω, observedOutcome X Mpot Ypot ω
    ∂(μ[|X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}])

/-- **Observed conditional mediator probability.** The observed conditional probability
`P(M = m | X = x, Z = z)`. -/
noncomputable def condProbMediator (μ : Measure Ω) (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ)
    (Z : Ω → 𝒵) (m : ℳ) (x : 𝒳) (z : 𝒵) : ℝ :=
  μ.real (observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x} ∩ Z ⁻¹' {z}) /
    μ.real (X ⁻¹' {x} ∩ Z ⁻¹' {z})

section Proofs

private lemma setIntegral_eq_integral_mul_measureReal_of_indepFun
    {α : Type*} [MeasurableSpace α] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : Ω → α} (hf : Measurable f) (hg : Measurable g)
    {s : Set α} (hs : MeasurableSet s) (hind : IndepFun f g ν) :
    ∫ ω in g ⁻¹' s, f ω ∂ν = (∫ ω, f ω ∂ν) * ν.real (g ⁻¹' s) := by
  let ind : α → ℝ := s.indicator (fun _ => (1 : ℝ))
  have hind_meas : Measurable ind := measurable_const.indicator hs
  have hind_mul : IndepFun f (ind ∘ g) ν := hind.comp measurable_id hind_meas
  have hpoint : (g ⁻¹' s).indicator f = fun ω => f ω * (ind ∘ g) ω := by
    funext ω
    by_cases h : g ω ∈ s <;> simp [ind, h]
  have h1 : ∫ ω in g ⁻¹' s, f ω ∂ν = ∫ ω, f ω * (ind ∘ g) ω ∂ν := by
    rw [← integral_indicator (hg hs), hpoint]
  have h2 : ∫ ω, (ind ∘ g) ω ∂ν = ν.real (g ⁻¹' s) := by
    have hcomp : (ind ∘ g) = (g ⁻¹' s).indicator (1 : Ω → ℝ) := by
      funext ω
      by_cases h : g ω ∈ s <;> simp [ind, h]
    rw [hcomp, integral_indicator_one (hg hs)]
  rw [h1, hind_mul.integral_fun_mul_eq_mul_integral hf.aestronglyMeasurable
    (hind_meas.comp hg).aestronglyMeasurable, h2]

private lemma integral_cond_eq_integral_of_indepFun
    {α : Type*} [MeasurableSpace α] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {f : Ω → ℝ} {g : Ω → α} (hf : Measurable f) (hg : Measurable g)
    {s : Set α} (hs : MeasurableSet s) (hind : IndepFun f g ν)
    (hpos : 0 < ν.real (g ⁻¹' s)) :
    ∫ ω, f ω ∂(ν[|g ⁻¹' s]) = ∫ ω, f ω ∂ν := by
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv]
  change (ν.real (g ⁻¹' s))⁻¹ * ∫ ω in g ⁻¹' s, f ω ∂ν = ∫ ω, f ω ∂ν
  rw [setIntegral_eq_integral_mul_measureReal_of_indepFun hf hg hs hind]
  field_simp [hpos.ne']

private lemma measureReal_cond_eq_div {μ : Measure Ω} [IsFiniteMeasure μ]
    {s : Set Ω} (hs : MeasurableSet s) (t : Set Ω) :
    (μ[|s]).real t = μ.real (s ∩ t) / μ.real s := by
  simp only [Measure.real, cond_apply hs, ENNReal.toReal_mul, ENNReal.toReal_inv,
    div_eq_inv_mul]

private lemma measure_ne_zero_of_measureReal_pos {μ : Measure Ω} {s : Set Ω}
    (h : 0 < μ.real s) : μ s ≠ 0 := by
  intro h0
  simp [Measure.real, h0] at h

omit [MeasurableSpace Ω] [Fintype 𝒳] [MeasurableSpace 𝒳] [MeasurableSingletonClass 𝒳]
  [Fintype ℳ] [MeasurableSpace ℳ] [MeasurableSingletonClass ℳ] in
private lemma inter_observedMediator_eq (X : Ω → 𝒳) (Mpot : 𝒳 → Ω → ℳ) (x : 𝒳) (m : ℳ) :
    X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} = X ⁻¹' {x} ∩ Mpot x ⁻¹' {m} := by
  ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, observedMediator]
  constructor
  · rintro ⟨hx, hm⟩; exact ⟨hx, by rwa [hx] at hm⟩
  · rintro ⟨hx, hm⟩; exact ⟨hx, by rwa [hx]⟩

omit [Fintype 𝒳] in
private lemma nestedMean_eq_sum (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳)
    (Z : Ω → 𝒵) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ) (hX : Measurable X)
    (hZ : Measurable Z) (hM : ∀ x, Measurable (Mpot x)) (hY : ∀ x m, Measurable (Ypot x m))
    (C : ℝ) (hC : ∀ x m ω, |Ypot x m ω| ≤ C)
    (hpos : ∀ x m z,
      0 < μ.real (X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}))
    (hXY : ∀ x m z, IndepFun (Ypot x m) X (μ[|Z ⁻¹' {z}]))
    (hMY : ∀ x m z, IndepFun (Ypot x m) (Mpot x) (μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}]))
    (hXM : ∀ x z, IndepFun (Mpot x) X (μ[|Z ⁻¹' {z}]))
    (hcross : ∀ x x' m z, IndepFun (Ypot x m) (Mpot x') (μ[|Z ⁻¹' {z}]))
    (x x' : 𝒳) :
    nestedMean μ Mpot Ypot x x' =
      ∑ z, ∑ m, condMeanOutcome μ X Mpot Ypot Z x m z *
        condProbMediator μ X Mpot Z m x' z * μ.real (Z ⁻¹' {z}) := by
  -- Decompose `Y(x, M(x'))` pointwise across the finite partition `(Z = z, M(x') = m)`.
  have hpoint : (fun ω => Ypot x (Mpot x' ω) ω) = fun ω =>
      ∑ z : 𝒵, ∑ m : ℳ, (Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}).indicator (Ypot x m) ω := by
    funext ω
    rw [Finset.sum_eq_single (Z ω)]
    · rw [Finset.sum_eq_single (Mpot x' ω)]
      · simp
      · intro m _ hm
        have hnot : ω ∉ Z ⁻¹' {Z ω} ∩ Mpot x' ⁻¹' {m} := by
          simp [Ne.symm hm]
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro z _ hz
      refine Finset.sum_eq_zero fun m _ => ?_
      have hnot : ω ∉ Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m} := by
        simp [Ne.symm hz]
      simp [hnot]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hint_cell : ∀ (z : 𝒵) (m : ℳ),
      Integrable ((Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}).indicator (Ypot x m)) μ := by
    intro z m
    have hmeas : Measurable ((Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}).indicator (Ypot x m)) :=
      (hY x m).indicator
        ((hZ (measurableSet_singleton z)).inter (hM x' (measurableSet_singleton m)))
    refine Integrable.of_bound hmeas.aestronglyMeasurable (max C 0) (Filter.Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_eq_abs]
    by_cases hω : ω ∈ Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}
    · simp only [Set.indicator_of_mem hω]
      exact (hC x m ω).trans (le_max_left _ _)
    · simp only [Set.indicator_of_notMem hω, abs_zero]
      exact le_max_right _ _
  have hnested : nestedMean μ Mpot Ypot x x' =
      ∑ z : 𝒵, ∑ m : ℳ, ∫ ω in Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}, Ypot x m ω ∂μ := by
    unfold nestedMean
    rw [hpoint, integral_finsetSum (f := fun z ω =>
      ∑ m : ℳ, (Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}).indicator (Ypot x m) ω)]
    · refine Finset.sum_congr rfl fun z _ => ?_
      rw [integral_finsetSum (f := fun m =>
        (Z ⁻¹' {z} ∩ Mpot x' ⁻¹' {m}).indicator (Ypot x m))]
      · refine Finset.sum_congr rfl fun m _ => ?_
        exact integral_indicator
          ((hZ (measurableSet_singleton z)).inter (hM x' (measurableSet_singleton m)))
      · intro m _; exact hint_cell z m
    · intro z _
      exact integrable_finsetSum _ fun m _ => hint_cell z m
  rw [hnested]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun m _ => ?_
  -- Positivity of the conditioning events for this `(z, m)`.
  let Az : Set Ω := Z ⁻¹' {z}
  let Axz : Set Ω := X ⁻¹' {x} ∩ Z ⁻¹' {z}
  let Ax'z : Set Ω := X ⁻¹' {x'} ∩ Z ⁻¹' {z}
  let Axmz : Set Ω := X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}
  have hAz_meas : MeasurableSet Az := hZ (measurableSet_singleton z)
  have hX_meas : MeasurableSet (X ⁻¹' {x}) := hX (measurableSet_singleton x)
  have hX'_meas : MeasurableSet (X ⁻¹' {x'}) := hX (measurableSet_singleton x')
  have hMx_meas : MeasurableSet (Mpot x ⁻¹' {m}) := hM x (measurableSet_singleton m)
  have hMx'_meas : MeasurableSet (Mpot x' ⁻¹' {m}) := hM x' (measurableSet_singleton m)
  have hAxz_meas : MeasurableSet Axz := hX_meas.inter hAz_meas
  have hAxmz_eq : Axmz = X ⁻¹' {x} ∩ Mpot x ⁻¹' {m} ∩ Z ⁻¹' {z} := by
    simp only [Axmz, inter_observedMediator_eq]
  have hAxmz_meas : MeasurableSet Axmz := by
    rw [hAxmz_eq]; exact (hX_meas.inter hMx_meas).inter hAz_meas
  have hAxmz_pos : 0 < μ.real Axmz := hpos x m z
  have hAxz_pos : 0 < μ.real Axz :=
    lt_of_lt_of_le hAxmz_pos (measureReal_mono (by
      intro ω ⟨⟨hx, _⟩, hz⟩; exact ⟨hx, hz⟩))
  have hAx'z_pos : 0 < μ.real Ax'z :=
    lt_of_lt_of_le (hpos x' m z) (measureReal_mono (by
      intro ω ⟨⟨hx', _⟩, hz⟩; exact ⟨hx', hz⟩))
  have hAz_pos : 0 < μ.real Az :=
    lt_of_lt_of_le hAxz_pos (measureReal_mono Set.inter_subset_right)
  have : IsProbabilityMeasure (μ[|Az]) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hAz_pos)
  have : IsProbabilityMeasure (μ[|Axz]) :=
    cond_isProbabilityMeasure (measure_ne_zero_of_measureReal_pos hAxz_pos)
  -- Step 1: Factor `∫_{Az ∩ M(x')=m} Y(x, m) dμ` via `hcross`.
  have hstep1 : ∫ ω in Az ∩ Mpot x' ⁻¹' {m}, Ypot x m ω ∂μ =
      (∫ ω, Ypot x m ω ∂(μ[|Az])) * (μ[|Az]).real (Mpot x' ⁻¹' {m}) * μ.real Az := by
    have hcond_set : ∫ ω in Mpot x' ⁻¹' {m}, Ypot x m ω ∂(μ[|Az]) =
        (μ.real Az)⁻¹ * ∫ ω in Az ∩ Mpot x' ⁻¹' {m}, Ypot x m ω ∂μ := by
      rw [ProbabilityTheory.cond, Measure.restrict_smul, integral_smul_measure, smul_eq_mul,
        ENNReal.toReal_inv, Measure.restrict_restrict hMx'_meas, Set.inter_comm]
      rfl
    have hfac := setIntegral_eq_integral_mul_measureReal_of_indepFun
      (hY x m) (hM x') (measurableSet_singleton m) (hcross x x' m z)
    rw [hcond_set] at hfac
    have hAz_ne : μ.real Az ≠ 0 := hAz_pos.ne'
    calc
      ∫ ω in Az ∩ Mpot x' ⁻¹' {m}, Ypot x m ω ∂μ
          = μ.real Az * ((μ.real Az)⁻¹ * ∫ ω in Az ∩ Mpot x' ⁻¹' {m}, Ypot x m ω ∂μ) := by
            field_simp [hAz_ne]
      _ = μ.real Az * ((∫ ω, Ypot x m ω ∂(μ[|Az])) * (μ[|Az]).real (Mpot x' ⁻¹' {m})) := by
            rw [hfac]
      _ = (∫ ω, Ypot x m ω ∂(μ[|Az])) * (μ[|Az]).real (Mpot x' ⁻¹' {m}) * μ.real Az := by
            ring
  -- Step 2: Identify `(μ[|Az]).real (M(x') = m)` with `condProbMediator μ X Mpot Z m x' z`.
  have hstep2 : (μ[|Az]).real (Mpot x' ⁻¹' {m}) = condProbMediator μ X Mpot Z m x' z := by
    have hind_meas := (hXM x' z).measure_inter_preimage_eq_mul {m} {x'}
      (measurableSet_singleton m) (measurableSet_singleton x')
    have hind_real : (μ[|Az]).real (Mpot x' ⁻¹' {m} ∩ X ⁻¹' {x'}) =
        (μ[|Az]).real (Mpot x' ⁻¹' {m}) * (μ[|Az]).real (X ⁻¹' {x'}) := by
      simp only [Measure.real, Az, hind_meas, ENNReal.toReal_mul]
    have hX'_cond : (μ[|Az]).real (X ⁻¹' {x'}) = μ.real Ax'z / μ.real Az := by
      rw [measureReal_cond_eq_div hAz_meas, Set.inter_comm]
    have hX'_cond_pos : 0 < (μ[|Az]).real (X ⁻¹' {x'}) := by
      rw [hX'_cond]; exact div_pos hAx'z_pos hAz_pos
    have hinter_eq : Az ∩ (Mpot x' ⁻¹' {m} ∩ X ⁻¹' {x'}) =
        observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x'} ∩ Z ⁻¹' {z} := by
      ext ω
      simp only [Az, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, observedMediator]
      constructor
      · rintro ⟨hz, hm, hx'⟩; exact ⟨⟨by rwa [hx'], hx'⟩, hz⟩
      · rintro ⟨⟨hm, hx'⟩, hz⟩; exact ⟨hz, by rwa [hx'] at hm, hx'⟩
    have hnum_cond : (μ[|Az]).real (Mpot x' ⁻¹' {m} ∩ X ⁻¹' {x'}) =
        μ.real (observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x'} ∩ Z ⁻¹' {z}) / μ.real Az := by
      rw [measureReal_cond_eq_div hAz_meas, hinter_eq]
    unfold condProbMediator
    have hAz_ne : μ.real Az ≠ 0 := hAz_pos.ne'
    have hAx'z_ne : μ.real Ax'z ≠ 0 := hAx'z_pos.ne'
    have hdiv : (μ[|Az]).real (Mpot x' ⁻¹' {m}) =
        (μ[|Az]).real (Mpot x' ⁻¹' {m} ∩ X ⁻¹' {x'}) / (μ[|Az]).real (X ⁻¹' {x'}) := by
      rw [hind_real, mul_div_cancel_right₀ _ hX'_cond_pos.ne']
    rw [hdiv, hnum_cond, hX'_cond]
    change (μ.real (observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x'} ∩ Z ⁻¹' {z}) / μ.real Az) /
        (μ.real Ax'z / μ.real Az) =
      μ.real (observedMediator X Mpot ⁻¹' {m} ∩ X ⁻¹' {x'} ∩ Z ⁻¹' {z}) / μ.real Ax'z
    field_simp [hAz_ne, hAx'z_ne]
  -- Step 3: Identify `∫ Y(x, m) ∂(μ[|Az])` with `condMeanOutcome μ X Mpot Ypot Z x m z`.
  have hstep3 : ∫ ω, Ypot x m ω ∂(μ[|Az]) = condMeanOutcome μ X Mpot Ypot Z x m z := by
    have hX_cond_pos : 0 < (μ[|Az]).real (X ⁻¹' {x}) := by
      rw [measureReal_cond_eq_div hAz_meas, Set.inter_comm]
      exact div_pos hAxz_pos hAz_pos
    have h1 : ∫ ω, Ypot x m ω ∂(μ[|Az]) = ∫ ω, Ypot x m ω ∂(μ[|Axz]) := by
      have hc := integral_cond_eq_integral_of_indepFun (hY x m) hX (measurableSet_singleton x)
        (hXY x m z) hX_cond_pos
      rw [cond_cond_eq_cond_inter hAz_meas hX_meas, Set.inter_comm] at hc
      exact hc.symm
    have hM_cond_pos : 0 < (μ[|Axz]).real (Mpot x ⁻¹' {m}) := by
      rw [measureReal_cond_eq_div hAxz_meas]
      have hset : Axz ∩ Mpot x ⁻¹' {m} = Axmz := by
        rw [hAxmz_eq]
        ext ω
        simp only [Axz, Set.mem_inter_iff]
        tauto
      rw [hset]
      exact div_pos hAxmz_pos hAxz_pos
    have h2 : ∫ ω, Ypot x m ω ∂(μ[|Axz]) = ∫ ω, Ypot x m ω ∂(μ[|Axmz]) := by
      have hc := integral_cond_eq_integral_of_indepFun (hY x m) (hM x) (measurableSet_singleton m)
        (hMY x m z) hM_cond_pos
      rw [cond_cond_eq_cond_inter hAxz_meas hMx_meas] at hc
      have hset : Axz ∩ Mpot x ⁻¹' {m} = Axmz := by
        rw [hAxmz_eq]
        ext ω
        simp only [Axz, Set.mem_inter_iff]
        tauto
      rw [hset] at hc
      exact hc.symm
    have h3 : ∫ ω, Ypot x m ω ∂(μ[|Axmz]) = condMeanOutcome μ X Mpot Ypot Z x m z := by
      unfold condMeanOutcome
      change ∫ ω, Ypot x m ω ∂(μ[|Axmz]) = ∫ ω, observedOutcome X Mpot Ypot ω ∂(μ[|Axmz])
      rw [ProbabilityTheory.cond, integral_smul_measure, integral_smul_measure]
      congr 1
      refine setIntegral_congr_fun hAxmz_meas fun ω hω => ?_
      simp only [Axmz, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff] at hω
      simp only [observedOutcome, hω.1.1, hω.1.2]
    exact h1.trans (h2.trans h3)
  rw [hstep1, hstep2, hstep3]

set_option linter.unusedFintypeInType false in
set_option linter.unusedSectionVars false in
/-- **The mediation formula.** Let `μ` be a probability measure on `Ω`; let the
exposure `X : Ω → 𝒳`, the covariates `Z : Ω → 𝒵` and the potential mediators `M(x) : Ω → ℳ` be
measurable with finite value types having measurable singletons; and let the potential outcomes
`Y(x, m) : Ω → ℝ` be measurable and bounded (`|Y(x, m)| ≤ C`). Assume, for all `x, x', m, z`:
* positivity: `P(X = x, M = m, Z = z) > 0`;
* no exposure–outcome confounding: `Y(x, m)` is independent of `X` given `Z = z`;
* no mediator–outcome confounding: `Y(x, m)` is independent of `M(x)` given `X = x, Z = z`;
* no exposure–mediator confounding: `M(x)` is independent of `X` given `Z = z`;
* no exposure-induced mediator–outcome confounding: `Y(x, m)` is independent of `M(x')` given
  `Z = z`.

Then for all `x₀, x₁`, with `P(z) = μ(Z = z)`, the natural direct effect (NDE) and the
total-minus-direct indirect effect (`NIE = TE - NDE`, holding exposure at `x₁` rather than at
`x₀` as in Pearl 2001's `E[Y(x₀, M(x₁))] - E[Y(x₀, M(x₀))]`) satisfy
`E[Y(x₁, M(x₀))] - E[Y(x₀, M(x₀))] = ∑_{z, m} (E[Y | x₁, m, z] - E[Y | x₀, m, z]) P(m | x₀, z) P(z)`
and
`E[Y(x₁, M(x₁))] - E[Y(x₁, M(x₀))] = ∑_{z, m} E[Y | x₁, m, z] (P(m | x₁, z) - P(m | x₀, z)) P(z)`.

Sources: J. Pearl, "Direct and indirect effects", Proc. 17th Conf. Uncertainty in Artificial
Intelligence (2001) 411–420 (arXiv:1301.2300); T. J. VanderWeele and S. Vansteelandt, "Conceptual
issues concerning mediation, interventions and composition", Stat. Interface 2 (2009) 457–468. -/
public theorem mediation_formula (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → 𝒳)
    (Z : Ω → 𝒵) (Mpot : 𝒳 → Ω → ℳ) (Ypot : 𝒳 → ℳ → Ω → ℝ) (hX : Measurable X)
    (hZ : Measurable Z) (hM : ∀ x, Measurable (Mpot x)) (hY : ∀ x m, Measurable (Ypot x m))
    (C : ℝ) (hC : ∀ x m ω, |Ypot x m ω| ≤ C)
    (hpos : ∀ x m z,
      0 < μ.real (X ⁻¹' {x} ∩ observedMediator X Mpot ⁻¹' {m} ∩ Z ⁻¹' {z}))
    (hXY : ∀ x m z, IndepFun (Ypot x m) X (μ[|Z ⁻¹' {z}]))
    (hMY : ∀ x m z, IndepFun (Ypot x m) (Mpot x) (μ[|X ⁻¹' {x} ∩ Z ⁻¹' {z}]))
    (hXM : ∀ x z, IndepFun (Mpot x) X (μ[|Z ⁻¹' {z}]))
    (hcross : ∀ x x' m z, IndepFun (Ypot x m) (Mpot x') (μ[|Z ⁻¹' {z}])) (x₀ x₁ : 𝒳) :
    nestedMean μ Mpot Ypot x₁ x₀ - nestedMean μ Mpot Ypot x₀ x₀ =
        ∑ z, ∑ m, (condMeanOutcome μ X Mpot Ypot Z x₁ m z -
            condMeanOutcome μ X Mpot Ypot Z x₀ m z) *
          condProbMediator μ X Mpot Z m x₀ z * μ.real (Z ⁻¹' {z}) ∧
      nestedMean μ Mpot Ypot x₁ x₁ - nestedMean μ Mpot Ypot x₁ x₀ =
        ∑ z, ∑ m, condMeanOutcome μ X Mpot Ypot Z x₁ m z *
          (condProbMediator μ X Mpot Z m x₁ z - condProbMediator μ X Mpot Z m x₀ z) *
            μ.real (Z ⁻¹' {z}) := by
  have h := nestedMean_eq_sum μ X Z Mpot Ypot hX hZ hM hY C hC hpos hXY hMY hXM hcross
  constructor
  · rw [h x₁ x₀, h x₀ x₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  · rw [h x₁ x₁, h x₁ x₀, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring

end Proofs

end WantedExt.Probability.Statistics.MediationFormulaWanted
