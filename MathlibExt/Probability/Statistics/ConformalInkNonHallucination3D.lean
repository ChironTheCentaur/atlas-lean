/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.EValues
public import MathlibExt.Probability.Statistics.Sequential.Ville
public import MathlibExt.Probability.Statistics.Sequential.ConfidenceSequence
public import MathlibExt.InformationTheory.MeasurePinsker
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Perm
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Decomposition.Hahn
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Algebra.BigOperators.Fin

/-!
# Conformal and Group-Invariance E-Values for 3D Scroll Ink Non-Hallucination

Formalizes finite-sample group-invariance, Monte Carlo, and split-conformal e-values,
arbitrary-dependence e-BH FDR control, cross-scroll anytime-valid product e-processes,
total-variation and covariate-shift robustness bounds, and context-stratified local-slab
non-hallucination guarantees for 3D scroll ink detection.

Reuses `IsEValue`, `IsEProcess`, `IsTestSupermartingale`, `eBHRejections`, and
`integral_falseDiscoveryProportion_eBHRejections_le` from
`MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.EValues`, together with
`Supermartingale.ville_maximal_ineq`, `anytime_coverage_of_eProcess`, and `totalVariationDist`
from `origin/main`.

## References

* V. Vovk and R. Wang, *E-values: Calibration, combination and applications*, Ann. Statist. 49
  (2021), 1736–1754.
* R. Wang and A. Ramdas, *False discovery rate control with e-values*, J. R. Stat. Soc. Ser. B
  84 (2022), 822–852.
* N. W. Koning, *More power by using fewer permutations*, Ann. Statist. / arXiv:2310.01153
  (2024/2025).
* R. F. Barber, E. J. Candès, A. Ramdas and R. J. Tibshirani, *Conformal prediction beyond
  exchangeability*, Ann. Statist. 51 (2023), 816–845.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.ConformalInkNonHallucination3D

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal ProbabilityTheory
open MathlibExt.Probability.Statistics.MultipleTesting
open MathlibExt.Probability.TotalVariationDistance
open MathlibExt.InformationTheory.MeasurePinsker

/-! ## Section 1: E-Value Markov Bound and Arbitrary-Dependence Convex Merging -/

/-- **Type-I error control at threshold `1 / α`.** Rejecting when a valid e-value `E` reaches
`1 / α` has false-positive probability at most `α`. -/
theorem measure_ge_inv_le_of_isEValue {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Ω → ℝ} (hE : IsEValue μ E) {α : ℝ} (hα : 0 < α) :
    μ {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal α :=
  (hE.measure_ge_le (one_div_pos.2 hα)).trans_eq
    (congrArg ENNReal.ofReal (by rw [one_div, inv_inv]))

/-- Under a probability measure, the constant statistic `1` is a valid e-value. -/
theorem isEValue_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : IsEValue μ (fun _ => (1 : ℝ)) where
  nonneg _ := zero_le_one
  measurable := measurable_const
  lintegral_le_one := by simp

/-- **Vovk–Wang convex merging under arbitrary dependence.** Any sub-convex combination
`∑ j ∈ s, w j * E j` (`w j ≥ 0`, `∑ w j ≤ 1`) of arbitrarily dependent valid e-values is a
valid e-value. -/
theorem isEValue_convexComb {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) (w : ι → ℝ) (hw : ∀ j ∈ s, 0 ≤ w j) (hsum : ∑ j ∈ s, w j ≤ 1)
    (E : ι → Ω → ℝ) (hE : ∀ j ∈ s, IsEValue μ (E j)) :
    IsEValue μ (fun ω => ∑ j ∈ s, w j * E j ω) where
  nonneg ω := Finset.sum_nonneg fun j hj => mul_nonneg (hw j hj) ((hE j hj).nonneg ω)
  measurable := Finset.measurable_sum s fun j hj => (hE j hj).measurable.const_mul (w j)
  lintegral_le_one := by
    calc ∫⁻ ω, ENNReal.ofReal (∑ j ∈ s, w j * E j ω) ∂μ
        = ∫⁻ ω, ∑ j ∈ s, ENNReal.ofReal (w j) * ENNReal.ofReal (E j ω) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [ENNReal.ofReal_sum_of_nonneg fun j hj =>
            mul_nonneg (hw j hj) ((hE j hj).nonneg ω)]
          exact Finset.sum_congr rfl fun j hj => ENNReal.ofReal_mul (hw j hj)
      _ = ∑ j ∈ s, ENNReal.ofReal (w j) * ∫⁻ ω, ENNReal.ofReal (E j ω) ∂μ := by
          rw [lintegral_finsetSum s fun j hj => (hE j hj).measurable.ennreal_ofReal.const_mul _]
          exact Finset.sum_congr rfl fun j hj =>
            lintegral_const_mul (ENNReal.ofReal (w j)) (hE j hj).measurable.ennreal_ofReal
      _ ≤ ∑ j ∈ s, ENNReal.ofReal (w j) * 1 := by
          gcongr with j hj
          exact (hE j hj).lintegral_le_one
      _ = ENNReal.ofReal (∑ j ∈ s, w j) := by
          simp_rw [mul_one]
          exact (ENNReal.ofReal_sum_of_nonneg hw).symm
      _ ≤ 1 := ENNReal.ofReal_le_one.2 hsum

/-! ## Section 2: Koning (2025) Group-Invariance & Monte Carlo Permutation E-Values -/

/-- Slot/orbit-normalized nonnegative weight `|ι| · f i / ∑ j, f j`, defaulting to `1` on a
zero sum. Shared normalization core for Koning permutation, Monte Carlo, and split-conformal
e-values. -/
noncomputable def normalizedWeight {ι : Type*} [Fintype ι] (f : ι → ℝ) (i : ι) : ℝ :=
  if ∑ j : ι, f j = 0 then 1 else (Fintype.card ι : ℝ) * f i / ∑ j : ι, f j

private theorem normalizedWeight_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hf : ∀ j, 0 ≤ f j) (i : ι) : 0 ≤ normalizedWeight f i := by
  unfold normalizedWeight
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hf i)) (Finset.sum_nonneg fun _ _ => hf _)

private theorem sum_normalizedWeight {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    ∑ i : ι, normalizedWeight f i = (Fintype.card ι : ℝ) := by
  by_cases hS : ∑ j : ι, f j = 0
  · simp only [normalizedWeight, ite_eq_left hS, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  · simp only [normalizedWeight, ite_eq_right hS]
    rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_cancel_right₀ _ hS]

private theorem normalizedWeight_comp_equiv {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (e : ι ≃ ι) (i : ι) : normalizedWeight (f ∘ e) i = normalizedWeight f (e i) := by
  have hsum : ∑ j : ι, f (e j) = ∑ j : ι, f j := Equiv.sum_comp e f
  unfold normalizedWeight
  simp only [Function.comp_apply, hsum]

private theorem measurable_normalizedWeight {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {f : ι → Ω → ℝ} (hf : ∀ j, Measurable (f j)) (i : ι) :
    Measurable fun ω => normalizedWeight (fun j => f j ω) i := by
  have hsum : Measurable fun ω => ∑ j : ι, f j ω :=
    Finset.measurable_sum Finset.univ fun j _ => hf j
  unfold normalizedWeight
  exact Measurable.ite (measurableSet_eq_fun hsum measurable_const) measurable_const
    (((hf i).const_mul _).div hsum)

private theorem measurePreserving_smul_of_measurable {Ω G : Type*} [MeasurableSpace Ω]
    [SMul G Ω] (μ : Measure Ω) [SMulInvariantMeasure G Ω μ] {g : G}
    (hg : Measurable fun ω : Ω => g • ω) :
    MeasurePreserving (fun ω : Ω => g • ω) μ μ where
  measurable := hg
  map_eq := by
    ext1 s hs
    rw [Measure.map_apply hg hs]
    exact SMulInvariantMeasure.measure_preimage_smul g hs

/-- **Orbit-normalized group-invariance permutation e-value** (Koning 2025):
`E_G(T)(ω) = |G| T(ω) / ∑_{g ∈ G} T(g • ω)`, defaulting to `1` on zero orbits. -/
noncomputable def orbitPermEValue {Ω : Type*} (G : Type*) [Group G] [Fintype G] [MulAction G Ω]
    (T : Ω → ℝ) (ω : Ω) : ℝ :=
  normalizedWeight (fun g : G => T (g • ω)) 1

/-- Nonnegativity of `orbitPermEValue` for nonnegative statistics `T`. -/
theorem orbitPermEValue_nonneg {Ω : Type*} (G : Type*) [Group G] [Fintype G] [MulAction G Ω]
    {T : Ω → ℝ} (hT0 : ∀ ω, 0 ≤ T ω) (ω : Ω) : 0 ≤ orbitPermEValue G T ω :=
  normalizedWeight_nonneg (fun _ => hT0 _) 1

/-- Pointwise orbit normalization: `∑_{h ∈ G} E_G(T)(h • ω) = |G|`. -/
theorem sum_orbitPermEValue_smul {Ω : Type*} (G : Type*) [Group G] [Fintype G] [MulAction G Ω]
    (T : Ω → ℝ) (ω : Ω) :
    ∑ h : G, orbitPermEValue G T (h • ω) = (Fintype.card G : ℝ) := by
  have hrew (h : G) :
      orbitPermEValue G T (h • ω) = normalizedWeight (fun g : G => T (g • ω)) h := by
    have hfn : (fun g : G => T (g • (h • ω))) = (fun g : G => T (g • ω)) ∘ Equiv.mulRight h := by
      funext g; simp [mul_smul]
    calc orbitPermEValue G T (h • ω)
        = normalizedWeight ((fun g : G => T (g • ω)) ∘ Equiv.mulRight h) 1 := by
          rw [orbitPermEValue, hfn]
      _ = normalizedWeight (fun g : G => T (g • ω)) (Equiv.mulRight h 1) :=
          normalizedWeight_comp_equiv _ _ _
      _ = normalizedWeight (fun g : G => T (g • ω)) h := by simp
  simp_rw [hrew]
  exact sum_normalizedWeight _

/-- Measurability of `orbitPermEValue G T`. -/
theorem measurable_orbitPermEValue {Ω : Type*} [MeasurableSpace Ω] (G : Type*) [Group G]
    [Fintype G] [MulAction G Ω] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) : Measurable (orbitPermEValue G T) :=
  measurable_normalizedWeight (fun g => hT.comp (hsmul g)) 1

/-- **Koning (2025), Theorem 1 (exact expectation).** Under a `G`-invariant probability law `μ`,
the orbit-normalized permutation e-value has expectation identically equal to `1`. -/
theorem lintegral_orbitPermEValue_eq_one {Ω : Type*} [MeasurableSpace Ω] (G : Type*) [Group G]
    [Fintype G] [MulAction G Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω) :
    ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T ω) ∂μ = 1 := by
  have hEm := measurable_orbitPermEValue G hsmul hT
  have hG0 : (Fintype.card G : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hGt : (Fintype.card G : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hsum : (Fintype.card G : ENNReal) *
      ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T ω) ∂μ = (Fintype.card G : ENNReal) * 1 := by
    calc (Fintype.card G : ENNReal) * ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T ω) ∂μ
        = ∑ h : G, ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T (h • ω)) ∂μ := by
          have hinv (h : G) :
              ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T (h • ω)) ∂μ =
              ∫⁻ ω, ENNReal.ofReal (orbitPermEValue G T ω) ∂μ :=
            (measurePreserving_smul_of_measurable μ (hsmul h)).lintegral_comp hEm.ennreal_ofReal
          simp_rw [hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ∫⁻ ω, ∑ h : G, ENNReal.ofReal (orbitPermEValue G T (h • ω)) ∂μ :=
          (lintegral_finsetSum Finset.univ fun h _ =>
            (hEm.comp (hsmul h)).ennreal_ofReal).symm
      _ = ∫⁻ _ω, (Fintype.card G : ENNReal) ∂μ := by
          refine lintegral_congr fun ω => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun h _ => orbitPermEValue_nonneg G hT0 (h • ω),
            sum_orbitPermEValue_smul, ENNReal.ofReal_natCast]
      _ = (Fintype.card G : ENNReal) * 1 := by rw [lintegral_const, measure_univ]
  exact (ENNReal.mul_right_inj hG0 hGt).1 hsum

/-- **Exact validity of the orbit-normalized permutation e-value** under a `G`-invariant null
probability law. -/
theorem isEValue_orbitPermEValue {Ω : Type*} [MeasurableSpace Ω] (G : Type*) [Group G]
    [Fintype G] [MulAction G Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω) :
    IsEValue μ (orbitPermEValue G T) where
  nonneg := orbitPermEValue_nonneg G hT0
  measurable := measurable_orbitPermEValue G hsmul hT
  lintegral_le_one := (lintegral_orbitPermEValue_eq_one G μ hsmul hT hT0).le

/-- **Monte Carlo permutation e-value** using `B` random draws `g : Fin B → G` plus the
observed statistic: `(B + 1) T(ω) / (T(ω) + ∑_b T(g_b • ω))`, defaulting to `1` on zero
orbits. -/
noncomputable def mcPermEValue {Ω G : Type*} [SMul G Ω] {B : ℕ}
    (T : Ω → ℝ) (ω : Ω) (g : Fin B → G) : ℝ :=
  if T ω + ∑ b : Fin B, T (g b • ω) = 0 then 1
  else ((B + 1 : ℕ) : ℝ) * T ω / (T ω + ∑ b : Fin B, T (g b • ω))

/-- Nonnegativity of `mcPermEValue` for nonnegative statistics `T`. -/
theorem mcPermEValue_nonneg {Ω G : Type*} [SMul G Ω] {B : ℕ} {T : Ω → ℝ}
    (hT0 : ∀ ω, 0 ≤ T ω) (ω : Ω) (g : Fin B → G) : 0 ≤ mcPermEValue T ω g := by
  unfold mcPermEValue
  split_ifs
  · exact zero_le_one
  · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hT0 ω))
      (add_nonneg (hT0 ω) (Finset.sum_nonneg fun _ _ => hT0 _))

private theorem mcPermEValue_smul_mulRight {Ω G : Type*} [Group G] [MulAction G Ω] {B : ℕ}
    (T : Ω → ℝ) (ω : Ω) (h : G) (g : Fin B → G) :
    mcPermEValue T (h • ω) (fun b => g b * h⁻¹) =
      normalizedWeight (fun i : Fin (B + 1) => T ((Fin.cons (α := fun _ => G) h g i) • ω)) 0 := by
  have hsum : T (h • ω) + ∑ b : Fin B, T ((g b * h⁻¹) • (h • ω)) =
      ∑ i : Fin (B + 1), T ((Fin.cons (α := fun _ => G) h g i) • ω) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_smul, inv_smul_smul]
  unfold mcPermEValue normalizedWeight
  dsimp only
  rw [hsum]
  simp only [Fin.cons_zero, Fintype.card_fin]

private theorem measurable_mcPermEValue_left {Ω G : Type*} [MeasurableSpace Ω] [SMul G Ω] {B : ℕ}
    (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω) {T : Ω → ℝ} (hT : Measurable T)
    (g : Fin B → G) : Measurable fun ω => mcPermEValue T ω g := by
  have hden : Measurable fun ω => T ω + ∑ b : Fin B, T (g b • ω) :=
    hT.add (Finset.measurable_sum Finset.univ fun b _ => hT.comp (hsmul (g b)))
  unfold mcPermEValue
  exact Measurable.ite (measurableSet_eq_fun hden measurable_const) measurable_const
    ((hT.const_mul _).div hden)

/-- Joint measurability of `mcPermEValue` on `Ω × (Fin B → G)` for a finite discrete group `G`. -/
theorem measurable_mcPermEValue {Ω G : Type*} [MeasurableSpace Ω] [SMul G Ω] [Fintype G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] {B : ℕ}
    (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω) {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun x : Ω × (Fin B → G) => mcPermEValue T x.1 x.2 :=
  measurable_from_prod_countable_left fun g => measurable_mcPermEValue_left hsmul hT g

private theorem mcPerm_swap_sum {Ω G : Type*} [MeasurableSpace Ω] [SMul G Ω] [Fintype G] {B : ℕ}
    (μ : Measure Ω) (T : Ω → ℝ) (j : Fin (B + 1)) :
    ∑ k : Fin (B + 1) → G,
        ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) j) ∂μ =
      ∑ k : Fin (B + 1) → G,
        ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) 0) ∂μ := by
  let e : (Fin (B + 1) → G) ≃ (Fin (B + 1) → G) := (Equiv.swap 0 j).arrowCongr (Equiv.refl G)
  refine Fintype.sum_equiv e _ _ fun k => ?_
  have he : e k = k ∘ Equiv.swap 0 j := by ext i; simp [e, Equiv.arrowCongr_apply]
  rw [he]
  refine lintegral_congr fun ω => congrArg ENNReal.ofReal ?_
  rw [show (fun i => T ((k ∘ Equiv.swap 0 j) i • ω)) =
      (fun i => T (k i • ω)) ∘ Equiv.swap 0 j from rfl,
    normalizedWeight_comp_equiv, Equiv.swap_apply_left]

private theorem mcPerm_group_sum {Ω G : Type*} [MeasurableSpace Ω] [Group G] [Fintype G]
    [MulAction G Ω] {B : ℕ} (μ : Measure Ω) [SMulInvariantMeasure G Ω μ]
    (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω) {T : Ω → ℝ} (hT : Measurable T) :
    (Fintype.card G : ENNReal) *
        ∑ g : Fin B → G, ∫⁻ ω, ENNReal.ofReal (mcPermEValue T ω g) ∂μ =
      ∑ k : Fin (B + 1) → G,
        ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) 0) ∂μ := by
  calc (Fintype.card G : ENNReal) *
        ∑ g : Fin B → G, ∫⁻ ω, ENNReal.ofReal (mcPermEValue T ω g) ∂μ
      = ∑ _h : G, ∑ g : Fin B → G, ∫⁻ ω, ENNReal.ofReal (mcPermEValue T ω g) ∂μ := by
        simp [Finset.sum_const]
    _ = ∑ h : G, ∑ g : Fin B → G,
          let c := Fin.cons (α := fun _ => G) h g
          ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (c i • ω)) 0) ∂μ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        let e : (Fin B → G) ≃ (Fin B → G) := Equiv.piCongrRight fun _ => Equiv.mulRight h⁻¹
        rw [← Fintype.sum_equiv e _ _ fun _ => rfl]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← (measurePreserving_smul_of_measurable μ (hsmul h)).lintegral_comp
          (measurable_mcPermEValue_left hsmul hT (e g)).ennreal_ofReal]
        have heg : e g = fun b => g b * h⁻¹ := by ext b; simp [e]
        exact lintegral_congr fun ω => by rw [heg, mcPermEValue_smul_mulRight]
    _ = ∑ k : Fin (B + 1) → G,
          ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) 0) ∂μ := by
        rw [← Fintype.sum_prod_type']
        exact Fintype.sum_equiv (Fin.consEquiv fun _ => G) _ _ fun _ => rfl

private theorem mcPerm_total_sum {Ω G : Type*} [MeasurableSpace Ω] [Group G] [Fintype G]
    [MulAction G Ω] {B : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G Ω μ] (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω)
    {T : Ω → ℝ} (hT : Measurable T) (hT0 : ∀ ω, 0 ≤ T ω) :
    ∑ g : Fin B → G, ∫⁻ ω, ENNReal.ofReal (mcPermEValue T ω g) ∂μ =
      (Fintype.card G : ENNReal) ^ B := by
  set N := Fintype.card G
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hB0 : ((B + 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero B)
  have hBt : ((B + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have htot : ((B + 1 : ℕ) : ENNReal) *
      ((N : ENNReal) * ∑ g : Fin B → G, ∫⁻ ω, ENNReal.ofReal (mcPermEValue T ω g) ∂μ) =
      ((B + 1 : ℕ) : ENNReal) * ((N : ENNReal) * (N : ENNReal) ^ B) := by
    rw [mcPerm_group_sum μ hsmul hT]
    calc ((B + 1 : ℕ) : ENNReal) *
            ∑ k : Fin (B + 1) → G,
              ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) 0) ∂μ
        = ∑ j : Fin (B + 1), ∑ k : Fin (B + 1) → G,
            ∫⁻ ω, ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) j) ∂μ := by
          simp_rw [mcPerm_swap_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
      _ = ∑ k : Fin (B + 1) → G,
            ∫⁻ ω, ∑ j : Fin (B + 1),
              ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) j) ∂μ := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ =>
            (lintegral_finsetSum Finset.univ fun j _ =>
              ENNReal.measurable_ofReal.comp
                (measurable_normalizedWeight (fun i => hT.comp (hsmul (k i))) j)).symm
      _ = ∑ _k : Fin (B + 1) → G, ((B + 1 : ℕ) : ENNReal) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcon : (fun ω => ∑ j : Fin (B + 1),
                ENNReal.ofReal (normalizedWeight (fun i => T (k i • ω)) j)) =
              fun _ => ((B + 1 : ℕ) : ENNReal) := by
            funext ω
            rw [← ENNReal.ofReal_sum_of_nonneg fun j _ =>
                normalizedWeight_nonneg (fun _ => hT0 _) j,
              sum_normalizedWeight, Fintype.card_fin, ENNReal.ofReal_natCast]
          rw [hcon, lintegral_const, measure_univ, mul_one]
      _ = (N : ENNReal) ^ (B + 1) * ((B + 1 : ℕ) : ENNReal) := by
          simp [Finset.sum_const, N]; ring
      _ = ((B + 1 : ℕ) : ENNReal) * ((N : ENNReal) * (N : ENNReal) ^ B) := by
          rw [pow_succ']
          ring
  exact (ENNReal.mul_right_inj hN0 hNt).1 ((ENNReal.mul_right_inj hB0 hBt).1 htot)

/-- **Exact finite-sample expectation of the Monte Carlo permutation e-value** (Koning 2025):
under a `G`-invariant law `μ` and `B` independent uniform draws from `G`, the joint expectation
of `mcPermEValue` equals `1` identically. -/
theorem lintegral_mcPermEValue_eq_one {Ω G : Type*} [MeasurableSpace Ω] [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableSpace G] [DiscreteMeasurableSpace G] (B : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G Ω μ]
    (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω) {T : Ω → ℝ} (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) :
    ∫⁻ x : Ω × (Fin B → G), ENNReal.ofReal (mcPermEValue T x.1 x.2)
      ∂(μ.prod (Measure.pi fun _ : Fin B => uniformOn (Set.univ : Set G))) = 1 := by
  set N := Fintype.card G
  set ν : Measure (Fin B → G) := Measure.pi fun _ : Fin B => uniformOn (Set.univ : Set G)
  have hN0 : (N : ENNReal) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hNt : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hν (g : Fin B → G) : ν {g} = (N : ENNReal)⁻¹ ^ B := by
    simp [ν, Measure.pi_singleton, uniformOn_univ, N]
  have hinner (ω : Ω) : ∫⁻ g, ENNReal.ofReal (mcPermEValue T ω g) ∂ν =
      (N : ENNReal)⁻¹ ^ B * ∑ g : Fin B → G, ENNReal.ofReal (mcPermEValue T ω g) := by
    rw [lintegral_fintype, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [hν, mul_comm]
  rw [lintegral_prod _ (measurable_mcPermEValue hsmul hT).ennreal_ofReal.aemeasurable]
  simp_rw [hinner]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 hN0)),
    lintegral_finsetSum Finset.univ fun g _ =>
      (measurable_mcPermEValue_left hsmul hT g).ennreal_ofReal,
    mcPerm_total_sum μ hsmul hT hT0, ← mul_pow, ENNReal.inv_mul_cancel hN0 hNt, one_pow]

/-- **Validity of the Monte Carlo permutation e-value** under `μ ⊗ Unif(G)^B`. -/
theorem isEValue_mcPermEValue {Ω G : Type*} [MeasurableSpace Ω] [Group G] [Fintype G]
    [MulAction G Ω] [MeasurableSpace G] [DiscreteMeasurableSpace G] (B : ℕ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] [SMulInvariantMeasure G Ω μ]
    (hsmul : ∀ g : G, Measurable fun ω : Ω => g • ω) {T : Ω → ℝ} (hT : Measurable T)
    (hT0 : ∀ ω, 0 ≤ T ω) :
    IsEValue (μ.prod (Measure.pi fun _ : Fin B => uniformOn (Set.univ : Set G)))
      (fun x => mcPermEValue T x.1 x.2) where
  nonneg x := mcPermEValue_nonneg hT0 x.1 x.2
  measurable := measurable_mcPermEValue hsmul hT
  lintegral_le_one := (lintegral_mcPermEValue_eq_one B μ hsmul hT hT0).le

/-! ## Section 3: Split-Conformal Soft-Rank E-Values & Arbitrary-Dependence e-BH -/

/-- **Split-conformal soft-rank e-value** comparing a test observation `z (Fin.last n)` against
`n` exchangeable null-cohort observations through a nonnegative transformed score `φ`. -/
noncomputable def splitConformalSoftRankEValue {Z : Type*} {n : ℕ}
    (φ : Z → ℝ) (z : Fin (n + 1) → Z) : ℝ :=
  normalizedWeight (fun i : Fin (n + 1) => φ (z i)) (Fin.last n)

/-- Nonnegativity of `splitConformalSoftRankEValue`. -/
theorem splitConformalSoftRankEValue_nonneg {Z : Type*} {n : ℕ} {φ : Z → ℝ}
    (hφ0 : ∀ x, 0 ≤ φ x) (z : Fin (n + 1) → Z) : 0 ≤ splitConformalSoftRankEValue φ z :=
  normalizedWeight_nonneg (fun _ => hφ0 _) (Fin.last n)

/-- Measurability of `splitConformalSoftRankEValue`. -/
theorem measurable_splitConformalSoftRankEValue {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    {φ : Z → ℝ} (hφ : Measurable φ) : Measurable (splitConformalSoftRankEValue (n := n) φ) :=
  measurable_normalizedWeight (fun i => hφ.comp (measurable_pi_apply i)) (Fin.last n)

/-- **Exact expectation of the split-conformal soft-rank e-value** under any exchangeable
(coordinate-permutation-invariant) law on `Fin (n + 1) → Z`. -/
theorem lintegral_splitConformalSoftRankEValue_eq_one {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (Fin (n + 1) → Z)) [IsProbabilityMeasure μ]
    (hμ : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun z => z ∘ σ) = μ)
    {φ : Z → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ∫⁻ z, ENNReal.ofReal (splitConformalSoftRankEValue φ z) ∂μ = 1 := by
  have hslot (i : Fin (n + 1)) :
      ∫⁻ z, ENNReal.ofReal (normalizedWeight (fun j => φ (z j)) i) ∂μ =
      ∫⁻ z, ENNReal.ofReal (splitConformalSoftRankEValue φ z) ∂μ := by
    let σ : Equiv.Perm (Fin (n + 1)) := Equiv.swap i (Fin.last n)
    have hmp : MeasurePreserving (fun z : Fin (n + 1) → Z => z ∘ σ) μ μ :=
      ⟨Measurable.of_eval fun j => measurable_pi_apply (σ j), hμ σ⟩
    rw [← hmp.lintegral_comp (measurable_splitConformalSoftRankEValue hφ).ennreal_ofReal]
    refine lintegral_congr fun z => congrArg ENNReal.ofReal ?_
    rw [splitConformalSoftRankEValue,
      show (fun j => φ ((z ∘ σ) j)) = (fun j => φ (z j)) ∘ σ from rfl,
      normalizedWeight_comp_equiv, show σ (Fin.last n) = i from Equiv.swap_apply_right _ _]
  have hn0 : ((n + 1 : ℕ) : ENNReal) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
  have hnt : ((n + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : ((n + 1 : ℕ) : ENNReal) *
      ∫⁻ z, ENNReal.ofReal (splitConformalSoftRankEValue φ z) ∂μ =
      ((n + 1 : ℕ) : ENNReal) * 1 := by
    calc ((n + 1 : ℕ) : ENNReal) * ∫⁻ z, ENNReal.ofReal (splitConformalSoftRankEValue φ z) ∂μ
        = ∑ i : Fin (n + 1),
            ∫⁻ z, ENNReal.ofReal (normalizedWeight (fun j => φ (z j)) i) ∂μ := by
          simp_rw [hslot, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∫⁻ z, ∑ i : Fin (n + 1),
            ENNReal.ofReal (normalizedWeight (fun j => φ (z j)) i) ∂μ :=
          (lintegral_finsetSum Finset.univ fun i _ =>
            ENNReal.measurable_ofReal.comp
              (measurable_normalizedWeight (fun j => hφ.comp (measurable_pi_apply j)) i)).symm
      _ = ∫⁻ _z, ((n + 1 : ℕ) : ENNReal) ∂μ := by
          refine lintegral_congr fun z => ?_
          rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => normalizedWeight_nonneg (fun _ => hφ0 _) i,
            sum_normalizedWeight, Fintype.card_fin, ENNReal.ofReal_natCast]
      _ = ((n + 1 : ℕ) : ENNReal) * 1 := by rw [lintegral_const, measure_univ]
  exact (ENNReal.mul_right_inj hn0 hnt).1 hmul

/-- **Validity of the split-conformal soft-rank e-value** under coordinate-permutation
invariance. -/
theorem isEValue_splitConformalSoftRankEValue {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (μ : Measure (Fin (n + 1) → Z)) [IsProbabilityMeasure μ]
    (hμ : ∀ σ : Equiv.Perm (Fin (n + 1)), μ.map (fun z => z ∘ σ) = μ)
    {φ : Z → ℝ} (hφ : Measurable φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    IsEValue μ (splitConformalSoftRankEValue φ) where
  nonneg := splitConformalSoftRankEValue_nonneg hφ0
  measurable := measurable_splitConformalSoftRankEValue hφ
  lintegral_le_one := (lintegral_splitConformalSoftRankEValue_eq_one μ hμ hφ hφ0).le

/-- **Wang–Ramdas (2022) arbitrary-dependence e-BH FDR bound** (sharp `α |H0| / m` form):
with zero independence and zero PRDS assumptions, e-BH controls `E[FDP] ≤ α |H0| / m`. -/
theorem integral_fdp_eBH_le_card_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m : ℕ} {α : ℝ} (hα : 0 ≤ α) (E : Fin m → Ω → ℝ) (H0 : Finset (Fin m))
    (hnull : ∀ i ∈ H0, IsEValue μ (E i)) (hE : ∀ i ∉ H0, Measurable (E i)) :
    Integrable (fun ω => falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (eBHRejections α fun j => E j ω) ∂μ ≤
        α * H0.card / m := by
  have hmeas : ∀ i, Measurable (E i) := fun i =>
    if hi : i ∈ H0 then (hnull i hi).measurable else hE i hi
  exact integral_falseDiscoveryProportion_le_of_isEBHSelfConsistent hα E H0 hnull _
    (fun _ => eBHRejections_isEBHSelfConsistent α _)
    (measurable_falseDiscoveryProportion_eBHRejections hmeas H0).aemeasurable

/-- **Arbitrary-dependence e-BH FDR control for overlapping 3D CNN patch detectors.** Even
when `m` spatial patches overlap arbitrarily and carry distinct local permutation groups `G i`,
e-BH applied to the orbit-normalized permutation e-values controls FDR at level `α` with zero
independence or PRDS assumptions. -/
theorem integral_fdp_eBH_orbitPerm_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {m : ℕ} {G : Fin m → Type*}
    [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, MulAction (G i) Ω]
    (hsmul : ∀ i (g : G i), Measurable fun ω : Ω => g • ω)
    (T : Fin m → Ω → ℝ) (hTm : ∀ i, Measurable (T i)) (hT0 : ∀ i ω, 0 ≤ T i ω)
    (H0 : Finset (Fin m)) (hinv : ∀ i ∈ H0, SMulInvariantMeasure (G i) Ω μ)
    {α : ℝ} (hα : 0 ≤ α) :
    Integrable (fun ω => falseDiscoveryProportion H0
        (eBHRejections α fun j => orbitPermEValue (G j) (T j) ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0
        (eBHRejections α fun j => orbitPermEValue (G j) (T j) ω) ∂μ ≤ α := by
  refine integral_falseDiscoveryProportion_eBHRejections_le hα
    (fun j => orbitPermEValue (G j) (T j)) H0 (fun i hi => ?_) (fun i _ => ?_)
  · have := hinv i hi
    exact isEValue_orbitPermEValue (G i) μ (hsmul i) (hTm i) (hT0 i)
  · exact measurable_orbitPermEValue (G i) (hsmul i) (hTm i)

/-! ## Section 4: Cross-Scroll Anytime-Valid Product E-Process via Ville's Inequality -/

/-- Cumulative cross-scroll product e-process `M_n(ω) = ∏_{k < n} E_k(ω)`, with `M_0 ≡ 1`. -/
noncomputable def scrollProductEProcess {Ω : Type*} (E : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∏ k ∈ Finset.range n, E k ω

/-- Nonnegativity of `scrollProductEProcess` when each factor `E k` is nonnegative. -/
theorem scrollProductEProcess_nonneg {Ω : Type*} {E : ℕ → Ω → ℝ}
    (hE0 : ∀ k ω, 0 ≤ E k ω) (n : ℕ) (ω : Ω) : 0 ≤ scrollProductEProcess E n ω :=
  Finset.prod_nonneg fun k _ => hE0 k ω

/-- Filtration generated by the first `n` scroll-level e-values `E 0, …, E (n - 1)`. -/
def scrollFiltration {Ω : Type*} [m0 : MeasurableSpace Ω]
    (E : ℕ → Ω → ℝ) (hE : ∀ k, Measurable (E k)) : Filtration ℕ m0 where
  seq n := ⨆ k ∈ {k : ℕ | k < n}, MeasurableSpace.comap (E k) inferInstance
  mono' _ _ hij := biSup_mono fun _ hk => lt_of_lt_of_le hk hij
  le' _ := iSup₂_le fun k _ => (hE k).comap_le

private theorem isEValue_integrable_and_integral_le_one {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {E : Ω → ℝ} (hE : IsEValue μ E) :
    Integrable E μ ∧ ∫ ω, E ω ∂μ ≤ 1 :=
  integrable_and_integral_le_of_lintegral_ofReal_le hE.nonneg hE.measurable.aemeasurable
    zero_le_one (by simpa using hE.lintegral_le_one)

private theorem indep_scrollFiltration {Ω : Type*} [m0 : MeasurableSpace Ω] {μ : Measure Ω}
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) (hind : ProbabilityTheory.iIndepFun E μ)
    (n : ℕ) :
    ProbabilityTheory.Indep (MeasurableSpace.comap (E n) inferInstance)
      (scrollFiltration E hE n) μ := by
  have hdis : Disjoint ({n} : Set ℕ) {k : ℕ | k < n} := by
    rw [Set.disjoint_singleton_left]
    exact lt_irrefl n
  have hfull := ProbabilityTheory.indep_iSup_of_disjoint (fun k => (hE k).comap_le) hind hdis
  rwa [iSup_singleton] at hfull

private theorem stronglyAdapted_scrollProductEProcess {Ω : Type*} [m0 : MeasurableSpace Ω]
    {E : ℕ → Ω → ℝ} (hE : ∀ k, Measurable (E k)) :
    StronglyAdapted (scrollFiltration E hE) (scrollProductEProcess E) := fun n =>
  Finset.stronglyMeasurable_fun_prod (Finset.range n) fun k hk =>
    ((comap_measurable (E k)).mono
      (le_iSup₂ (f := fun j (_ : j ∈ {j : ℕ | j < n}) =>
        MeasurableSpace.comap (E j) inferInstance) k (Finset.mem_range.1 hk))
      le_rfl).stronglyMeasurable

/-- **Cross-scroll product test supermartingale.** For an independent sequence of valid e-values
`E_0, E_1, …`, the cumulative product `M_n = ∏_{k < n} E_k` is a test supermartingale for the
scroll filtration with `M_0 = 1`. -/
theorem isTestSupermartingale_scrollProductEProcess {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hE_val : ∀ k, IsEValue μ (E k)) (hind : ProbabilityTheory.iIndepFun E μ) :
    IsTestSupermartingale μ (scrollFiltration E fun k => (hE_val k).measurable)
      (scrollProductEProcess E) := by
  have hEm : ∀ k, Measurable (E k) := fun k => (hE_val k).measurable
  set 𝒢 : Filtration ℕ m0 := scrollFiltration E hEm
  have hadp := stronglyAdapted_scrollProductEProcess hEm
  have hsplit (n : ℕ) : scrollProductEProcess E (n + 1) = scrollProductEProcess E n * E n :=
    funext fun ω => Finset.prod_range_succ (fun k => E k ω) n
  have h0 : scrollProductEProcess E 0 = fun _ => (1 : ℝ) := by
    funext ω
    simp [scrollProductEProcess]
  have hint : ∀ n, Integrable (scrollProductEProcess E n) μ := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      exact integrable_const 1
    | succ n ih =>
      rw [hsplit n]
      have hind_fun : scrollProductEProcess E n ⟂ᵢ[μ] E n :=
        (ProbabilityTheory.IndepFun_iff_Indep _ _ _).2
          (ProbabilityTheory.indep_of_indep_of_le_left
            (indep_scrollFiltration hEm hind n).symm (hadp n).measurable.comap_le)
      exact hind_fun.integrable_mul ih (isEValue_integrable_and_integral_le_one (hE_val n)).1
  have hcond : ∀ n, μ[scrollProductEProcess E (n + 1) | 𝒢 n] ≤ᵐ[μ] scrollProductEProcess E n := by
    intro n
    have hEn := isEValue_integrable_and_integral_le_one (hE_val n)
    have hpull : μ[scrollProductEProcess E n * E n | 𝒢 n] =ᵐ[μ]
        scrollProductEProcess E n * μ[E n | 𝒢 n] :=
      condExp_mul_of_stronglyMeasurable_left (hadp n) (hsplit n ▸ hint (n + 1)) hEn.1
    have hcondE : μ[E n | 𝒢 n] =ᵐ[μ] fun _ => ∫ ω, E n ω ∂μ :=
      condExp_indep_eq (hEm n).comap_le (𝒢.le n) (comap_measurable (E n)).stronglyMeasurable
        (indep_scrollFiltration hEm hind n)
    rw [hsplit n]
    filter_upwards [hpull, hcondE] with ω hω1 hω2
    rw [hω1, Pi.mul_apply, hω2]
    exact mul_le_of_le_one_right
      (scrollProductEProcess_nonneg (fun k => (hE_val k).nonneg) n ω) hEn.2
  refine ⟨supermartingale_nat hadp hint hcond,
    fun n ω => scrollProductEProcess_nonneg (fun k => (hE_val k).nonneg) n ω, ?_⟩
  rw [h0, integral_const, probReal_univ, smul_eq_mul, mul_one]

/-- The cross-scroll cumulative product of independent valid e-values is an e-process. -/
theorem isEProcess_scrollProductEProcess {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hE_val : ∀ k, IsEValue μ (E k)) (hind : ProbabilityTheory.iIndepFun E μ) :
    IsEProcess μ (scrollFiltration E fun k => (hE_val k).measurable) (scrollProductEProcess E) :=
  (isTestSupermartingale_scrollProductEProcess μ hE_val hind).isEProcess

/-- **Cross-scroll anytime-valid stopping bound (`ENNReal` form).** Optional continuation across
independent held-out scrolls satisfies `μ {∃ n, 1 / α ≤ M_n} ≤ α` with zero alpha-spending
penalty. -/
theorem crossScroll_product_eProcess_anytime_valid {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hE_val : ∀ k, IsEValue μ (E k)) (hind : ProbabilityTheory.iIndepFun E μ)
    {α : ℝ} (hα : 0 < α) :
    μ {ω | ∃ n, 1 / α ≤ scrollProductEProcess E n ω} ≤ ENNReal.ofReal α :=
  ((isEProcess_scrollProductEProcess μ hE_val hind).measure_exists_ge_le
    (one_div_pos.2 hα)).trans_eq (congrArg ENNReal.ofReal (by rw [one_div, inv_inv]))

/-- **Cross-scroll anytime-valid stopping bound (`μ.real` form via `Sequential.Ville`).** -/
theorem crossScroll_product_eProcess_anytime_valid_real {Ω : Type*} [m0 : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {E : ℕ → Ω → ℝ}
    (hE_val : ∀ k, IsEValue μ (E k)) (hind : ProbabilityTheory.iIndepFun E μ)
    {α : ℝ} (hα : 0 < α) :
    μ.real {ω | ∃ n, 1 / α ≤ scrollProductEProcess E n ω} ≤ α := by
  have htsm := isTestSupermartingale_scrollProductEProcess μ hE_val hind
  have ha : (0 : ℝ) < 1 / α := one_div_pos.2 hα
  have hV := htsm.supermartingale.ville_maximal_ineq (fun n ω => htsm.nonneg n ω) ha
  have h1 : (1 / α) * μ.real {ω | ∃ n, 1 / α ≤ scrollProductEProcess E n ω} ≤ (1 / α) * α := by
    rw [one_div_mul_cancel hα.ne']
    exact hV.trans htsm.integral_zero_le_one
  exact le_of_mul_le_mul_left h1 ha

/-- **Cross-scroll anytime-valid confidence sequence** via `Sequential.ConfidenceSequence`. -/
theorem crossScroll_product_confSeq_anytime_coverage {Θ Ω : Type*} [m0 : MeasurableSpace Ω]
    {μ : Θ → Measure Ω} [∀ θ, IsProbabilityMeasure (μ θ)]
    {E : Θ → ℕ → Ω → ℝ} (hE_val : ∀ θ k, IsEValue (μ θ) (E θ k))
    (hind : ∀ θ, ProbabilityTheory.iIndepFun (E θ) (μ θ))
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ θ, (μ θ).real {ω | ∀ n, θ ∈ confSeqOfEProcess
      (fun t m x => scrollProductEProcess (E t) m x) α n ω} ≥ 1 - α := by
  have htsm := fun θ => isTestSupermartingale_scrollProductEProcess (μ θ) (hE_val θ) (hind θ)
  exact anytime_coverage_of_eProcess hα (fun θ => (htsm θ).supermartingale)
    (fun θ n ω => (htsm θ).nonneg n ω) (fun θ => (htsm θ).integral_zero_le_one)

/-- **Stopped cross-scroll e-BH FDR control.** Applying e-BH at any bounded stopping time `τ`
for a common filtration `𝒢` carrying scroll e-processes controls `E[FDP] ≤ α` under arbitrary
dependence across hypotheses. -/
theorem crossScroll_product_eBH_stopped_fdr {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {m : ℕ} {α : ℝ} (hα : 0 ≤ α) {𝒢 : Filtration ℕ m0}
    (E : Fin m → ℕ → Ω → ℝ) (H0 : Finset (Fin m)) (hnull : ∀ i ∈ H0, IsEProcess μ 𝒢 (E i))
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime 𝒢 τ) {N : ℕ} (hbdd : ∀ ω, τ ω ≤ N)
    (hE : ∀ i ∉ H0, Measurable (stoppedValue (E i) τ)) :
    Integrable (fun ω =>
        falseDiscoveryProportion H0 (eBHRejections α fun j => stoppedValue (E j) τ ω)) μ ∧
      ∫ ω, falseDiscoveryProportion H0 (eBHRejections α fun j => stoppedValue (E j) τ ω) ∂μ ≤
        α :=
  integral_falseDiscoveryProportion_eBHRejections_stoppedValue_le hα E H0 hnull hτ hbdd hE

/-! ## Section 5: Cross-Scroll Total-Variation & Covariate-Shift Robustness -/

/-- **Additive TV shift bound for any (possibly unbounded) valid e-value.** If `E` is a valid
e-value under the calibration-scroll null law `μ`, then under a shifted target-scroll law `ν`,
`ν {1 / α ≤ E} ≤ α + d_TV(μ, ν)`. -/
theorem measureReal_ge_inv_le_add_tv_of_isEValue {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Ω → ℝ} (hE : IsEValue μ E) {α : ℝ} (hα : 0 < α) :
    ν.real {ω | 1 / α ≤ E ω} ≤ α + totalVariationDist μ ν := by
  have hA : MeasurableSet {ω | 1 / α ≤ E ω} := measurableSet_le measurable_const hE.measurable
  have htv := abs_sub_le_totalVariationDist (μ := μ) (ν := ν) hA
  have hμ : μ.real {ω | 1 / α ≤ E ω} ≤ α :=
    ENNReal.toReal_le_of_le_ofReal hα.le (measure_ge_inv_le_of_isEValue hE hα)
  have hsub : ν.real {ω | 1 / α ≤ E ω} - μ.real {ω | 1 / α ≤ E ω} ≤ totalVariationDist μ ν := by
    have := (abs_sub_le_iff.1 htv).2
    linarith
  linarith

/-- **Hahn-decomposition expectation bound under total variation shift.** For any measurable
function `0 ≤ E ≤ B` on a probability space, `∫ E dν ≤ ∫ E dμ + B · d_TV(μ, ν)`. -/
theorem integral_le_add_mul_tv_of_bdd {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Ω → ℝ} (hEm : Measurable E) (hE0 : ∀ ω, 0 ≤ E ω) {B : ℝ} (hEB : ∀ ω, E ω ≤ B) :
    ∫ ω, E ω ∂ν ≤ ∫ ω, E ω ∂μ + B * totalVariationDist μ ν := by
  have hint (ρ : Measure Ω) [IsFiniteMeasure ρ] : Integrable E ρ :=
    (integrable_const B).mono' hEm.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hE0 ω)]
      exact hEB ω)
  obtain ⟨s, h⟩ := exists_isHahnDecomposition μ ν
  have hsub_on : ∫ ω in s, (B - E ω) ∂μ ≤ ∫ ω in s, (B - E ω) ∂ν :=
    integral_mono_measure h.le_on (ae_of_all _ fun ω => sub_nonneg.2 (hEB ω))
      ((integrable_const B).sub (hint ν).integrableOn)
  rw [integral_sub (integrable_const B) (hint μ).integrableOn,
    integral_sub (integrable_const B) (hint ν).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hsub_on
  have hcompl_le : ∫ ω in sᶜ, E ω ∂ν ≤ ∫ ω in sᶜ, E ω ∂μ :=
    integral_mono_measure h.ge_on_compl (ae_of_all _ hE0) (hint μ).integrableOn
  have hμ_split := integral_add_compl h.measurableSet (hint μ)
  have hν_split := integral_add_compl h.measurableSet (hint ν)
  have htv := totalVariationDist_eq_of_isHahnDecomposition h
  have halg : B * (ν.real s - μ.real s) = ν.real s * B - μ.real s * B := by ring
  rw [htv, halg]
  linarith

/-- **TV-rescaled e-value validity.** If `E` is a valid e-value under `μ` bounded by `B ≥ 0`
and `d_TV(μ, ν) ≤ Δ` (`0 ≤ Δ`), then `E / (1 + B Δ)` is a valid e-value under `ν`. -/
theorem isEValue_div_tvShift {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Ω → ℝ} (hE : IsEValue μ E) {B Δ : ℝ} (hB : 0 ≤ B) (hEB : ∀ ω, E ω ≤ B)
    (hΔ0 : 0 ≤ Δ) (hΔ : totalVariationDist μ ν ≤ Δ) :
    IsEValue ν (fun ω => E ω / (1 + B * Δ)) := by
  have hden_pos : 0 < 1 + B * Δ := by positivity
  have hint_ν : Integrable E ν :=
    (integrable_const B).mono' hE.measurable.aestronglyMeasurable (ae_of_all _ fun ω => by
      rw [Real.norm_of_nonneg (hE.nonneg ω)]
      exact hEB ω)
  have hmean_ν : ∫ ω, E ω ∂ν ≤ 1 + B * Δ := by
    calc ∫ ω, E ω ∂ν ≤ ∫ ω, E ω ∂μ + B * totalVariationDist μ ν :=
          integral_le_add_mul_tv_of_bdd μ ν hE.measurable hE.nonneg hEB
      _ ≤ 1 + B * Δ := add_le_add (isEValue_integrable_and_integral_le_one hE).2
          (mul_le_mul_of_nonneg_left hΔ hB)
  refine IsEValue.of_integral_le_one (fun ω => div_nonneg (hE.nonneg ω) hden_pos.le)
    (hE.measurable.div_const _) (hint_ν.div_const _) ?_
  rw [integral_div, div_le_one hden_pos]
  exact hmean_ν

/-- **Bounded e-value TV shift rejection bound.** Under `0 ≤ E ≤ B` and `d_TV(μ, ν) ≤ Δ`,
rejecting at threshold `1 / α` on the target scroll has false-positive rate at most
`α (1 + B Δ)`. -/
theorem tv_shift_eValue_bound {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Ω → ℝ} (hE : IsEValue μ E) {B Δ α : ℝ} (hB : 0 ≤ B) (hEB : ∀ ω, E ω ≤ B)
    (hΔ0 : 0 ≤ Δ) (hΔ : totalVariationDist μ ν ≤ Δ) (hα : 0 < α) :
    ν {ω | 1 / α ≤ E ω} ≤ ENNReal.ofReal (α * (1 + B * Δ)) := by
  have hden_pos : 0 < 1 + B * Δ := by positivity
  have hEv := isEValue_div_tvShift μ ν hE hB hEB hΔ0 hΔ
  have hc_pos : 0 < (1 / α) / (1 + B * Δ) := div_pos (one_div_pos.2 hα) hden_pos
  have hset : {ω | 1 / α ≤ E ω} = {ω | (1 / α) / (1 + B * Δ) ≤ E ω / (1 + B * Δ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, div_le_iff₀ hden_pos, div_mul_cancel₀ _ hden_pos.ne']
  rw [hset]
  exact (hEv.measure_ge_le hc_pos).trans_eq
    (congrArg ENNReal.ofReal (by rw [inv_div, div_eq_mul_inv, one_div, inv_inv, mul_comm]))

/-- **Importance-reweighted e-value validity under known density ratio `w = dν / dμ`.** -/
theorem isEValue_importanceReweighted {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E w : Ω → ℝ} (hE : IsEValue μ E) (hw : Measurable w) (hw_pos : ∀ ω, 0 < w ω) :
    IsEValue (μ.withDensity fun ω => ENNReal.ofReal (w ω)) (fun ω => E ω / w ω) where
  nonneg ω := div_nonneg (hE.nonneg ω) (hw_pos ω).le
  measurable := hE.measurable.div hw
  lintegral_le_one := by
    rw [lintegral_withDensity_eq_lintegral_mul μ (f := fun ω => ENNReal.ofReal (w ω))
      (g := fun ω => ENNReal.ofReal (E ω / w ω)) hw.ennreal_ofReal
      (hE.measurable.div hw).ennreal_ofReal]
    have hcon : ∫⁻ ω, ((fun x => ENNReal.ofReal (w x)) *
        fun x => ENNReal.ofReal (E x / w x)) ω ∂μ = ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ := by
      refine lintegral_congr fun ω => ?_
      simp only [Pi.mul_apply]
      rw [← ENNReal.ofReal_mul (hw_pos ω).le, mul_div_cancel₀ _ (hw_pos ω).ne']
    rw [hcon]
    exact hE.lintegral_le_one

/-- **Radon–Nikodym covariate-shift e-value validity** (companion to `ConformalCovariateShift`):
whenever `ν ≪ μ`, dividing any `μ`-valid e-value by `(dν/dμ).toReal` yields a `ν`-valid
e-value without requiring positivity of the density ratio. -/
theorem isEValue_rnDeriv_reweighted {Ω : Type*} [MeasurableSpace Ω]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hac : ν ≪ μ)
    {E : Ω → ℝ} (hE : IsEValue μ E) :
    IsEValue ν (fun ω => E ω / (ν.rnDeriv μ ω).toReal) where
  nonneg ω := div_nonneg (hE.nonneg ω) ENNReal.toReal_nonneg
  measurable := hE.measurable.div (Measure.measurable_rnDeriv ν μ).ennreal_toReal
  lintegral_le_one := by
    have hwd : ν = μ.withDensity (ν.rnDeriv μ) := (Measure.withDensity_rnDeriv_eq ν μ hac).symm
    have hm_g : Measurable fun ω => ENNReal.ofReal (E ω / (ν.rnDeriv μ ω).toReal) :=
      (hE.measurable.div (Measure.measurable_rnDeriv ν μ).ennreal_toReal).ennreal_ofReal
    nth_rw 1 [hwd]
    rw [lintegral_withDensity_eq_lintegral_mul μ (Measure.measurable_rnDeriv ν μ) hm_g]
    calc ∫⁻ ω, (ν.rnDeriv μ *
          fun x => ENNReal.ofReal (E x / (ν.rnDeriv μ x).toReal)) ω ∂μ
        ≤ ∫⁻ ω, ENNReal.ofReal (E ω) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top ν μ] with ω hlt
          simp only [Pi.mul_apply]
          by_cases h0 : ν.rnDeriv μ ω = 0
          · simp [h0]
          · have hw_pos : 0 < (ν.rnDeriv μ ω).toReal := ENNReal.toReal_pos h0 hlt.ne
            nth_rw 1 [← ENNReal.ofReal_toReal hlt.ne]
            rw [← ENNReal.ofReal_mul hw_pos.le, mul_div_cancel₀ _ hw_pos.ne']
      _ ≤ 1 := hE.lintegral_le_one

/-! ## Section 6: Stratified Local-Slab Non-Hallucination & Signal Separation -/

/-- A stratified 3D scroll patch pairing a thin recto subsurface micro-morphology slab `loc`
with its macroscopic large-window surrounding context `ctx`. -/
@[ext]
structure StratifiedPatch (Ω_loc Ω_ctx : Type*) where
  /-- Thin recto subsurface micro-morphology slab. -/
  loc : Ω_loc
  /-- Macroscopic large-window surrounding context. -/
  ctx : Ω_ctx

/-- Equivalence identifying `StratifiedPatch Ω_loc Ω_ctx` with `Ω_loc × Ω_ctx`. -/
def StratifiedPatch.toProdEquiv (Ω_loc Ω_ctx : Type*) :
    StratifiedPatch Ω_loc Ω_ctx ≃ Ω_loc × Ω_ctx where
  toFun p := (p.loc, p.ctx)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instMeasurableSpaceStratifiedPatch {Ω_loc Ω_ctx : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] :
    MeasurableSpace (StratifiedPatch Ω_loc Ω_ctx) :=
  MeasurableSpace.comap (StratifiedPatch.toProdEquiv Ω_loc Ω_ctx) inferInstance

/-- Local-slab group action: `G` permutes the local subsurface slab `loc` while leaving the
macroscopic context `ctx` strictly fixed. -/
instance instMulActionStratifiedPatch {G Ω_loc Ω_ctx : Type*} [Monoid G] [MulAction G Ω_loc] :
    MulAction G (StratifiedPatch Ω_loc Ω_ctx) where
  smul g p := ⟨g • p.loc, p.ctx⟩
  one_smul p := by
    change StratifiedPatch.mk ((1 : G) • p.loc) p.ctx = p
    simp
  mul_smul g₁ g₂ p := by
    change StratifiedPatch.mk ((g₁ * g₂) • p.loc) p.ctx =
      StratifiedPatch.mk (g₁ • (g₂ • p.loc)) p.ctx
    simp [mul_smul]

/-- Projection onto the local subsurface slab is measurable. -/
theorem StratifiedPatch.measurable_loc {Ω_loc Ω_ctx : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] :
    Measurable fun p : StratifiedPatch Ω_loc Ω_ctx => p.loc :=
  measurable_fst.comp (comap_measurable _)

/-- Projection onto the macroscopic surround is measurable. -/
theorem StratifiedPatch.measurable_ctx {Ω_loc Ω_ctx : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] :
    Measurable fun p : StratifiedPatch Ω_loc Ω_ctx => p.ctx :=
  measurable_snd.comp (comap_measurable _)

/-- If `g • ·` is measurable on `Ω_loc`, then the context-fixing action on `StratifiedPatch`
is measurable. -/
theorem StratifiedPatch.measurable_smul {G Ω_loc Ω_ctx : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] [Monoid G] [MulAction G Ω_loc]
    {g : G} (hg : Measurable fun x : Ω_loc => g • x) :
    Measurable fun p : StratifiedPatch Ω_loc Ω_ctx => g • p := by
  rw [measurable_iff_comap_le]
  change (MeasurableSpace.comap (StratifiedPatch.toProdEquiv Ω_loc Ω_ctx) inferInstance).comap
    (fun p : StratifiedPatch Ω_loc Ω_ctx => g • p) ≤ instMeasurableSpaceStratifiedPatch
  rw [MeasurableSpace.comap_comp]
  exact ((hg.comp StratifiedPatch.measurable_loc).prodMk StratifiedPatch.measurable_ctx).comap_le

/-- A detector `T` is a **pure context hallucinator** if its score depends solely on the
macroscopic surrounding context `p.ctx` and not on the local subsurface slab `p.loc`. -/
def IsPureContextHallucinator {Ω_loc Ω_ctx : Type*}
    (T : StratifiedPatch Ω_loc Ω_ctx → ℝ) : Prop :=
  ∃ f : Ω_ctx → ℝ, ∀ p, T p = f p.ctx

/-- **Stratified local-slab null validity.** Under any `G`-invariant local-slab null law `μ`,
the orbit-normalized permutation e-value is an exact e-value for every measurable nonnegative
large-window neural detector `T`. -/
theorem isEValue_stratifiedLocalSlab {Ω_loc Ω_ctx G : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] [Group G] [Fintype G] [MulAction G Ω_loc]
    (μ : Measure (StratifiedPatch Ω_loc Ω_ctx)) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure G (StratifiedPatch Ω_loc Ω_ctx) μ]
    (hsmul : ∀ g : G, Measurable fun x : Ω_loc => g • x)
    {T : StratifiedPatch Ω_loc Ω_ctx → ℝ} (hT : Measurable T) (hT0 : ∀ p, 0 ≤ T p) :
    IsEValue μ (orbitPermEValue G T) :=
  isEValue_orbitPermEValue G μ (fun g => StratifiedPatch.measurable_smul (hsmul g)) hT hT0

/-- **Pure-context hallucinator collapse (`E ≡ 1` identically).** Any detector depending only
on the macroscopic context `p.ctx` is constant on every local-slab `G`-orbit, forcing its
orbit-normalized e-value to equal `1` at every patch `p`. -/
theorem pureContextHallucinator_orbitPermEValue_eq_one {Ω_loc Ω_ctx G : Type*}
    [Group G] [Fintype G] [MulAction G Ω_loc]
    {T : StratifiedPatch Ω_loc Ω_ctx → ℝ} (hH : IsPureContextHallucinator T)
    (p : StratifiedPatch Ω_loc Ω_ctx) :
    orbitPermEValue G T p = 1 := by
  obtain ⟨f, hf⟩ := hH
  have hconst : ∀ g : G, T (g • p) = f p.ctx := fun g => hf (g • p)
  unfold orbitPermEValue normalizedWeight
  simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases h0 : (Fintype.card G : ℝ) * f p.ctx = 0
  · exact ite_eq_left h0
  · rw [ite_eq_right h0, div_self h0]

/-- **Exact zero false-discovery rate for pure-context hallucinators.** For every `α ∈ (0, 1)`
and every measure `μ` (even without `G`-invariance or under arbitrary scroll shift), a pure
context hallucinator has zero probability of reaching the rejection threshold `1 / α`. -/
theorem pureContextHallucinator_zero_false_discovery {Ω_loc Ω_ctx G : Type*}
    [MeasurableSpace Ω_loc] [MeasurableSpace Ω_ctx] [Group G] [Fintype G] [MulAction G Ω_loc]
    (μ : Measure (StratifiedPatch Ω_loc Ω_ctx))
    {T : StratifiedPatch Ω_loc Ω_ctx → ℝ} (hH : IsPureContextHallucinator T)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    μ {p | 1 / α ≤ orbitPermEValue G T p} = 0 := by
  have hlt : (1 : ℝ) < 1 / α := (one_lt_div hα.1).2 hα.2
  have hemp : {p | 1 / α ≤ orbitPermEValue G T p} = ∅ := by
    ext p
    have hlt' : (1 : ℝ) < α⁻¹ := by simpa only [one_div] using hlt
    simp [pureContextHallucinator_orbitPermEValue_eq_one hH p, not_le.2 hlt']
  rw [hemp, measure_empty]

/-- **Empty e-BH discovery set for pure-context hallucinators.** For any family of `m` pure
context hallucinators and any level `α < 1`, e-BH produces zero rejections at every patch `p`. -/
theorem pureContextHallucinator_eBH_empty {Ω_loc Ω_ctx : Type*} {m : ℕ}
    {G : Fin m → Type*} [∀ i, Group (G i)] [∀ i, Fintype (G i)] [∀ i, MulAction (G i) Ω_loc]
    {T : Fin m → StratifiedPatch Ω_loc Ω_ctx → ℝ}
    (hH : ∀ i, IsPureContextHallucinator (T i)) {α : ℝ} (hα1 : α < 1)
    (p : StratifiedPatch Ω_loc Ω_ctx) :
    eBHRejections α (fun j => orbitPermEValue (G j) (T j) p) = ∅ := by
  have he : (fun j => orbitPermEValue (G j) (T j) p) = fun _ => (1 : ℝ) :=
    funext fun j => pureContextHallucinator_orbitPermEValue_eq_one (hH j) p
  rw [he]
  have hidx : eBHIndex α (fun _ : Fin m => (1 : ℝ)) = 0 := by
    by_contra hk0
    have hk_pos : 0 < eBHIndex α (fun _ : Fin m => (1 : ℝ)) := Nat.pos_of_ne_zero hk0
    have hk_le : eBHIndex α (fun _ : Fin m => (1 : ℝ)) ≤ m := eBHIndex_le α _
    have hcnt : eBHCount α (fun _ : Fin m => (1 : ℝ)) (eBHIndex α (fun _ : Fin m => (1 : ℝ))) =
        0 := by
      unfold eBHCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      push Not
      have hk_r : (0 : ℝ) < eBHIndex α (fun _ : Fin m => (1 : ℝ)) := by exact_mod_cast hk_pos
      have hm_r : (eBHIndex α (fun _ : Fin m => (1 : ℝ)) : ℝ) ≤ m := by exact_mod_cast hk_le
      calc α * (eBHIndex α (fun _ : Fin m => (1 : ℝ)) : ℝ) * 1
          = α * (eBHIndex α (fun _ : Fin m => (1 : ℝ)) : ℝ) := mul_one _
        _ < 1 * (eBHIndex α (fun _ : Fin m => (1 : ℝ)) : ℝ) :=
            mul_lt_mul_of_pos_right hα1 hk_r
        _ ≤ m := by rwa [one_mul]
    have hmem := (Finset.mem_filter.1 (eBHIndex_mem α (fun _ : Fin m => (1 : ℝ)))).2
    omega
  unfold eBHRejections
  rw [hidx, Finset.filter_eq_empty_iff]
  intro i _
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast i.pos
  simp [not_le.2 hm_pos]

/-- **Unique local-slab signal attains maximal orbit e-value `|G|`.** If `T ω > 0` and
`T (g • ω) = 0` for every non-identity `g ≠ 1`, then `orbitPermEValue G T ω = |G|`. -/
theorem orbitPermEValue_eq_card_of_unique_spike {Ω : Type*} (G : Type*) [Group G] [Fintype G]
    [MulAction G Ω] {T : Ω → ℝ} {ω : Ω} (hpos : 0 < T ω)
    (hzero : ∀ g : G, g ≠ 1 → T (g • ω) = 0) :
    orbitPermEValue G T ω = (Fintype.card G : ℝ) := by
  have hsum : ∑ g : G, T (g • ω) = T ω := by
    rw [Finset.sum_eq_single (1 : G) (fun g _ hg => hzero g hg)
      (fun h => absurd (Finset.mem_univ (1 : G)) h), one_smul]
  unfold orbitPermEValue normalizedWeight
  dsimp only
  rw [one_smul, hsum, ite_eq_right hpos.ne', mul_div_cancel_right₀ _ hpos.ne']

/-- **Positive-signal separation witness.** Whenever a subsurface ink detector `T_sig` uniquely
spikes on the true local slab `p` and `|G| ≥ 1 / α`, `T_sig` strictly clears the rejection
threshold `1 / α` while every pure-context hallucinator `T_hall` remains strictly below `1 / α`.
-/
theorem positive_signal_separation_witness {Ω_loc Ω_ctx G : Type*}
    [Group G] [Fintype G] [MulAction G Ω_loc]
    {T_hall T_sig : StratifiedPatch Ω_loc Ω_ctx → ℝ}
    (hH : IsPureContextHallucinator T_hall) {p : StratifiedPatch Ω_loc Ω_ctx}
    (hpos : 0 < T_sig p) (hzero : ∀ g : G, g ≠ 1 → T_sig (g • p) = 0)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hcard : 1 / α ≤ (Fintype.card G : ℝ)) :
    orbitPermEValue G T_hall p < 1 / α ∧ 1 / α ≤ orbitPermEValue G T_sig p := by
  refine ⟨?_, ?_⟩
  · rw [pureContextHallucinator_orbitPermEValue_eq_one hH p]
    exact (one_lt_div hα.1).2 hα.2
  · rw [orbitPermEValue_eq_card_of_unique_spike G hpos hzero]
    exact hcard

end MathlibExt.Probability.Statistics.ConformalInkNonHallucination3D
