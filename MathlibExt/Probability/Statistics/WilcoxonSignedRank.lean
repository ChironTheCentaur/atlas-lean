/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import MathlibExt.Probability.Statistics.Measurement.Scales
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Wilcoxon signed-rank test: exact null law and moments

This file formalizes Wilcoxon's signed-rank statistic `W⁺` and proves its exact null distribution,
moments, symmetry, and worked numerical tables:

1. `measureReal_signedRankStatistic_eq`: for independent continuous random variables `D_1, …, D_n`
   whose laws have no atoms and are symmetric about `0`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.
2. `measureReal_signedRankStatistic_eq_of_gaussian`: Wilcoxon's centered Gaussian null as a
   corollary.
3. `subsetSum_moments_symm`: the null law has mean `n(n + 1)/4`, variance `n(n + 1)(2n + 1)/24`,
   and symmetry `c_n(t) = c_n(n(n + 1)/2 - t)` for `t ≤ n(n + 1)/2`.
4. `subsetSumCount_examples`: Wilcoxon's worked counts `∑_{t ≤ 24} c_{15}(t) = 676` and
   `∑_{t ≤ 3} c_8(t) = 5`.

## Proof outline

* **Exact null law.** By `iIndepFun.map_fun_eq_pi_map` and coordinate symmetry, the product law
  `P = Measure.pi (fun i => μ.map (D i))` is invariant under every sign-flip map `flip ε`
  (`ε : Fin n → Bool`). Averaging `1_{W⁺ ∘ flip ε = t}` over all `2ⁿ` sign flips and using that
  zeros and absolute-value ties have `P`-measure `0` (via `NoAtoms` and Tonelli), each good sample
  has a bijection `Fin n ≃ Fin n` sending indices to ranks `1, …, n`, giving exact fiber cardinality
  `c_n(t)`.
* **Gaussian null.** Every finite measure on `ℝ` with `NullSingletonClass` has `NoAtoms` (proved
  by dyadic bisection of any measurable set), and `gaussianReal 0 σsq` is symmetric by
  `gaussianReal_map_neg`.
* **Moments and symmetry.** Re-centering `1_{j ∈ S} - 1/2` gives orthogonality across distinct
  coordinates via the coordinate-toggle involution `S ↦ symmDiff S {j}`, and complementation
  `S ↦ Sᶜ` gives symmetry.
* **Worked counts.** The Pascal-type recurrence
  `c_{n+1}(t) = c_n(t) + c_n(t - (n + 1))` bridges `subsetSumCount` to a small dynamic-programming
  table checked in the kernel.

## References

* F. Wilcoxon, *Individual comparisons by ranking methods*, Biometrics Bull. 1 (1945), 80–83.
-/

@[expose] public section

namespace WantedExt.Probability.Statistics.WilcoxonSignedRankWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Measurement (sampleRank sampleRank_lt_sampleRank_iff)

/-- **Signed-rank statistic.** The statistic `W⁺`, the sum over the positive `x_i` of the rank
`sampleRank (fun j => |x j|) i = 1 + #{j | |x_j| < |x_i|}` of `|x_i|`. -/
noncomputable def signedRankStatistic {n : ℕ} (x : Fin n → ℝ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => 0 < x i), sampleRank (fun j => |x j|) i

/-- **Number of subsets with a given sum.** The number `c_n(t)` of subsets of `{1, …, n}` with
sum `t`. -/
def subsetSumCount (n t : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin n))).filter
    fun S : Finset (Fin n) => (∑ j ∈ S, ((j : ℕ) + 1)) = t).card

section Proofs

/-! ### Part 1: Sign-flip invariance and exact null law -/

private def flipSign {n : ℕ} (ε : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if ε i then -x i else x i

private lemma measurable_flipSign {n : ℕ} (ε : Fin n → Bool) :
    Measurable (flipSign ε) := by
  refine Measurable.of_eval fun i => ?_
  dsimp [flipSign]
  cases ε i
  · exact measurable_pi_apply i
  · exact (measurable_pi_apply i).neg

private lemma measurable_signedRankStatistic {n : ℕ} :
    Measurable (signedRankStatistic (n := n)) := by
  have hrew : signedRankStatistic (n := n) = fun x =>
      ∑ i : Fin n, if 0 < x i then
        1 + ∑ j : Fin n, if |x j| < |x i| then 1 else 0 else 0 := by
    funext x
    simp only [signedRankStatistic, Finset.sum_filter, sampleRank, Finset.card_eq_sum_ones,
      Finset.sum_filter]
  rw [hrew]
  refine Finset.measurable_sum _ fun i _ => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  · refine measurable_const.add (Finset.measurable_sum _ fun j _ => ?_)
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt (continuous_abs.measurable.comp (measurable_pi_apply j))
      (continuous_abs.measurable.comp (measurable_pi_apply i))

private lemma measure_singleton_eq_zero_of_noAtoms {ν : Measure ℝ} [NoAtoms ν] (a : ℝ) :
    ν {a} = 0 := by
  by_contra hne
  have hpos : 0 < ν {a} := pos_iff_ne_zero.mpr hne
  obtain ⟨t, ht_sub, _, ht_pos, ht_lt⟩ :=
    NoAtoms.exists_measurable_subset_lt (measurableSet_singleton a) hpos
  rcases Set.subset_singleton_iff_eq.mp ht_sub with rfl | rfl
  · simp at ht_pos
  · exact lt_irrefl _ ht_lt

private lemma measure_abs_eq_zero_of_noAtoms {ν₁ ν₂ : Measure ℝ}
    [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] [NoAtoms ν₂] :
    (ν₁.prod ν₂) {p : ℝ × ℝ | |p.1| = |p.2|} = 0 := by
  have hmeas : MeasurableSet {p : ℝ × ℝ | |p.1| = |p.2|} :=
    measurableSet_eq_fun (continuous_abs.measurable.comp measurable_fst)
      (continuous_abs.measurable.comp measurable_snd)
  rw [Measure.prod_apply hmeas]
  refine lintegral_eq_zero_iff (measurable_measure_prodMk_left hmeas) |>.mpr ?_
  refine Filter.Eventually.of_forall fun a => ?_
  have hsub : Prod.mk a ⁻¹' {p : ℝ × ℝ | |p.1| = |p.2|} ⊆ ({a} : Set ℝ) ∪ {-a} := by
    intro b hb
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff] at hb ⊢
    rcases abs_eq_abs.mp hb.symm with h | h
    · left; exact h
    · right; exact h
  refine measure_mono_null hsub ?_
  have hle := measure_union_le (μ := ν₂) ({a} : Set ℝ) {-a}
  rw [measure_singleton_eq_zero_of_noAtoms a, measure_singleton_eq_zero_of_noAtoms (-a),
    add_zero] at hle
  exact le_antisymm hle bot_le

private lemma card_flipSign_eq_subsetSumCount {n : ℕ} {x : Fin n → ℝ}
    (hx0 : ∀ i, x i ≠ 0) (hxabs : ∀ i j, i ≠ j → |x i| ≠ |x j|) (t : ℕ) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      fun ε => signedRankStatistic (flipSign ε x) = t).card = subsetSumCount n t := by
  let y : Fin n → ℝ := fun i => |x i|
  have hrank_lt : ∀ i : Fin n, sampleRank y i - 1 < n := by
    intro i
    unfold sampleRank
    have hsub : Finset.univ.filter (fun k => y k < y i) ⊆ Finset.univ.erase i := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      exact Finset.mem_erase.mpr ⟨fun h => lt_irrefl _ (h ▸ hk), Finset.mem_univ k⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
    have hpos : 0 < n := Fin.pos i
    omega
  let rFun : Fin n → Fin n := fun i => ⟨sampleRank y i - 1, hrank_lt i⟩
  have hr_inj : Function.Injective rFun := by
    intro i j heq
    have hval : sampleRank y i = sampleRank y j := by
      have h1 : sampleRank y i - 1 = sampleRank y j - 1 := congrArg Fin.val heq
      have hi1 : 1 ≤ sampleRank y i := Nat.le_add_right 1 _
      have hj1 : 1 ≤ sampleRank y j := Nat.le_add_right 1 _
      omega
    by_contra hne
    rcases lt_or_gt_of_ne (hxabs i j hne) with hlt | hgt
    · have := (sampleRank_lt_sampleRank_iff y i j).mpr hlt; omega
    · have := (sampleRank_lt_sampleRank_iff y j i).mpr hgt; omega
  let e : Fin n ≃ Fin n := Equiv.ofBijective rFun (Finite.injective_iff_bijective.mp hr_inj)
  have he_val : ∀ i : Fin n, (e i : ℕ) + 1 = sampleRank y i := by
    intro i
    change sampleRank y i - 1 + 1 = sampleRank y i
    have hi1 : 1 ≤ sampleRank y i := Nat.le_add_right 1 _
    omega
  -- Bijection `(Fin n → Bool) ≃ Finset (Fin n)` sending sign flips to rank subsets.
  let Φ : (Fin n → Bool) → Finset (Fin n) := fun ε =>
    Finset.univ.filter fun j : Fin n => 0 < flipSign ε x (e.symm j)
  let Ψ : Finset (Fin n) → (Fin n → Bool) := fun S i =>
    if 0 < x i then decide (e i ∉ S) else decide (e i ∈ S)
  have hΦΨ : ∀ S, Φ (Ψ S) = S := by
    intro S
    ext j
    simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, flipSign, Ψ,
      Equiv.apply_symm_apply]
    have hne := hx0 (e.symm j)
    by_cases hp : 0 < x (e.symm j)
    · simp only [hp, ↓reduceIte]
      by_cases hj : j ∈ S <;> simp [hj, hp, not_lt.mpr (le_of_lt hp)]
    · have hneg : x (e.symm j) < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      simp only [hp, ↓reduceIte]
      by_cases hj : j ∈ S <;> simp [hj, neg_pos.mpr hneg, not_lt.mpr (le_of_lt hneg)]
  have hΨΦ : ∀ ε, Ψ (Φ ε) = ε := by
    intro ε
    funext i
    have hmem_iff : e i ∈ Φ ε ↔ 0 < flipSign ε x i := by
      simp [Φ]
    dsimp only [Ψ]
    have hne := hx0 i
    by_cases hp : 0 < x i
    · simp only [hp, ↓reduceIte, hmem_iff, flipSign]
      cases hε : ε i <;> simp [hp, not_lt.mpr (le_of_lt hp)]
    · have hneg : x i < 0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      simp only [hp, ↓reduceIte, hmem_iff, flipSign]
      cases hε : ε i <;> simp [neg_pos.mpr hneg, not_lt.mpr (le_of_lt hneg)]
  have hW_eq : ∀ ε : Fin n → Bool,
      signedRankStatistic (flipSign ε x) = ∑ j ∈ Φ ε, ((j : ℕ) + 1) := by
    intro ε
    unfold signedRankStatistic
    have habs_eq : (fun j => |flipSign ε x j|) = y := by
      funext j
      dsimp [flipSign, y]
      cases ε j <;> simp
    rw [habs_eq]
    refine Finset.sum_bij (fun i _ => e i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
      exact hi
    · intro i₁ _ i₂ _ heq; exact e.injective heq
    · intro j hj
      simp only [Φ, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, e.apply_symm_apply j⟩
    · intro i _; exact (he_val i).symm
  unfold subsetSumCount
  refine Finset.card_bij (fun ε _ => Φ ε) ?_ ?_ ?_
  · intro ε hε
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hε ⊢
    rw [← hW_eq ε, hε]
  · intro ε₁ _ ε₂ _ heq
    have := congrArg Ψ heq
    rwa [hΨΦ, hΨΦ] at this
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨Ψ S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hΦΨ S⟩
    rw [hW_eq, hΦΨ, hS]

/-- **Exact null law of the signed-rank statistic.** Let `μ` be a probability
measure and `D_1, …, D_n : Ω → ℝ` independent measurable random variables, each with a law that
has no atoms and is symmetric about `0` (the law of `D_i` equals the law of `-D_i`). Then for
every `t`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83;
the continuous symmetric null generalizes its normal null. -/
public theorem measureReal_signedRankStatistic_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ) (hcont : ∀ i, NoAtoms (μ.map (D i)))
    (hsymm : ∀ i, μ.map (D i) = μ.map (fun ω => -D i ω)) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} = subsetSumCount n t / (2 : ℝ) ^ n := by
  let ν : Fin n → Measure ℝ := fun i => μ.map (D i)
  have hν_prob : ∀ i, IsProbabilityMeasure (ν i) := fun i =>
    ⟨by rw [Measure.map_apply (hD i) MeasurableSet.univ]; simp⟩
  let P : Measure (Fin n → ℝ) := Measure.pi ν
  have hP_eq : μ.map (fun ω i => D i ω) = P :=
    hind.map_fun_eq_pi_map fun i => (hD i).aemeasurable
  let E : Set (Fin n → ℝ) := {x | signedRankStatistic x = t}
  have hE_meas : MeasurableSet E :=
    measurable_signedRankStatistic (measurableSet_singleton t)
  have hmeas_D : Measurable (fun ω i => D i ω) := Measurable.of_eval hD
  have hμE : μ.real {ω | signedRankStatistic (fun i => D i ω) = t} = P.real E := by
    simp only [Measure.real]
    rw [← hP_eq, Measure.map_apply hmeas_D hE_meas]
    rfl
  rw [hμE]
  -- Sign-flip invariance of `P`.
  have hν_neg : ∀ i, (ν i).map Neg.neg = ν i := by
    intro i
    change (μ.map (D i)).map Neg.neg = μ.map (D i)
    rw [Measure.map_map measurable_neg (hD i)]
    exact (hsymm i).symm
  have hP_flip : ∀ ε : Fin n → Bool, P.map (flipSign ε) = P := by
    intro ε
    let f : Fin n → ℝ → ℝ := fun i r => if ε i then -r else r
    have hf_meas : ∀ i, AEMeasurable (f i) (ν i) := fun i => by
      dsimp [f]; cases ε i <;> fun_prop
    have hmap : P.map (flipSign ε) = Measure.pi (fun i => (ν i).map (f i)) :=
      Measure.pi_map_pi hf_meas
    rw [hmap]
    congr 1
    funext i
    dsimp [f]
    cases ε i
    · simp
    · exact hν_neg i
  have hflip_prob : ∀ ε : Fin n → Bool, P.real (flipSign ε ⁻¹' E) = P.real E := by
    intro ε
    simp only [Measure.real]
    rw [← Measure.map_apply (measurable_flipSign ε) hE_meas, hP_flip ε]
  -- Sum over all `2ⁿ` sign flips and swap sum with integral.
  have hsum_lhs : ∑ ε : Fin n → Bool, P.real (flipSign ε ⁻¹' E) = (2 : ℝ) ^ n * P.real E := by
    simp_rw [hflip_prob]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hsum_int : ∑ ε : Fin n → Bool, P.real (flipSign ε ⁻¹' E) =
      ∫ x, (∑ ε : Fin n → Bool, (flipSign ε ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x) ∂P := by
    rw [integral_finsetSum (f := fun ε => (flipSign ε ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ))]
    · refine Finset.sum_congr rfl fun ε _ => ?_
      rw [integral_indicator_one (measurable_flipSign ε hE_meas)]
    · intro ε _
      exact (integrable_const (1 : ℝ)).indicator (measurable_flipSign ε hE_meas)
  -- The good set `G` (no zeros, no absolute-value ties) has full `P`-measure.
  let G : Set (Fin n → ℝ) := {x | (∀ i, x i ≠ 0) ∧ ∀ i j, i ≠ j → |x i| ≠ |x j|}
  have hGc_null : P Gᶜ = 0 := by
    have hsub : Gᶜ ⊆ (⋃ i : Fin n, {x : Fin n → ℝ | x i = 0}) ∪
        ⋃ i : Fin n, ⋃ j : Fin n, if i ≠ j then {x : Fin n → ℝ | |x i| = |x j|} else ∅ := by
      intro x hx
      simp only [G, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_forall, not_not] at hx
      rcases hx with ⟨i, hi⟩ | ⟨i, j, hij, heq⟩
      · exact Set.mem_union_left _ (Set.mem_iUnion.mpr ⟨i, hi⟩)
      · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, by
          simp [hij, heq]⟩⟩)
    refine measure_mono_null hsub ?_
    have hzero : P (⋃ i : Fin n, {x : Fin n → ℝ | x i = 0}) = 0 := by
      refine measure_iUnion_null fun i => ?_
      have hset : {x : Fin n → ℝ | x i = 0} = (fun x : Fin n → ℝ => x i) ⁻¹' {0} := rfl
      rw [hset, ← Measure.map_apply (measurable_pi_apply i) (measurableSet_singleton 0),
        (measurePreserving_eval ν i).map_eq]
      exact measure_singleton_eq_zero_of_noAtoms 0
    have hties : P (⋃ i : Fin n, ⋃ j : Fin n,
        if i ≠ j then {x : Fin n → ℝ | |x i| = |x j|} else ∅) = 0 := by
      refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
      split_ifs with hij
      · have hpair : μ.map (fun ω => (D i ω, D j ω)) = (ν i).prod (ν j) :=
          (hind.indepFun hij).map_prod_eq_prod_map_map (hD i).aemeasurable (hD j).aemeasurable
        have hdiag_meas : MeasurableSet {p : ℝ × ℝ | |p.1| = |p.2|} :=
          measurableSet_eq_fun (continuous_abs.measurable.comp measurable_fst)
            (continuous_abs.measurable.comp measurable_snd)
        have hset : {x : Fin n → ℝ | |x i| = |x j|} =
            (fun x : Fin n → ℝ => (x i, x j)) ⁻¹' {p : ℝ × ℝ | |p.1| = |p.2|} := rfl
        have hP_pair : P {x : Fin n → ℝ | |x i| = |x j|} =
            μ {ω | |D i ω| = |D j ω|} := by
          rw [← hP_eq, Measure.map_apply hmeas_D]
          · rfl
          · exact hset ▸ ((measurable_pi_apply i).prodMk (measurable_pi_apply j)) hdiag_meas
        rw [hP_pair]
        have hμ_pair : μ {ω | |D i ω| = |D j ω|} =
            (μ.map (fun ω => (D i ω, D j ω))) {p : ℝ × ℝ | |p.1| = |p.2|} := by
          rw [Measure.map_apply ((hD i).prodMk (hD j)) hdiag_meas]
          rfl
        rw [hμ_pair, hpair]
        exact measure_abs_eq_zero_of_noAtoms
      · exact measure_empty
    exact le_antisymm (le_trans (measure_union_le _ _) (by rw [hzero, hties, add_zero])) bot_le
  -- On `G`, the integrand is identically `subsetSumCount n t`.
  have hae : (fun x => ∑ ε : Fin n → Bool,
      (flipSign ε ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x) =ᵐ[P]
      fun _ => (subsetSumCount n t : ℝ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hGc_null
    intro hxG
    apply hx
    have hcard := card_flipSign_eq_subsetSumCount hxG.1 hxG.2 t
    have hsum_ind : (∑ ε : Fin n → Bool,
        (flipSign ε ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x) =
        (((Finset.univ : Finset (Fin n → Bool)).filter
          fun ε => signedRankStatistic (flipSign ε x) = t).card : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun ε _ => ?_
      by_cases h : signedRankStatistic (flipSign ε x) = t
      · have hmem : x ∈ flipSign ε ⁻¹' E := h
        simp [h, hmem]
      · have hmem : x ∉ flipSign ε ⁻¹' E := h
        simp [h, hmem]
    rw [hsum_ind, hcard]
  have hint_const : ∫ x, (∑ ε : Fin n → Bool,
      (flipSign ε ⁻¹' E).indicator (1 : (Fin n → ℝ) → ℝ) x) ∂P = (subsetSumCount n t : ℝ) := by
    rw [integral_congr_ae hae, integral_const, smul_eq_mul]
    simp [Measure.real]
  have heq : (2 : ℝ) ^ n * P.real E = (subsetSumCount n t : ℝ) := by
    rw [← hsum_lhs, hsum_int, hint_const]
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [eq_div_iff h2ne, mul_comm, heq]

/-! ### Part 2: Wilcoxon's normal null -/

private lemma noAtoms_of_nullSingletonClass_real (ν : Measure ℝ) [IsFiniteMeasure ν]
    [NullSingletonClass ν] : NoAtoms ν := by
  rw [noAtoms_iff_forall_exists]
  intro s hs hpos
  by_contra hnone
  -- Every measurable subset `t ⊆ s` has measure `0` or `ν s`.
  have h01 : ∀ t ⊆ s, MeasurableSet t → ν t = 0 ∨ ν t = ν s := by
    intro t hts ht
    by_contra hboth
    push Not at hboth
    exact hnone ⟨t, hts, ht, pos_iff_ne_zero.mpr hboth.1,
      lt_of_le_of_ne (measure_mono hts) hboth.2⟩
  -- Find an integer interval `[k, k + 1]` carrying the full measure `ν s`.
  have hcover : s ⊆ ⋃ k : ℤ, s ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1) := by
    intro x hx
    refine Set.mem_iUnion.mpr ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩
  have hexk : ∃ k : ℤ, ν (s ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) = ν s := by
    by_contra hall
    push Not at hall
    have hnull : ν (⋃ k : ℤ, s ∩ Set.Icc (k : ℝ) ((k : ℝ) + 1)) = 0 := by
      refine measure_iUnion_null fun k => ?_
      exact (h01 _ Set.inter_subset_left (hs.inter measurableSet_Icc)).resolve_right (hall k)
    exact hpos.ne' (measure_mono_null hcover hnull)
  obtain ⟨k₀, hk₀⟩ := hexk
  -- Dyadic bisection: construct nested intervals `[a n, b n]` with `ν (s ∩ [a n, b n]) = ν s`.
  let step : ℝ × ℝ → ℝ × ℝ := fun p =>
    let m := (p.1 + p.2) / 2
    if ν (s ∩ Set.Icc p.1 m) = ν s then (p.1, m) else (m, p.2)
  let seq : ℕ → ℝ × ℝ := fun n => step^[n] ((k₀ : ℝ), (k₀ : ℝ) + 1)
  have hseq : ∀ n, (seq n).2 - (seq n).1 = (1 / 2 : ℝ) ^ n ∧
      ν (s ∩ Set.Icc (seq n).1 (seq n).2) = ν s := by
    intro n
    induction n with
    | zero => exact ⟨by simp [seq], hk₀⟩
    | succ n ih =>
      have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
      rw [hsucc]
      dsimp only [step]
      set a := (seq n).1
      set b := (seq n).2
      set m := (a + b) / 2
      split_ifs with hleft
      · refine ⟨?_, hleft⟩
        have hlen := ih.1
        calc
          m - a = (b - a) / 2 := by ring
          _ = (1 / 2 : ℝ) ^ n / 2 := by rw [hlen]
          _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
      · have hright : ν (s ∩ Set.Icc m b) = ν s := by
          have hleft0 : ν (s ∩ Set.Icc a m) = 0 :=
            (h01 _ Set.inter_subset_left (hs.inter measurableSet_Icc)).resolve_right hleft
          have hunion : s ∩ Set.Icc a b ⊆ (s ∩ Set.Icc a m) ∪ (s ∩ Set.Icc m b) := by
            intro x ⟨hxs, hxa, hxb⟩
            rcases le_total x m with hxm | hmx
            · exact Set.mem_union_left _ ⟨hxs, hxa, hxm⟩
            · exact Set.mem_union_right _ ⟨hxs, hmx, hxb⟩
          have hle : ν (s ∩ Set.Icc a b) ≤ ν (s ∩ Set.Icc a m) + ν (s ∩ Set.Icc m b) :=
            le_trans (measure_mono hunion) (measure_union_le _ _)
          rw [ih.2, hleft0, zero_add] at hle
          exact le_antisymm (measure_mono Set.inter_subset_left) hle
        refine ⟨?_, hright⟩
        have hlen := ih.1
        calc
          b - m = (b - a) / 2 := by ring
          _ = (1 / 2 : ℝ) ^ n / 2 := by rw [hlen]
          _ = (1 / 2 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  have hanti : Antitone (fun n => s ∩ Set.Icc (seq n).1 (seq n).2) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
    rw [hsucc]
    dsimp only [step]
    have hle : (seq n).1 ≤ (seq n).2 := by
      have := (hseq n).1
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    split_ifs <;> intro x ⟨hxs, hx1, hx2⟩ <;> exact ⟨hxs, by linarith, by linarith⟩
  have hmono_a : Monotone (fun n => (seq n).1) := by
    refine monotone_nat_of_le_succ fun n => ?_
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
    rw [hsucc]; dsimp only [step]
    have hle : (seq n).1 ≤ (seq n).2 := by
      have h1 := (hseq n).1
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    split_ifs <;> linarith
  have hanti_b : Antitone (fun n => (seq n).2) := by
    refine antitone_nat_of_succ_le fun n => ?_
    have hsucc : seq (n + 1) = step (seq n) := Function.iterate_succ_apply' step n _
    rw [hsucc]; dsimp only [step]
    have hle : (seq n).1 ≤ (seq n).2 := by
      have h1 := (hseq n).1
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
      linarith
    split_ifs <;> linarith
  have hab : ∀ m n, (seq m).1 ≤ (seq n).2 := by
    intro m n
    have hle : (seq (max m n)).1 ≤ (seq (max m n)).2 := by
      have h1 := (hseq (max m n)).1
      have h2 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ max m n := by positivity
      linarith
    exact le_trans (hmono_a (le_max_left m n)) (le_trans hle (hanti_b (le_max_right m n)))
  let c : ℝ := ⨆ n, (seq n).1
  have hbdd : BddAbove (Set.range fun n => (seq n).1) := ⟨(seq 0).2, by
    rintro _ ⟨n, rfl⟩; exact hab n 0⟩
  have hInter_sub : (⋂ n, s ∩ Set.Icc (seq n).1 (seq n).2) ⊆ {c} := by
    intro x hx
    simp only [Set.mem_iInter, Set.mem_inter_iff, Set.mem_Icc] at hx
    have hge : ∀ n, (seq n).1 ≤ x := fun n => (hx n).2.1
    have hle : ∀ n, x ≤ (seq n).2 := fun n => (hx n).2.2
    have hcx : c ≤ x := ciSup_le hge
    have hxc : x ≤ c := by
      by_contra hlt
      push Not at hlt
      have hdiff : 0 < x - c := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hdiff (by norm_num : (1 / 2 : ℝ) < 1)
      have hac : (seq n).1 ≤ c := le_ciSup hbdd n
      have hlen := (hseq n).1
      linarith [hle n]
    exact le_antisymm hxc hcx
  have hInter_meas : ν (⋂ n, s ∩ Set.Icc (seq n).1 (seq n).2) = ν s := by
    rw [hanti.measure_iInter (fun n => (hs.inter measurableSet_Icc).nullMeasurableSet)
      ⟨0, measure_ne_top ν _⟩]
    simp_rw [fun n => (hseq n).2]
    exact ciInf_const
  have hle0 : ν s ≤ 0 := by
    rw [← hInter_meas]
    exact le_trans (measure_mono hInter_sub) (by rw [measure_singleton])
  exact not_lt_of_ge hle0 hpos

/-- **Wilcoxon's normal null.** Let `μ` be a probability measure, `σ² > 0`, and
`D_1, …, D_n : Ω → ℝ` independent measurable random variables, each Gaussian with mean `0` and
variance `σ²`. Then for every `t`, `P(W⁺ = t) = c_n(t) / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83.
-/
public theorem measureReal_signedRankStatistic_eq_of_gaussian {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (D : Fin n → Ω → ℝ)
    (hD : ∀ i, Measurable (D i)) (hind : iIndepFun D μ) (σsq : NNReal) (hσ : 0 < σsq)
    (hlaw : ∀ i, μ.map (D i) = gaussianReal 0 σsq) (t : ℕ) :
    μ.real {ω | signedRankStatistic (fun i => D i ω) = t} = subsetSumCount n t / (2 : ℝ) ^ n := by
  refine measureReal_signedRankStatistic_eq μ D hD hind ?_ ?_ t
  · intro i
    rw [hlaw i]
    have : NullSingletonClass (gaussianReal 0 σsq) := nullSingletonClass_gaussianReal hσ.ne'
    exact noAtoms_of_nullSingletonClass_real (gaussianReal 0 σsq)
  · intro i
    have hmap : μ.map (fun ω => -D i ω) = (μ.map (D i)).map Neg.neg :=
      (Measure.map_map measurable_neg (hD i)).symm
    rw [hmap, hlaw i, gaussianReal_map_neg, neg_zero]

/-! ### Part 3: Moments and symmetry of the null law -/

private lemma sum_fin_succ_real (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1 : ℝ)) = n * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_fin_succ_sq_real (n : ℕ) :
    (∑ j : Fin n, ((j : ℕ) + 1 : ℝ) ^ 2) = n * (n + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.cast_add, Nat.cast_one]
    rw [ih]
    ring

private lemma sum_fin_succ_nat (n : ℕ) :
    ∑ j : Fin n, ((j : ℕ) + 1) = n * (n + 1) / 2 := by
  have hreal := sum_fin_succ_real n
  have h2 : 2 * ∑ j : Fin n, ((j : ℕ) + 1) = n * (n + 1) := by
    have hr : (2 * ∑ j : Fin n, ((j : ℕ) + 1) : ℝ) = (n * (n + 1) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr
  omega

private lemma card_finset_mem_eq_half {n : ℕ} (j : Fin n) :
    2 * ((Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∈ S)).card = 2 ^ n := by
  let A := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∈ S)
  let B := (Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∉ S)
  have hAB : A.card = B.card := by
    refine Finset.card_bij (fun S _ => S.erase j) ?_ ?_ ?_
    · intro S _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.notMem_erase j S⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 : j ∈ S₁ := (Finset.mem_filter.mp hS₁).2
      have h2 : j ∈ S₂ := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro S hS
      have hnot : j ∉ S := (Finset.mem_filter.mp hS).2
      exact ⟨insert j S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self j S⟩,
        Finset.erase_insert hnot⟩
  have htot : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint]
    · have hunion : A ∪ B = Finset.univ := by
        ext S; simp [A, B, em]
      rw [hunion, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    · rw [Finset.disjoint_left]
      intro S hSA hSB
      exact (Finset.mem_filter.mp hSB).2 (Finset.mem_filter.mp hSA).2
  change 2 * A.card = 2 ^ n
  omega

private lemma sum_centered_indicator_mul {n : ℕ} (j k : Fin n) :
    (∑ S : Finset (Fin n),
      (if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)) *
      (if k ∈ S then (1 / 2 : ℝ) else -(1 / 2))) =
    if j = k then (2 : ℝ) ^ n / 4 else 0 := by
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hsq : ∀ S : Finset (Fin n),
        (if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)) *
        (if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)) = 1 / 4 := by
      intro S; split_ifs <;> norm_num
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  · simp only [hjk, ↓reduceIte]
    -- Toggle `j` via symmetric difference `S ↦ symmDiff S {j}`, which negates each term.
    let toggle : Finset (Fin n) → Finset (Fin n) := fun S => symmDiff S {j}
    have hinv : Function.Involutive toggle := fun S => by
      simp [toggle, symmDiff_symmDiff_cancel_right]
    let e : Finset (Fin n) ≃ Finset (Fin n) := hinv.toPerm toggle
    have hsum_neg : (∑ S : Finset (Fin n),
        (if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)) *
        (if k ∈ S then (1 / 2 : ℝ) else -(1 / 2))) =
        -(∑ S : Finset (Fin n),
          (if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)) *
          (if k ∈ S then (1 / 2 : ℝ) else -(1 / 2))) := by
      conv_lhs => rw [← Equiv.sum_comp e]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun S _ => ?_
      have hj_iff : j ∈ e S ↔ j ∉ S := by
        change j ∈ symmDiff S {j} ↔ j ∉ S
        simp [Finset.mem_symmDiff]
      have hk_iff : k ∈ e S ↔ k ∈ S := by
        change k ∈ symmDiff S {j} ↔ k ∈ S
        simp [Finset.mem_symmDiff, Ne.symm hjk]
      simp only [hj_iff, hk_iff]
      by_cases hj : j ∈ S <;> by_cases hk : k ∈ S <;> simp [hj, hk]
    linarith

/-- **Moments and symmetry of the null law.** For every `n`, the law
`t ↦ c_n(t) / 2ⁿ` of `∑_{j = 1}^n j B_j` has mean `n(n + 1)/4`, variance `n(n + 1)(2n + 1)/24`,
and is symmetric about its mean: `c_n(t) = c_n(n(n + 1)/2 - t)` for `t ≤ n(n + 1)/2`. Means and
variances are taken over the subsets `S` of `{1, …, n}`, each with probability `1 / 2ⁿ`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83;
the moments are derived. -/
public theorem subsetSum_moments_symm (n : ℕ) :
    (∑ S : Finset (Fin n), ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ)) / (2 : ℝ) ^ n = n * (n + 1) / 4 ∧
      (∑ S : Finset (Fin n), (((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) - n * (n + 1) / 4) ^ 2) /
          (2 : ℝ) ^ n = n * (n + 1) * (2 * n + 1) / 24 ∧
      ∀ t, t ≤ n * (n + 1) / 2 → subsetSumCount n t = subsetSumCount n (n * (n + 1) / 2 - t) := by
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · -- Mean
    have hsum : (∑ S : Finset (Fin n), ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ)) =
        (2 : ℝ) ^ n * (n * (n + 1) / 4) := by
      have hswap : (∑ S : Finset (Fin n), ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ)) =
          ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) *
            (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∈ S)).card : ℝ) := by
        simp_rw [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
        have hite : ∀ S : Finset (Fin n),
            (∑ j ∈ S, ((j : ℕ) + 1 : ℝ)) =
            ∑ j : Fin n, if j ∈ S then ((j : ℕ) + 1 : ℝ) else 0 := fun S => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp_rw [hite]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hswap]
      have hhalf : ∀ j : Fin n,
          (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∈ S)).card : ℝ) =
          (2 : ℝ) ^ n / 2 := by
        intro j
        have hnat := card_finset_mem_eq_half j
        have hreal : (2 : ℝ) *
            (((Finset.univ : Finset (Finset (Fin n))).filter (fun S => j ∈ S)).card : ℝ) =
            (2 : ℝ) ^ n := by exact_mod_cast hnat
        linarith
      simp_rw [hhalf, ← Finset.sum_mul, sum_fin_succ_real]
      ring
    rw [hsum, mul_div_cancel_left₀ _ h2ne]
  · -- Variance
    let c : Finset (Fin n) → Fin n → ℝ := fun S j => if j ∈ S then (1 / 2 : ℝ) else -(1 / 2)
    have hcenter : ∀ S : Finset (Fin n),
        ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) - n * (n + 1) / 4 =
        ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * c S j := by
      intro S
      have hS : ((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) =
          ∑ j : Fin n, if j ∈ S then ((j : ℕ) + 1 : ℝ) else 0 := by
        simp_rw [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hmean : (n : ℝ) * (n + 1) / 4 = ∑ j : Fin n, ((j : ℕ) + 1 : ℝ) * (1 / 2) := by
        rw [← Finset.sum_mul, sum_fin_succ_real]; ring
      rw [hS, hmean, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [c]; split_ifs <;> ring
    have hsum : (∑ S : Finset (Fin n),
        (((∑ j ∈ S, ((j : ℕ) + 1) : ℕ) : ℝ) - n * (n + 1) / 4) ^ 2) =
        (2 : ℝ) ^ n * (n * (n + 1) * (2 * n + 1) / 24) := by
      simp_rw [hcenter, sq, Finset.sum_mul_sum]
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin n,
          (∑ S : Finset (Fin n), ∑ k : Fin n,
            ((j : ℕ) + 1 : ℝ) * c S j * (((k : ℕ) + 1 : ℝ) * c S k)) =
          ((j : ℕ) + 1 : ℝ) ^ 2 * ((2 : ℝ) ^ n / 4) := by
        intro j
        rw [Finset.sum_comm]
        have hterm : ∀ k : Fin n,
            (∑ S : Finset (Fin n), ((j : ℕ) + 1 : ℝ) * c S j * (((k : ℕ) + 1 : ℝ) * c S k)) =
            ((j : ℕ) + 1 : ℝ) * ((k : ℕ) + 1 : ℝ) * ∑ S : Finset (Fin n), c S j * c S k := by
          intro k
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun S _ => by ring
        simp_rw [hterm]
        dsimp only [c]
        simp_rw [sum_centered_indicator_mul]
        rw [Finset.sum_eq_single j]
        · simp [sq]
        · intro k _ hkj; simp [Ne.symm hkj]
        · intro h; exact absurd (Finset.mem_univ j) h
      simp_rw [hinner, ← Finset.sum_mul, sum_fin_succ_sq_real]
      ring
    rw [hsum, mul_div_cancel_left₀ _ h2ne]
  · -- Symmetry
    intro t ht
    unfold subsetSumCount
    have hcompl_sum : ∀ S : Finset (Fin n),
        (∑ j ∈ S, ((j : ℕ) + 1)) + (∑ j ∈ Sᶜ, ((j : ℕ) + 1)) = n * (n + 1) / 2 := by
      intro S
      rw [Finset.sum_add_sum_compl, sum_fin_succ_nat]
    refine Finset.card_bij (fun S _ => Sᶜ) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
      have := hcompl_sum S
      omega
    · intro S₁ _ S₂ _ heq; exact compl_injective heq
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      refine ⟨Sᶜ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, compl_compl S⟩
      have := hcompl_sum S
      omega

/-! ### Part 4: Dynamic-programming recurrence and Wilcoxon's worked counts -/

private lemma subsetSumCount_zero (t : ℕ) :
    subsetSumCount 0 t = if t = 0 then 1 else 0 := by
  unfold subsetSumCount
  by_cases ht : t = 0
  · subst ht
    have huniv : ((Finset.univ : Finset (Finset (Fin 0))).filter
        fun S : Finset (Fin 0) => (∑ j ∈ S, ((j : ℕ) + 1)) = 0) = {∅} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro _; ext x; exact x.elim0
      · rintro rfl; simp
    rw [huniv]
    simp
  · have hempty : ((Finset.univ : Finset (Finset (Fin 0))).filter
        fun S : Finset (Fin 0) => (∑ j ∈ S, ((j : ℕ) + 1)) = t) = ∅ := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have hS : S = ∅ := by ext x; exact x.elim0
      subst hS; simp [Ne.symm ht]
    rw [hempty]
    simp [ht]

private lemma subsetSumCount_succ (n t : ℕ) :
    subsetSumCount (n + 1) t =
      subsetSumCount n t + if n + 1 ≤ t then subsetSumCount n (t - (n + 1)) else 0 := by
  unfold subsetSumCount
  let all : Finset (Finset (Fin (n + 1))) := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter
    fun S : Finset (Fin (n + 1)) => (∑ j ∈ S, ((j : ℕ) + 1)) = t
  let withoutLast : Finset (Finset (Fin (n + 1))) := all.filter (fun S => Fin.last n ∉ S)
  let withLast : Finset (Finset (Fin (n + 1))) := all.filter (fun S => Fin.last n ∈ S)
  have hsplit : all.card = withoutLast.card + withLast.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext S; simp only [withoutLast, withLast, Finset.mem_union, Finset.mem_filter]
      tauto
    · rw [Finset.disjoint_left]
      intro S h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hwithout : withoutLast.card =
      ((Finset.univ : Finset (Finset (Fin n))).filter
        fun S : Finset (Fin n) => (∑ j ∈ S, ((j : ℕ) + 1)) = t).card := by
    symm
    refine Finset.card_bij
      (fun (S : Finset (Fin n)) _ => S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      simp only [withoutLast, all, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_map]
        simpa [Fin.val_castSucc] using hS
      · rintro ⟨j, _, hj⟩
        exact Fin.castSucc_ne_last j hj
    · intro S₁ _ S₂ _ heq
      ext j
      have := Finset.ext_iff.mp heq (Fin.castSucc j)
      simpa using this
    · intro S hS
      simp only [withoutLast, all, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      let S₀ : Finset (Fin n) := Finset.univ.filter (fun j => Fin.castSucc j ∈ S)
      have hmap : S₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ = S := by
        ext x
        simp only [S₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          refine Fin.lastCases ?_ (fun j hj => ⟨j, hj, rfl⟩) x hx
          intro hlast; exact absurd hlast hS.2
      refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
      have hsum : ∑ j ∈ S₀, ((j : ℕ) + 1) = ∑ j ∈ S, ((j : ℕ) + 1) := by
        rw [← hmap, Finset.sum_map]; simp
      rw [hsum, hS.1]
  have hwith : withLast.card =
      if n + 1 ≤ t then
        ((Finset.univ : Finset (Finset (Fin n))).filter
          fun S : Finset (Fin n) => (∑ j ∈ S, ((j : ℕ) + 1)) = t - (n + 1)).card
      else 0 := by
    split_ifs with hle
    · symm
      refine Finset.card_bij
        (fun (S : Finset (Fin n)) _ =>
          insert (Fin.last n) (S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩))
        ?_ ?_ ?_
      · intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
        have hnot : Fin.last n ∉ S.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro j _ hj; exact Fin.castSucc_ne_last j hj
        simp only [withLast, all, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert_self, and_true]
        rw [Finset.sum_insert hnot, Finset.sum_map]
        simp only [Fin.val_last, Function.Embedding.coeFn_mk, Fin.val_castSucc]
        omega
      · intro S₁ _ S₂ _ heq
        ext j
        have := Finset.ext_iff.mp heq (Fin.castSucc j)
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk,
          Fin.castSucc_ne_last, false_or] at this
        simpa using this
      · intro S hS
        simp only [withLast, all, Finset.mem_filter, Finset.mem_univ, true_and] at hS
        let S₀ : Finset (Fin n) := Finset.univ.filter (fun j => Fin.castSucc j ∈ S)
        have hnot : Fin.last n ∉ S₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ := by
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro j _ hj; exact Fin.castSucc_ne_last j hj
        have hmap : insert (Fin.last n) (S₀.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩) = S := by
          ext x
          simp only [S₀, Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk]
          constructor
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact hS.2
            · exact hj
          · intro hx
            refine Fin.lastCases (fun _ => Or.inl rfl) (fun j hj => Or.inr ⟨j, hj, rfl⟩) x hx
        refine ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hmap⟩
        have hsum : (n + 1) + ∑ j ∈ S₀, ((j : ℕ) + 1) = ∑ j ∈ S, ((j : ℕ) + 1) := by
          rw [← hmap, Finset.sum_insert hnot, Finset.sum_map]
          simp [Fin.val_last]
        omega
    · refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun S hS => ?_)
      simp only [withLast, all, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hle_sum : ((Fin.last n : ℕ) + 1) ≤ ∑ j ∈ S, ((j : ℕ) + 1) :=
        Finset.single_le_sum (f := fun j : Fin (n + 1) => (j : ℕ) + 1)
          (fun _ _ => Nat.zero_le _) hS.2
      simp only [Fin.val_last] at hle_sum
      omega
  change all.card = _
  rw [hsplit, hwithout, hwith]

private def dpStep (k : ℕ) (row : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin row.length =>
    row.getD i.val 0 + if k ≤ i.val then row.getD (i.val - k) 0 else 0

private def dpTable (len : ℕ) : ℕ → List ℕ
  | 0 => List.ofFn fun i : Fin len => if i.val = 0 then 1 else 0
  | n + 1 => dpStep (n + 1) (dpTable len n)

private lemma dpTable_length (len n : ℕ) : (dpTable len n).length = len := by
  induction n with
  | zero => simp [dpTable]
  | succ n ih => simp [dpTable, dpStep, ih]

private lemma dpTable_getD (len n t : ℕ) (ht : t < len) :
    (dpTable len n).getD t 0 = subsetSumCount n t := by
  induction n generalizing t with
  | zero =>
    simp [dpTable, List.getD_eq_getElem?_getD, ht, subsetSumCount_zero]
  | succ n ih =>
    have hlen : (dpTable len n).length = len := dpTable_length len n
    have hget : (dpStep (n + 1) (dpTable len n)).getD t 0 =
        (dpTable len n).getD t 0 +
          if n + 1 ≤ t then (dpTable len n).getD (t - (n + 1)) 0 else 0 := by
      simp [dpStep, List.getD_eq_getElem?_getD, hlen, ht]
    rw [dpTable, hget, subsetSumCount_succ, ih t ht]
    split_ifs with hle
    · rw [ih (t - (n + 1)) (by omega)]
    · rfl

/-- **Wilcoxon's worked cases.** For `15` pairs, `∑_{t ≤ 24} c_15(t) = 676`, so
`P(W⁺ ≤ 24) = 676 / 32768 ≈ 0.0206`, inside the source's range `[0.019, 0.054]`; for `8` pairs,
`∑_{t ≤ 3} c_8(t) = 5`, so `P(W⁺ ≤ 3) = 5 / 256`.

Sources: F. Wilcoxon, "Individual comparisons by ranking methods", Biometrics Bull. 1 (1945) 80–83,
Table II and the worked examples. -/
public theorem subsetSumCount_examples :
    ∑ t ∈ Finset.range 25, subsetSumCount 15 t = 676 ∧
      ∑ t ∈ Finset.range 4, subsetSumCount 8 t = 5 := by
  constructor
  · have hsum : ∑ t ∈ Finset.range 25, subsetSumCount 15 t =
        ∑ t ∈ Finset.range 25, (dpTable 25 15).getD t 0 := by
      refine Finset.sum_congr rfl fun t ht => (dpTable_getD 25 15 t (Finset.mem_range.mp ht)).symm
    rw [hsum]
    decide
  · have hsum : ∑ t ∈ Finset.range 4, subsetSumCount 8 t =
        ∑ t ∈ Finset.range 4, (dpTable 4 8).getD t 0 := by
      refine Finset.sum_congr rfl fun t ht => (dpTable_getD 4 8 t (Finset.mem_range.mp ht)).symm
    rw [hsum]
    decide

end Proofs

end WantedExt.Probability.Statistics.WilcoxonSignedRankWanted
