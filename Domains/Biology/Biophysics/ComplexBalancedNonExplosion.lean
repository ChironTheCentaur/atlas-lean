/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ComplexBalanced
public import Domains.Biology.Dynamics.StochasticCRNNonExplosion
public import Domains.Biology.Dynamics.StochasticCRNRegeneration
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Probability.StrongLaw
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Non-explosion of complex-balanced stochastic mass-action systems

This file proves Theorems 2 and 3 of Anderson, Cappelletti, Koyama, and Kurtz (2018):

* **General criterion (`ae_tendsto_jumpTime_of_invariant`)**: if a countable-state jump–hold
  Markov chain `(K, q)` with positive holding rates `q > 0` admits a finite invariant measure
  `ν` for its discrete-time jump kernel `K` (`∑_x ν(x) K(x, y) = ν(y)`, `∑_x ν(x) < ∞`), then
  from every state `x₀` with `ν(x₀) > 0` the chain returns to `x₀` almost surely and its jump
  times diverge almost surely (`T_n → ∞` a.s.).
* **Theorem 2 (`ae_tendsto_jumpTime_of_stationary`)**: if a probability distribution `π` solves
  the forward equation `∑_{y ≠ x} π(y) q(y, x) = π(x) q(x)` with `∑_x π(x) q(x) < ∞`, then the
  jump–hold chain is non-explosive from every initial state `x₀` with `π(x₀) ≠ 0`.
* **Theorem 3 (`ae_tendsto_jumpTime_of_isComplexBalanced`)**: every complex-balanced stochastic
  mass-action reaction network is non-explosive from every initial state `x₀`.

## Proof outline

1. **Discrete-time Poincaré recurrence (`measure_return_eq_one_of_invariant`)**: for a finite
   `K`-invariant measure `ν`, the expected number of visits to `x₀` during steps `0, …, N - 1`
   under initial weight `ν` equals `N · ν(x₀)`. On the other hand, by the strong Markov bound
   `P_x(visit x₀ x k ≠ ⊤) ≤ p^k` (`StochasticCRNRegeneration.measure_visit_le`), the same
   weighted sum is at most `(∑_x ν(x)) · ∑_k p^k`, which is finite whenever the return
   probability `p < 1`. Letting `N → ∞` forces `p = 1` whenever `ν(x₀) > 0`.
2. **Divergence of jump times (`ae_tendsto_jumpTime_of_invariant`)**: since `p = 1`, all visits
   to `x₀` occur almost surely. By the strong Markov regeneration lemmas of
   `Domains.Biology.Dynamics.StochasticCRNRegeneration`, the times spent at `x₀` during successive
   excursions are i.i.d. `Exp(q(x₀))` random variables of mean `1 / q(x₀) > 0`. By the strong law
   of large numbers, their partial sums diverge almost surely, and monotonicity of the jump times
   forces `T_n → ∞` almost surely.
3. **Theorems 2 and 3**: apply `ae_tendsto_jumpTime_of_invariant` to `ν(x) = π(x) · holdRate(x)`,
   using `StochasticCRNRegeneration.tsum_poissonWeight_mul_holdRate_mul_jumpPMF` and
   `tsum_ofReal_poissonWeight_mul_holdRate_ne_top` for Theorem 3.

## References

* D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
  modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018), 2561–2579,
  Theorems 2 and 3 (arXiv:1708.09356).
-/

@[expose] public section

namespace Domains.Biology.Biophysics.ComplexBalancedNonExplosion

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
open MathlibExt.Biology.Dynamics MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Biology.Dynamics.StochasticCRNRegeneration
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity
open MathlibExt.Biology.Dynamics.SystemsBiology

section InvariantMeasure

variable {σ : Type*} [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ]

private lemma measurableSet_jumpChain_eq (x₀ x : σ) (n : ℕ) :
    MeasurableSet {ω : ℕ → (σ → σ) × ℝ | ctmcJumpChain x ω n = x₀} :=
  measurable_jumpChain x n (measurableSet_singleton x₀)

private lemma hitAt_succ (K : σ → PMF σ) (x₀ x : σ) (n : ℕ) :
    JumpHold.inputMeasure K {ω | ctmcJumpChain x ω (n + 1) = x₀} =
      ∑' y, K x y * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} := by
  have h := lintegral_comp_first K x
    (F := fun y => ({ω | ctmcJumpChain y ω n = x₀}).indicator 1)
    (fun y => measurable_one.indicator (measurableSet_jumpChain_eq x₀ y n))
  simp only [lintegral_indicator_one (measurableSet_jumpChain_eq x₀ _ n)] at h
  rw [← h, ← lintegral_indicator_one (measurableSet_jumpChain_eq x₀ x (n + 1))]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  congr 1
  exact propext (by rw [JumpHold.ctmcJumpChain_succ_eq])

private lemma tsum_mul_hitAt (K : σ → PMF σ) {ν : σ → ℝ≥0∞}
    (hinv : ∀ y, ∑' x, ν x * K x y = ν y) (x₀ : σ) :
    ∀ n : ℕ, ∑' x, ν x * JumpHold.inputMeasure K {ω | ctmcJumpChain x ω n = x₀} = ν x₀
  | 0 => by
    classical
    have h0 : ∀ x : σ,
        JumpHold.inputMeasure K {ω | ctmcJumpChain x ω 0 = x₀} = if x = x₀ then 1 else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst hx
        have : {ω : ℕ → (σ → σ) × ℝ | ctmcJumpChain x ω 0 = x} = Set.univ :=
          Set.eq_univ_of_forall fun _ => rfl
        rw [this, measure_univ]
        simp
      · have : {ω : ℕ → (σ → σ) × ℝ | ctmcJumpChain x ω 0 = x₀} = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h => hx h
        rw [this, measure_empty]
        simp [hx]
    simp only [h0, mul_ite, mul_one, mul_zero, tsum_ite_eq]
  | n + 1 => by
    calc ∑' x, ν x * JumpHold.inputMeasure K {ω | ctmcJumpChain x ω (n + 1) = x₀}
        = ∑' x, ν x * ∑' y, K x y * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} :=
          tsum_congr fun x => by rw [hitAt_succ]
      _ = ∑' x, ∑' y, ν x * K x y * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} :=
          tsum_congr fun x => by
            rw [← ENNReal.tsum_mul_left]
            exact tsum_congr fun y => (mul_assoc _ _ _).symm
      _ = ∑' y, ∑' x, ν x * K x y * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} :=
          tsum_comm
      _ = ∑' y, (∑' x, ν x * K x y) * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} :=
          tsum_congr fun y => ENNReal.tsum_mul_right
      _ = ∑' y, ν y * JumpHold.inputMeasure K {ω | ctmcJumpChain y ω n = x₀} :=
          tsum_congr fun y => by rw [hinv y]
      _ = ν x₀ := tsum_mul_hitAt K hinv x₀ n

omit [Countable σ] [MeasurableSpace σ] [MeasurableSingletonClass σ] in
private lemma sum_indicator_jumpChain_eq_nVisits [DecidableEq σ] (x₀ x : σ)
    (ω : ℕ → (σ → σ) × ℝ) :
    ∀ N : ℕ, ∑ n ∈ range N,
        ({ω' : ℕ → (σ → σ) × ℝ | ctmcJumpChain x ω' n = x₀}).indicator
          (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω =
      (nVisits x₀ x ω N : ℝ≥0∞)
  | 0 => by simp [nVisits_zero]
  | N + 1 => by
    rw [sum_range_succ, sum_indicator_jumpChain_eq_nVisits x₀ x ω N, nVisits_succ]
    by_cases h : ctmcJumpChain x ω N = x₀
    · simp [h]
    · simp [h]

private lemma sum_hitAt_le_tsum_pow [DecidableEq σ] (K : σ → PMF σ) (x₀ x : σ) (N : ℕ) :
    ∑ n ∈ range N, JumpHold.inputMeasure K {ω | ctmcJumpChain x ω n = x₀} ≤
      ∑' k : ℕ, JumpHold.inputMeasure K {ω | visit x₀ x₀ 1 ω ≠ ⊤} ^ k := by
  set μ := JumpHold.inputMeasure K
  set A : ℕ → Set (ℕ → (σ → σ) × ℝ) := fun n => {ω | ctmcJumpChain x ω n = x₀}
  set B : ℕ → Set (ℕ → (σ → σ) × ℝ) := fun k => {ω | visit x₀ x k ω ≠ ⊤}
  have hAm : ∀ n, MeasurableSet (A n) := fun n => measurableSet_jumpChain_eq x₀ x n
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    (measurable_visit x₀ x k) (measurableSet_singleton ⊤).compl
  have hpt : ∀ ω, ∑ n ∈ range N, (A n).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω ≤
      ∑' k : ℕ, (B k).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω := by
    intro ω
    rw [sum_indicator_jumpChain_eq_nVisits]
    calc (nVisits x₀ x ω N : ℝ≥0∞)
        = ∑ _k ∈ range (nVisits x₀ x ω N), (1 : ℝ≥0∞) := by simp
      _ = ∑ k ∈ range (nVisits x₀ x ω N),
            (B k).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω := by
          refine sum_congr rfl fun k hk => ?_
          obtain ⟨m, -, hm⟩ := exists_visit_lt_of_lt_nVisits (mem_range.1 hk)
          have hmem : ω ∈ B k := by
            simp only [B, Set.mem_ofPred_eq, hm]
            exact ENat.natCast_ne_top m
          simp [hmem]
      _ ≤ ∑' k : ℕ, (B k).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω := sum_le_tsum _
  calc ∑ n ∈ range N, μ (A n)
      = ∑ n ∈ range N, ∫⁻ ω, (A n).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω ∂μ :=
        sum_congr rfl fun n _ => (lintegral_indicator_one (hAm n)).symm
    _ = ∫⁻ ω, ∑ n ∈ range N, (A n).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω ∂μ :=
        (lintegral_finsetSum _ fun n _ => measurable_one.indicator (hAm n)).symm
    _ ≤ ∫⁻ ω, ∑' k : ℕ, (B k).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω ∂μ :=
        lintegral_mono hpt
    _ = ∑' k : ℕ, ∫⁻ ω, (B k).indicator (1 : (ℕ → (σ → σ) × ℝ) → ℝ≥0∞) ω ∂μ :=
        lintegral_tsum fun k => (measurable_one.indicator (hBm k)).aemeasurable
    _ = ∑' k : ℕ, μ (B k) := tsum_congr fun k => lintegral_indicator_one (hBm k)
    _ ≤ ∑' k : ℕ, μ {ω | visit x₀ x₀ 1 ω ≠ ⊤} ^ k :=
        tsum_le_tsum fun k => measure_visit_le K x₀ x k

/-- **Discrete-time Poincaré recurrence for a finite invariant measure.** If `ν` is a finite
invariant measure for the jump kernel `K` (`∑_x ν(x) K(x, y) = ν(y)`, `∑_x ν(x) < ∞`) and
`ν(x₀) ≠ 0`, then the jump chain started at `x₀` returns to `x₀` almost surely. -/
theorem measure_return_eq_one_of_invariant [DecidableEq σ] (K : σ → PMF σ) {ν : σ → ℝ≥0∞}
    (hinv : ∀ y, ∑' x, ν x * K x y = ν y) (hfin : ∑' x, ν x ≠ ⊤)
    {x₀ : σ} (hx₀ : ν x₀ ≠ 0) :
    JumpHold.inputMeasure K {ω | visit x₀ x₀ 1 ω ≠ ⊤} = 1 := by
  set p := JumpHold.inputMeasure K {ω | visit x₀ x₀ 1 ω ≠ ⊤}
  by_contra hp
  have hplt : p < 1 := lt_of_le_of_ne prob_le_one hp
  have hgeom_ne : (∑' k : ℕ, p ^ k) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt hplt).ne'
  set C : ℝ≥0∞ := (∑' x, ν x) * ∑' k : ℕ, p ^ k
  have hC_ne : C ≠ ⊤ := ENNReal.mul_ne_top hfin hgeom_ne
  have hνx₀_ne : ν x₀ ≠ ⊤ := ne_top_of_le_ne_top hfin (le_tsum ν x₀)
  have hbound : ∀ N : ℕ, (N : ℝ≥0∞) * ν x₀ ≤ C := by
    intro N
    calc (N : ℝ≥0∞) * ν x₀
        = ∑ _n ∈ range N, ν x₀ := by rw [sum_const, card_range, nsmul_eq_mul]
      _ = ∑ n ∈ range N,
            ∑' x, ν x * JumpHold.inputMeasure K {ω | ctmcJumpChain x ω n = x₀} :=
          sum_congr rfl fun n _ => (tsum_mul_hitAt K hinv x₀ n).symm
      _ = ∑' x, ∑ n ∈ range N,
            ν x * JumpHold.inputMeasure K {ω | ctmcJumpChain x ω n = x₀} :=
          (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
      _ = ∑' x, ν x * ∑ n ∈ range N,
            JumpHold.inputMeasure K {ω | ctmcJumpChain x ω n = x₀} :=
          tsum_congr fun x => (mul_sum _ _ _).symm
      _ ≤ ∑' x, ν x * ∑' k : ℕ, p ^ k :=
          tsum_le_tsum fun x => mul_le_mul_right (sum_hitAt_le_tsum_pow K x₀ x N) _
      _ = C := ENNReal.tsum_mul_right
  have hpos : 0 < (ν x₀).toReal := ENNReal.toReal_pos hx₀ hνx₀_ne
  set N : ℕ := Nat.floor (C.toReal / (ν x₀).toReal) + 1
  have hNreal : (N : ℝ) * (ν x₀).toReal ≤ C.toReal := by
    have h1 := ENNReal.toReal_mono hC_ne (hbound N)
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast] at h1
    exact h1
  have hNgt : C.toReal / (ν x₀).toReal < (N : ℝ) := by
    simpa [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (C.toReal / (ν x₀).toReal)
  have hmul : C.toReal < (N : ℝ) * (ν x₀).toReal := (div_lt_iff₀ hpos).1 hNgt
  linarith

/-- If the jump chain started at `x₀` returns to `x₀` almost surely, then almost surely every
visit to `x₀` happens. -/
theorem ae_forall_visit_ne_top_self [DecidableEq σ] (K : σ → PMF σ) {x₀ : σ}
    (hp : JumpHold.inputMeasure K {ω | visit x₀ x₀ 1 ω ≠ ⊤} = 1) :
    ∀ᵐ ω ∂JumpHold.inputMeasure K, ∀ k, visit x₀ x₀ k ω ≠ ⊤ := by
  rw [ae_all_iff]
  intro k
  have hk : JumpHold.inputMeasure K {ω | visit x₀ x₀ k ω ≠ ⊤} = 1 := by
    induction k with
    | zero =>
      have : {ω : ℕ → (σ → σ) × ℝ | visit x₀ x₀ 0 ω ≠ ⊤} = Set.univ :=
        Set.eq_univ_of_forall fun ω => by
          simp only [Set.mem_ofPred_eq, visit_self_zero]
          exact ENat.natCast_ne_top 0
      rw [this, measure_univ]
    | succ k ih => rw [measure_visit_succ, ih, hp, one_mul]
  have hm : MeasurableSet {ω | visit x₀ x₀ k ω ≠ ⊤} :=
    (measurable_visit x₀ x₀ k) (measurableSet_singleton ⊤).compl
  rw [ae_iff]
  have := (prob_compl_eq_zero_iff hm).2 hk
  simpa [Set.compl_def] using this

/-- **Non-explosion from a finite invariant measure of the jump kernel.** If `q` is strictly
positive and `ν` is a finite invariant measure for `K` with `ν(x₀) ≠ 0`, then almost surely the
jump times of the jump–hold chain started at `x₀` tend to `∞`. -/
theorem ae_tendsto_jumpTime_of_invariant (K : σ → PMF σ) (q : σ → ℝ) (hq : ∀ x, 0 < q x)
    {ν : σ → ℝ≥0∞} (hinv : ∀ y, ∑' x, ν x * K x y = ν y) (hfin : ∑' x, ν x ≠ ⊤)
    {x₀ : σ} (hx₀ : ν x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure K, Tendsto (JumpHold.jumpTime q x₀ ω) atTop atTop := by
  classical
  set μ := JumpHold.inputMeasure K
  have hp : μ {ω | visit x₀ x₀ 1 ω ≠ ⊤} = 1 :=
    measure_return_eq_one_of_invariant K hinv hfin hx₀
  have hall : ∀ᵐ ω ∂μ, ∀ k, visit x₀ x₀ k ω ≠ ⊤ := ae_forall_visit_ne_top_self K hp
  have hret : ∀ᵐ ω ∂μ, visit x₀ x₀ 1 ω ≠ ⊤ := hall.mono fun _ h => h 1
  set g : σ → ℝ := fun y => if y = x₀ then 1 else 0
  set W := cycleSum q g x₀ x₀
  have hR_ae : returnReward q g x₀ =ᵐ[μ] fun ω => (ω 0).2 / q x₀ :=
    hret.mono fun ω h => returnReward_indicator_eq h
  have hc0_meas : Measurable (fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2) :=
    (measurable_pi_apply 0).snd
  have hc0_int : Integrable (fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2) μ := by
    have hmap : μ.map (fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2) = expMeasure 1 :=
      JumpHold.inputMeasure_map_clock K 0
    have hid : Integrable id (μ.map fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2) := by
      rw [hmap]; exact integrable_id_expMeasure one_pos
    exact hid.comp_measurable hc0_meas
  have hc0_mean : ∫ ω, (ω 0).2 ∂μ = 1 := by
    have hmap : μ.map (fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2) = expMeasure 1 :=
      JumpHold.inputMeasure_map_clock K 0
    have h1 := integral_map (μ := μ) hc0_meas.aemeasurable
      (aestronglyMeasurable_id (μ := μ.map fun ω : ℕ → (σ → σ) × ℝ => (ω 0).2))
    rw [hmap] at h1
    have h2 := integral_id_expMeasure one_pos
    rw [inv_one] at h2
    exact h1.symm.trans h2
  have hRint : Integrable (returnReward q g x₀) μ :=
    (hc0_int.div_const (q x₀)).congr hR_ae.symm
  have hRmean : μ[returnReward q g x₀] = 1 / q x₀ := by
    rw [integral_congr_ae hR_ae, integral_div, hc0_mean]
  have hWid : ∀ k, IdentDistrib (W k) (W 0) μ μ := fun k =>
    (identDistrib_cycleSum K q g hall k).trans (identDistrib_cycleSum K q g hall 0).symm
  have hWint : Integrable (W 0) μ :=
    (identDistrib_cycleSum K q g hall 0).integrable_iff.2 hRint
  have hWmean : μ[W 0] = 1 / q x₀ :=
    (identDistrib_cycleSum K q g hall 0).integral_eq.trans hRmean
  filter_upwards [strong_law_ae W hWint (pairwise_indepFun_cycleSum K q g hall) hWid,
    JumpHold.ae_clock_nonneg K] with ω hSLLN hE
  rw [hWmean] at hSLLN
  have hS_atTop : Tendsto (fun n : ℕ => ∑ k ∈ range n, W k ω) atTop atTop := by
    have hev : ∀ᶠ n : ℕ in atTop, 1 / (2 * q x₀) ≤ (n : ℝ)⁻¹ * ∑ k ∈ range n, W k ω := by
      have hlt : 1 / (2 * q x₀) < 1 / q x₀ := by
        have hqx := hq x₀
        rw [div_lt_div_iff₀ (by positivity) hqx]
        linarith
      filter_upwards [hSLLN.eventually (le_mem_nhds hlt)] with n hn
      simpa [smul_eq_mul] using hn
    have hlin : Tendsto (fun n : ℕ => (n : ℝ) * (1 / (2 * q x₀))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const (by have := hq x₀; positivity)
    refine tendsto_atTop_mono' atTop ?_ hlin
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have := mul_le_mul_of_nonneg_left hn hn_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at this
  have hS_le : ∀ n : ℕ, ∑ k ∈ range n, W k ω ≤
      JumpHold.jumpTime q x₀ ω (visit x₀ x₀ n ω).toNat := by
    intro n
    have hrew : ∑ k ∈ range n, W k ω = reward q g x₀ ω (visit x₀ x₀ n ω).toNat := by
      have h0 := reward_visit_eq q g x₀ x₀ ω n
      rw [visit_self_zero, ENat.toNat_zero] at h0
      simp only [reward, range_zero, sum_empty, zero_add] at h0
      exact h0.symm
    rw [hrew, ← reward_one]
    refine sum_le_sum fun i _ => ?_
    have hH : 0 ≤ JumpHold.holdingTime q x₀ ω i := div_nonneg (hE i) (hq _).le
    have hg1 : g (ctmcJumpChain x₀ ω i) ≤ 1 := by simp only [g]; split_ifs <;> norm_num
    simpa [one_mul] using mul_le_mul_of_nonneg_right hg1 hH
  refine tendsto_atTop.2 fun B => ?_
  obtain ⟨n, hn⟩ := (hS_atTop.eventually_ge_atTop B).exists
  exact eventually_atTop.2 ⟨(visit x₀ x₀ n ω).toNat, fun m hm =>
    hn.trans ((hS_le n).trans (jumpTime_mono hq hE hm))⟩

end InvariantMeasure

section Generic

variable {σ : Type*} [DecidableEq σ]

/-- The total jump rate `q(x) = ∑_{y ≠ x} q(x, y)`. -/
noncomputable def totalRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  ∑' y, if y = x then 0 else q x y

/-- The holding rate: the total rate, or `1` when the total rate is `0`. -/
noncomputable def holdRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  if totalRate q x = 0 then 1 else totalRate q x

/-- The jump quotients of the rates: `q(x, y)/q(x)` for `y ≠ x`, and staying put (`1` at `y = x`,
`0` elsewhere) when the total rate `q(x)` is `0`. -/
noncomputable def jumpProb (q : σ → σ → ℝ) (x y : σ) : ℝ :=
  if totalRate q x = 0 then (if y = x then 1 else 0)
  else (if y = x then 0 else q x y / totalRate q x)

/-- **A stationary weight with integrable rates prevents explosion** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 2). Let `σ` be countable with measurable singletons and let the rates
`q` satisfy `q x y ≥ 0` and summability of each off-diagonal row `y ↦ q x y`. Let `π` be a
probability distribution (`π x ≥ 0`, `∑ π = 1`) solving the forward equation
`∑_{y ≠ x} π y q y x = π x q(x)` for every `x`, with `∑_x π x q(x) < ∞`. Let `P` be the jump
kernel of `q` (padded by a fictitious self-loop of rate `1` at absorbing states). Then from every
initial state `x₀` with `π x₀ ≠ 0`, almost surely the jump times tend to `∞`.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018), 2561–2579,
Theorem 2. -/
theorem ae_tendsto_jumpTime_of_stationary [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {q : σ → σ → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    (_hbdd : ∀ x, BddAbove (Set.range fun y => q y x)) {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x)
    (hπ1 : HasSum π 1)
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (h13 : Summable fun x => π x * totalRate q x) (P : σ → PMF σ)
    (hP : ∀ x y, (P x y).toReal = jumpProb q x y) (x₀ : σ) (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂(JumpHold.inputMeasure P),
      Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop := by
  have htot_nn : ∀ x, 0 ≤ totalRate q x := fun x =>
    tsum_nonneg fun y => by split_ifs <;> [exact le_rfl; exact hq x y]
  have hhold_pos : ∀ x, 0 < holdRate q x := fun x => by
    unfold holdRate
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (htot_nn x) (Ne.symm h)
  have hq_zero_of_tot : ∀ x y, totalRate q x = 0 → y ≠ x → q x y = 0 := by
    intro x y htot hyx
    have hnn : ∀ z, 0 ≤ (if z = x then (0 : ℝ) else q x z) := fun z => by
      split_ifs <;> [exact le_rfl; exact hq x z]
    have hle : (if y = x then (0 : ℝ) else q x y) ≤ totalRate q x :=
      (hsum x).le_tsum y fun z _ => hnn z
    rw [ite_eq_right (fun h => absurd h hyx), htot] at hle
    exact le_antisymm hle (hq x y)
  set ν : σ → ℝ≥0∞ := fun x => ENNReal.ofReal (π x * holdRate q x)
  have hterm : ∀ x y, π x * holdRate q x * jumpProb q x y =
      (if x = y then 0 else π x * q x y) + (if totalRate q y = 0 ∧ x = y then π y else 0) := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      by_cases h : totalRate q x = 0 <;> simp [holdRate, jumpProb, h]
    · have hyx : y ≠ x := Ne.symm hxy
      by_cases h : totalRate q x = 0
      · simp [holdRate, jumpProb, hxy, hyx, h, hq_zero_of_tot x y h hyx]
      · simp [holdRate, jumpProb, hxy, hyx, h, mul_assoc, mul_div_cancel₀ _ h]
  have hinv : ∀ y, ∑' x, ν x * P x y = ν y := by
    intro y
    have hmul : ∀ x, ν x * P x y =
        ENNReal.ofReal (if x = y then 0 else π x * q x y) +
          ENNReal.ofReal (if totalRate q y = 0 ∧ x = y then π y else 0) := by
      intro x
      have hPxy : P x y = ENNReal.ofReal (jumpProb q x y) := by
        rw [← hP x y, ENNReal.ofReal_toReal (PMF.apply_ne_top (P x) y)]
      rw [hPxy, ← ENNReal.ofReal_mul (mul_nonneg (hπ x) (hhold_pos x).le), hterm x y,
        ENNReal.ofReal_add]
      · split_ifs <;> [exact le_rfl; exact mul_nonneg (hπ x) (hq x y)]
      · split_ifs <;> [exact hπ y; exact le_rfl]
    simp only [hmul]
    rw [tsum_add]
    have h1 : ∑' x, ENNReal.ofReal (if x = y then 0 else π x * q x y) =
        ENNReal.ofReal (π y * totalRate q y) := by
      rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun x => by split_ifs <;> [exact le_rfl; exact mul_nonneg (hπ x) (hq x y)])
          (hfwd y).summable,
        (hfwd y).tsum_eq]
    have h2 : ∑' x, ENNReal.ofReal (if totalRate q y = 0 ∧ x = y then π y else 0) =
        if totalRate q y = 0 then ENNReal.ofReal (π y) else 0 := by
      rw [tsum_eq_single y (fun x hx => by simp [hx])]
      by_cases h : totalRate q y = 0 <;> simp [h]
    rw [h1, h2]
    by_cases h : totalRate q y = 0 <;> simp [ν, holdRate, h]
  have hfin : ∑' x, ν x ≠ ⊤ := by
    set G : σ → ℝ := fun x => π x * totalRate q x + π x
    have hGsum : Summable G := h13.add hπ1.summable
    have hGnn : ∀ x, 0 ≤ G x := fun x =>
      add_nonneg (mul_nonneg (hπ x) (htot_nn x)) (hπ x)
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' x, G x)) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hGnn hGsum]
    refine tsum_le_tsum fun x => ENNReal.ofReal_le_ofReal ?_
    have hle : holdRate q x ≤ totalRate q x + 1 := by
      unfold holdRate
      split_ifs with h
      · rw [h]; norm_num
      · linarith
    calc π x * holdRate q x ≤ π x * (totalRate q x + 1) :=
          mul_le_mul_of_nonneg_left hle (hπ x)
      _ = G x := by simp only [G]; ring
  have hx₀_ν : ν x₀ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact mul_pos (lt_of_le_of_ne (hπ x₀) (Ne.symm hx₀)) (hhold_pos x₀)
  exact ae_tendsto_jumpTime_of_invariant P (holdRate q) hhold_pos hinv hfin hx₀_ν

end Generic

section ComplexBalancedCRN

open ComplexBalanced

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-- **Complex-balanced stochastic mass-action systems are non-explosive** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 3). Let `N` have finitely many species and reactions, let all rate
constants `κ r` be positive, and suppose the deterministic mass-action system is complex balanced
(`N.IsComplexBalanced κ c`) at some `c` with all entries positive. Then the stochastic
mass-action chain `massAction N κ` is non-explosive from every initial state `x₀`: almost surely
under its step law `inputMeasure`, its jump times `jumpTime x₀` tend to `∞`.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018), 2561–2579,
Theorem 3. -/
theorem ae_tendsto_jumpTime_of_isComplexBalanced (N : ReactionNetwork S ρ)
    {κ : ρ → ℝ} (hκ : ∀ r, 0 < κ r) {c : S → ℝ} (hc : ∀ s, 0 < c s)
    (hcb : N.IsComplexBalanced κ c) (x₀ : S → ℕ) :
    ∀ᵐ ω ∂(massAction N κ fun r => (hκ r).le).inputMeasure,
      Tendsto ((massAction N κ fun r => (hκ r).le).jumpTime x₀ ω) atTop atTop := by
  set hκ0 : ∀ r, 0 ≤ κ r := fun r => (hκ r).le
  set hc0 : ∀ s, 0 ≤ c s := fun s => (hc s).le
  set M := massAction N κ hκ0
  set ν : (S → ℕ) → ℝ≥0∞ :=
    fun x => ENNReal.ofReal (poissonWeight c x) * ENNReal.ofReal (M.holdRate x)
  have hinv : ∀ y, ∑' x, ν x * M.jumpPMF x y = ν y :=
    tsum_poissonWeight_mul_holdRate_mul_jumpPMF N hκ0 hcb hc0
  have hfin : ∑' x, ν x ≠ ⊤ :=
    tsum_ofReal_poissonWeight_mul_holdRate_ne_top N hκ0 hc0
  have hx₀ : ν x₀ ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (poissonWeight_pos hc x₀)).ne'
      (ENNReal.ofReal_pos.mpr (M.holdRate_pos x₀)).ne'
  exact ae_tendsto_jumpTime_of_invariant M.jumpPMF M.holdRate M.holdRate_pos hinv hfin hx₀

end ComplexBalancedCRN

end Domains.Biology.Biophysics.ComplexBalancedNonExplosion
