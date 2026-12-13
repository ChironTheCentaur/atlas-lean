/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.CriticalBlockScaling

/-!
# Finite-Graph 4D ADC Intersection-Clustering, 2-Vertex Hitting, Paley–Zygmund, and Multi-Scale CLT

This module establishes the unconditional finite-graph random-current intersection-clustering
machinery of Aizenman–Duminil-Copin (2021) on **any** finite ferromagnetic Ising graph
`(V, G, β, J)` (`β ≥ 0`, `J ≥ 0`), together with the multi-scale disjoint-annulus decomposition
bridging scale-wise conditional intersection multiplicity to 4th-cumulant vanishing and Gaussianity
in `d = 4`:

1. **General double-current event switching & cluster-conditioning factorization (`Section A`):**
   * `doubleCurrentEventSum_switch_pairSrc`: exact switching identity
     `Z^{B ∆ pairSrc u v, pairSrc u v}[P(n₁ + n₂)] = Z^{B, ∅}[P(n₁ + n₂) ∧ u ↔ v]`
     valid for every event `P : Current V → Prop` and all `u, v : V`.
   * Exact first-moment identities for set-intersection counts `|S ∩ C_{n₁+n₂}(x)|` in both
     sourceless (`(∅, ∅)`, giving the set-bubble `B_S(x) = ∑_{u ∈ S} ⟨σ_x σ_u⟩²`) and sourced
     (`(pairSrc x y, ∅)`) double-current ensembles.
   * Exact cluster-conditioning factorizations of `fourCurrentClusterIntersectSum` and
     `fourCurrentIntersectionCardSum` over the realization `S = C_{n₁+n₃}(x₁)` of the first
     double-current cluster.
2. **Generalized 5-vertex ADC decoupling, 2-vertex hitting & 2nd-moment bounds (`Section B`):**
   * `adc_four_current_decoupling_general`: unconditional 5-vertex generalization of
     `adc_four_current_decoupling_le` for arbitrary right-current source set `B : Finset V` and
     arbitrary target vertex `v : V`.
   * `sourced_doubleCurrent_twoVertex_hit_le`: **100% unconditional finite-graph 2-vertex hitting
     bound** via event switching + generalized ADC decoupling + Lebowitz:
     `Z^{xy, ∅}[u, v ∈ C(x)] / Z(∅)² ≤ ∑ w, ⟨σ_x σ_w⟩ ⟨σ_w σ_u⟩ ⟨σ_w σ_v⟩ ·
       (⟨σ_u σ_y⟩ ⟨σ_v σ_w⟩ + ⟨σ_u σ_v⟩ ⟨σ_y σ_w⟩ + ⟨σ_u σ_w⟩ ⟨σ_y σ_v⟩)`.
   * `sourced_doubleCurrent_inter_card_sq_le` and `sourceless_doubleCurrent_inter_card_sq_le`:
     **100% unconditional finite-graph second-moment bounds** on `|S ∩ C_{n₁+n₂}(x)|²` in terms of
     the set-bubble `B_S(w) = ∑_{v ∈ S} ⟨σ_w σ_v⟩²` and the `S`-triangle diagram.
3. **Weighted countable Paley–Zygmund inequality & hitting lower bounds (`Section C`):**
   * `tsum_paley_zygmund`: exact Cauchy–Schwarz / Paley–Zygmund lower bound for summable
     nonnegative weights.
   * `doubleCurrent_inter_card_paley_zygmund` and `sourceless_doubleCurrent_hit_prob_ge`:
     **100% unconditional finite-graph hitting-probability lower bounds** for `S ∩ C(x) ≠ ∅`.
4. **Multi-scale disjoint-annulus decomposition & 4D critical Gaussian CLT (`Section D`):**
   * `fourCurrentIntersectionCardSum_ge_sum_disjoint`, `adc_multiscale_ursell4_le`, and
     `adc_multiscale_block_cumulant_le`: unconditional finite-graph reductions showing that
     disjoint-annulus conditional hitting/intersection bounds `δ_j` sum directly to an improved
     `2 / ∑_j δ_j` prefactor in the 4-point Ursell and block-spin 4th-cumulant bounds.
   * `adc_4d_gaussian_clt_of_multiscale_multiplicity` and
     `adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`: conditional 4D Gaussian CLT
     theorems (including concrete `d = 4` free-boundary critical boxes `B_{2R}` at exact
     `β = Ising.betaC 4` using the unconditional `d = 4` IR ball bound of `CriticalBlockScaling`).

## Mathematical honesty & scope note

Sections A–C and the finite-graph multi-scale inequalities of Section D are **100% unconditional**
theorems on every finite ferromagnetic Ising graph `(V, G, β, J)`. The final 4D critical scaling
limit CLT (`adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity`) explicitly states the
scale-wise conditional intersection-multiplicity hypothesis `∑_j δ_{R, j} → ∞` (which in
Aizenman–Duminil-Copin (2021) is established via the 4D tree/box-crossing intersection clustering
argument on dyadic annuli) and box-doubling regularity.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235.
- C. M. Newman, *Inequalities for Ising models and field theories which obey the Lee–Yang
  theorem*, Comm. Math. Phys. 41 (1975), 1–9.
-/

@[expose] public section

open Finset SimpleGraph BigOperators Filter Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Ising StatMech.Ising.Criticality
open StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy StatMech.Sharpness.RandomCurrent

/-! ## A. General Double-Current Event Switching & Cluster-Conditioning Factorization -/

section EventSwitchingAndConditioning

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma norm_triple_le_adc (a b c : ℝ) (hc : ‖c‖ ≤ 1) :
    ‖a * b * c‖ ≤ ‖a‖ * ‖b‖ := by
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hc

private lemma summable_norm_prod_adc {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {h : α × β → ℝ} (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖)
    (hle : ∀ p : α × β, ‖h p‖ ≤ ‖f p.1‖ * ‖g p.2‖) : Summable fun p => ‖h p‖ :=
  (Summable.mul_of_nonneg hf hg (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)).of_nonneg_of_le (fun _ => norm_nonneg _) hle

private lemma summable_prod_adc {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    {h : α × β → ℝ} (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖)
    (hle : ∀ p : α × β, ‖h p‖ ≤ ‖f p.1‖ * ‖g p.2‖) : Summable h :=
  Summable.of_norm (summable_norm_prod_adc hf hg hle)

private lemma tsum_mul_tsum_prod_adc {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    (∑' a, f a) * (∑' b, g b) = ∑' p : α × β, f p.1 * g p.2 :=
  Summable.tsum_mul_tsum hf.of_norm hg.of_norm
    (summable_prod_adc hf hg fun _ => by rw [norm_mul])

private lemma copy_compl_sources_adc (m : ↥G.edgeFinset → ℕ) (S : Finset (Copy G m)) :
    RandomCurrent.sources (endsM G m) (univ \ S) =
      RandomCurrent.sources (endsM G m) univ ∆ RandomCurrent.sources (endsM G m) S := by
  have heq : (univ \ S : Finset (Copy G m)) = univ ∆ S := by
    ext x; simp [Finset.mem_symmDiff]
  rw [heq, RandomCurrent.sources_symmDiff]

private lemma summable_doubleCurrent_mul_real (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (F : Current V → ℝ) (hF : ∃ C : ℝ, ∀ m, ‖F m‖ ≤ C) :
    Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0)
        * F (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)) := by
  rcases hF with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC (fun _ => 0))
  refine summable_prod_adc (f := fun p => C * ‖weight G β J (ofEdgeFun G p)‖)
    (g := fun q => ‖weight G β J (ofEdgeFun G q)‖)
    ((summable_norm_weight_ofEdgeFun G β J).mul_left C |>.congr fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _))])
    ((summable_norm_weight_ofEdgeFun G β J).congr fun q => by
      rw [Real.norm_of_nonneg (norm_nonneg _)]) ?_
  intro pq
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg hC0 (norm_nonneg _)),
    Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : ‖if Sharpness.sources G (ofEdgeFun G pq.1) = A
      then weight G β J (ofEdgeFun G pq.1) else 0‖ ≤ ‖weight G β J (ofEdgeFun G pq.1)‖ := by
    split_ifs <;> simp
  have h2 : ‖if Sharpness.sources G (ofEdgeFun G pq.2) = B
      then weight G β J (ofEdgeFun G pq.2) else 0‖ ≤ ‖weight G β J (ofEdgeFun G pq.2)‖ := by
    split_ifs <;> simp
  have h3 := hC (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  calc ‖if Sharpness.sources G (ofEdgeFun G pq.1) = A
          then weight G β J (ofEdgeFun G pq.1) else 0‖ *
        ‖if Sharpness.sources G (ofEdgeFun G pq.2) = B
          then weight G β J (ofEdgeFun G pq.2) else 0‖ *
        ‖F (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)‖
      ≤ ‖weight G β J (ofEdgeFun G pq.1)‖ * ‖weight G β J (ofEdgeFun G pq.2)‖ * C := by
        exact mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) h3
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * ‖weight G β J (ofEdgeFun G pq.1)‖ * ‖weight G β J (ofEdgeFun G pq.2)‖ := by ring

/-- Edge-copy superposition representation of `doubleCurrentEventSum` for an arbitrary event `P`. -/
theorem doubleCurrentEventSum_eq_edgecopy (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J A B P =
      ∑' m : ↥G.edgeFinset → ℕ,
        (∑ S : Finset (Copy G m),
          (if RandomCurrent.sources (endsM G m) S = A then (1 : ℝ) else 0)
            * (if RandomCurrent.sources (endsM G m) (univ \ S) = B then 1 else 0))
          * weight G β J (ofEdgeFun G m)
          * (if P (ofEdgeFun G m) then 1 else 0) := by
  unfold doubleCurrentEventSum
  have h1 := summable_doubleCurrentEvent G β J A B P
  have h2 : Summable (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
      (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
          then weight G β J (ofEdgeFun G s.2.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
            then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)
        * (if P (ofEdgeFun G s.1) then 1 else 0)) := by
    rw [← (pairEquivSigma (E := ↥G.edgeFinset)).summable_iff]
    refine h1.congr fun ⟨p, q⟩ => ?_
    simp only [Function.comp_apply, pairEquivSigma, Equiv.coe_fn_mk]
    have hsub : (fun e => p e + q e - p e) = q := by funext e; omega
    rw [hsub, ofEdgeFun_add]
  have heq : (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)) =
      (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
        (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
            then weight G β J (ofEdgeFun G s.2.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
              then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)
          * (if P (ofEdgeFun G s.1) then 1 else 0)) ∘ (pairEquivSigma (E := ↥G.edgeFinset)) := by
    funext ⟨p, q⟩
    simp only [Function.comp_apply, pairEquivSigma, Equiv.coe_fn_mk]
    have hsub : (fun e => p e + q e - p e) = q := by funext e; omega
    rw [hsub, ofEdgeFun_add]
  have h3 : (∑' s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m},
        (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
            then weight G β J (ofEdgeFun G s.2.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
              then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)
          * (if P (ofEdgeFun G s.1) then 1 else 0)) =
      ∑' m : ↥G.edgeFinset → ℕ,
        ∑' K : {p : ↥G.edgeFinset → ℕ // p ≤ m},
          (if Sharpness.sources G (ofEdgeFun G K.1) = A
              then weight G β J (ofEdgeFun G K.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G (fun e => m e - K.1 e)) = B
                then weight G β J (ofEdgeFun G (fun e => m e - K.1 e)) else 0)
            * (if P (ofEdgeFun G m) then 1 else 0) :=
    Summable.tsum_sigma' (fun _ => (hasSum_fintype _).summable) h2
  calc ∑' x : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
          (if Sharpness.sources G (ofEdgeFun G x.1) = A
              then weight G β J (ofEdgeFun G x.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G x.2) = B
                  then weight G β J (ofEdgeFun G x.2) else 0)
            * (if P (fun e => ofEdgeFun G x.1 e + ofEdgeFun G x.2 e) then 1 else 0)
      = ∑' s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m},
          (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
              then weight G β J (ofEdgeFun G s.2.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
                then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)
            * (if P (ofEdgeFun G s.1) then 1 else 0) := by
        rw [heq]
        exact (pairEquivSigma (E := ↥G.edgeFinset)).tsum_eq
          (fun s : Σ m : (↥G.edgeFinset → ℕ), {p : ↥G.edgeFinset → ℕ // p ≤ m} =>
            (if Sharpness.sources G (ofEdgeFun G s.2.1) = A
                then weight G β J (ofEdgeFun G s.2.1) else 0)
              * (if Sharpness.sources G (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) = B
                  then weight G β J (ofEdgeFun G (fun e => s.1 e - s.2.1 e)) else 0)
              * (if P (ofEdgeFun G s.1) then 1 else 0))
    _ = ∑' m : ↥G.edgeFinset → ℕ,
          ∑' K : {p : ↥G.edgeFinset → ℕ // p ≤ m},
            (if Sharpness.sources G (ofEdgeFun G K.1) = A
                then weight G β J (ofEdgeFun G K.1) else 0)
              * (if Sharpness.sources G (ofEdgeFun G (fun e => m e - K.1 e)) = B
                  then weight G β J (ofEdgeFun G (fun e => m e - K.1 e)) else 0)
              * (if P (ofEdgeFun G m) then 1 else 0) := h3
    _ = _ := by
        refine tsum_congr fun m => ?_
        rw [tsum_fintype, ← Finset.sum_mul, sourcePair_superposition_bridge]

open Classical in
/-- **General double-current event switching identity:**
for any source set `B : Finset V`, any vertices `u, v : V` (including `u = v`), and any
superposition-dependent event `P : Current V → Prop`:
`Z^{B ∆ pairSrc u v, pairSrc u v}[P(n₁ + n₂)] = Z^{B, ∅}[P(n₁ + n₂) ∧ u ↔ v]`. -/
theorem doubleCurrentEventSum_switch_pairSrc (β : ℝ) (J : Sym2 V → ℝ)
    (B : Finset V) (u v : V) (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J (B ∆ pairSrc u v) (pairSrc u v) P =
      doubleCurrentEventSum G β J B ∅
        (fun m => P m ∧ CurrentConnected G m u v) := by
  classical
  rw [doubleCurrentEventSum_eq_edgecopy, doubleCurrentEventSum_eq_edgecopy]
  refine tsum_congr fun m => ?_
  by_cases hm : RandomCurrent.sources (endsM G m) univ = B
  · have hL : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = pairSrc u v then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v).card : ℝ) := by
      rw [Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources_adc, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v
      · rw [hS, symmDiff_symmDiff_cancel_left]; simp
      · simp [hS]
    have hR : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) =
        ((Finset.univ.powerset.filter fun S : Finset (Copy G m) =>
            RandomCurrent.sources (endsM G m) S = B).card : ℝ) := by
      rw [Finset.powerset_univ, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [copy_compl_sources_adc, hm]
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · simp [hS]
      · simp [hS]
    rw [hL, hR, switching_card_pairSrc G m B hm u v]
    have hconn_iff : RandomCurrent.connK (endsM G m) univ u v ↔
        CurrentConnected G (ofEdgeFun G m) u v := connK_univ_iff G m u v
    by_cases hP : P (ofEdgeFun G m) <;> by_cases hc : CurrentConnected G (ofEdgeFun G m) u v
    · have hc' : RandomCurrent.connK (endsM G m) univ u v := hconn_iff.mpr hc
      simp [hP, hc, hc']
    · have hc' : ¬ RandomCurrent.connK (endsM G m) univ u v := fun h => hc (hconn_iff.mp h)
      simp [hP, hc, hc']
    · simp [hP, hc]
    · simp [hP, hc]
  · have hL0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = pairSrc u v then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B ∆ pairSrc u v
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ pairSrc u v := by
          rw [copy_compl_sources_adc, hS]
          intro hEq
          apply hm
          have h1 := congrArg (fun X : Finset V => X ∆ (B ∆ pairSrc u v)) hEq
          simp only [symmDiff_symmDiff_cancel_right] at h1
          rw [h1, symmDiff_comm (pairSrc u v), symmDiff_symmDiff_cancel_right]
        simp [hne]
      · simp [hS]
    have hR0 : (∑ S : Finset (Copy G m),
        (if RandomCurrent.sources (endsM G m) S = B then (1 : ℝ) else 0)
          * (if RandomCurrent.sources (endsM G m) (univ \ S) = ∅ then 1 else 0)) = 0 := by
      refine Finset.sum_eq_zero fun S _ => ?_
      by_cases hS : RandomCurrent.sources (endsM G m) S = B
      · have hne : RandomCurrent.sources (endsM G m) (univ \ S) ≠ ∅ := by
          rw [copy_compl_sources_adc, hS]
          intro h0; exact hm (symmDiff_eq_bot.mp h0)
        simp [hne]
      · simp [hS]
    rw [hL0, hR0]; ring

/-- Symmetry of `doubleCurrentEventSum` in the two source sets `A` and `B`. -/
theorem doubleCurrentEventSum_swap (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J B A P := by
  unfold doubleCurrentEventSum
  refine (Equiv.prodComm (↥G.edgeFinset → ℕ) (↥G.edgeFinset → ℕ)).tsum_eq
    (fun pq => (if Sharpness.sources G (ofEdgeFun G pq.1) = A
        then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0)
      * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)) |>.symm.trans ?_
  refine tsum_congr fun ⟨p, q⟩ => ?_
  have hadd : (fun e => ofEdgeFun G q e + ofEdgeFun G p e) =
      (fun e => ofEdgeFun G p e + ofEdgeFun G q e) := by funext e; omega
  dsimp only [Equiv.prodComm_apply, Prod.swap]
  congr 1
  · exact mul_comm _ _
  · simp only [hadd]

/-- Symmetry of `sourcePairConnSum` in the two source sets `A` and `B`. -/
lemma sourcePairConnSum_swap (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (u v : V) :
    sourcePairConnSum G β J A B u v = sourcePairConnSum G β J B A u v := by
  classical
  have h1 : ∀ X Y : Finset V,
      sourcePairConnSum G β J X Y u v =
        doubleCurrentEventSum G β J X Y (fun m => CurrentConnected G m u v) := by
    intro X Y
    unfold sourcePairConnSum doubleCurrentEventSum
    refine tsum_congr fun pq => by rw [ofEdgeFun_add]
  rw [h1, h1, doubleCurrentEventSum_swap]

open Classical in
/-- Connected component (cluster) `C_m(x)` of vertex `x` in current `m`. -/
noncomputable def connCompSet (m : Current V) (x : V) : Finset V :=
  Finset.univ.filter fun u => CurrentConnected G m x u

omit [DecidableEq V] [DecidableRel G.Adj] in
open Classical in
lemma mem_connCompSet {m : Current V} {x u : V} :
    u ∈ connCompSet G m x ↔ CurrentConnected G m x u := by
  simp [connCompSet]

open Classical in
/-- Double-current sum weighted by the set-intersection cardinality `#(S ∩ C_{n₁+n₂}(x))`. -/
noncomputable def doubleCurrentSetInterCardSum (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V)
    (x : V) : ℝ :=
  ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0)
      * ((S.filter fun u =>
            CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u).card : ℝ)

open Classical in
/-- Double-current sum weighted by the squared set-intersection cardinality
`#(S ∩ C_{n₁+n₂}(x))²`. -/
noncomputable def doubleCurrentSetInterCardSqSum (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V)
    (x : V) : ℝ :=
  ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
    (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0)
      * ((S.filter fun u =>
            CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u).card : ℝ)
          ^ 2

open Classical in
/-- Double-current sum weighted by the set-hitting indicator `1_{S ∩ C_{n₁+n₂}(x) ≠ ∅}`. -/
noncomputable def doubleCurrentSetHitSum (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V)
    (x : V) : ℝ :=
  doubleCurrentEventSum G β J A B (fun m => ∃ u ∈ S, CurrentConnected G m x u)

/-- Finite-graph set-bubble sum `B_S(x) = ∑ u ∈ S, ⟨σ_x σ_u⟩²`. -/
noncomputable def setBubble (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x : V) : ℝ :=
  ∑ u ∈ S, (twoPt G β J x u) ^ 2

/-- Exact linearity-of-expectation formula for `doubleCurrentSetInterCardSum`. -/
theorem doubleCurrentSetInterCardSum_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V) (x : V) :
    doubleCurrentSetInterCardSum G β J A B S x =
      ∑ u ∈ S, sourcePairConnSum G β J A B x u := by
  classical
  have hterm : ∀ u : V, sourcePairConnSum G β J A B x u =
      doubleCurrentEventSum G β J A B (fun m => CurrentConnected G m x u) := by
    intro u
    unfold sourcePairConnSum doubleCurrentEventSum
    refine tsum_congr fun pq => by rw [ofEdgeFun_add]
  simp_rw [hterm]
  unfold doubleCurrentEventSum doubleCurrentSetInterCardSum
  rw [← Summable.tsum_finsetSum (fun u _ =>
    summable_doubleCurrentEvent G β J A B (fun m => CurrentConnected G m x u))]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp

/-- **Exact sourceless double-current set-intersection first moment:**
`Z^{∅, ∅}[|S ∩ C(x)|] / Z(∅)² = B_S(x) = ∑ u ∈ S, ⟨σ_x σ_u⟩²`. -/
theorem doubleCurrent_sourceless_expected_inter_card_eq_setBubble (β : ℝ) (J : Sym2 V → ℝ)
    (S : Finset V) (x : V) :
    doubleCurrentSetInterCardSum G β J ∅ ∅ S x / (currentSum G β J ∅) ^ 2 =
      setBubble G β J S x := by
  rw [doubleCurrentSetInterCardSum_eq_sum, Finset.sum_div]
  unfold setBubble
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sourcePairConnSum_pairSrc_eq_mul_currentSum]
  have hemp : (∅ : Finset V) ∆ pairSrc x u = pairSrc x u := bot_symmDiff (pairSrc x u)
  rw [hemp]
  unfold twoPt
  rw [current_representation]
  ring

/-- **Exact sourced double-current set-intersection first moment:**
`Z^{xy, ∅}[|S ∩ C(x)|] / Z(∅)² = ∑ u ∈ S, ⟨σ_x σ_u⟩ ⟨σ_u σ_y⟩`. -/
theorem doubleCurrent_sourced_expected_inter_card_eq_sum (β : ℝ) (J : Sym2 V → ℝ)
    (S : Finset V) (x y : V) :
    doubleCurrentSetInterCardSum G β J (pairSrc x y) ∅ S x / (currentSum G β J ∅) ^ 2 =
      ∑ u ∈ S, twoPt G β J x u * twoPt G β J u y := by
  rw [doubleCurrentSetInterCardSum_eq_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, pairSrc_symmDiff_pairSrc_left]
  unfold twoPt
  rw [current_representation, current_representation, pairSrc_comm y u]
  ring

/-- **Exact cluster-conditioning factorization of 4-current intersection indicator:**
conditioning on the first cluster `S = C_{n₁+n₃}(x₁)` factors `fourCurrentClusterIntersectSum`
as `∑ S, Z^{A₁, B₁}[C(x₁) = S] · Z^{A₂, B₂}[S ∩ C(x₃) ≠ ∅]`. -/
theorem fourCurrent_cluster_conditioning_intersect (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ B₁ A₂ B₂ x₁ x₃ =
      ∑ S : Finset V,
        doubleCurrentEventSum G β J A₁ B₁ (fun m => connCompSet G m x₁ = S) *
          doubleCurrentSetHitSum G β J A₂ B₂ S x₃ := by
  classical
  have hterm : ∀ S : Finset V,
      doubleCurrentEventSum G β J A₁ B₁ (fun m => connCompSet G m x₁ = S) *
        doubleCurrentSetHitSum G β J A₂ B₂ S x₃ =
      ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
          ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
        fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if connCompSet G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ = S ∧
              (∃ u ∈ S, CurrentConnected G
                (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u)
            then 1 else 0) := by
    intro S
    unfold doubleCurrentSetHitSum doubleCurrentEventSum
    have h1n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₁
              then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₁
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if connCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₁ = S
                then 1 else 0)‖) :=
      summable_norm_prod_adc (summable_norm_weight_ofEdgeFun G β J)
        (summable_norm_weight_ofEdgeFun G β J) fun pq => by
          refine norm_triple_le_adc _ _ _ (by split_ifs <;> simp) |>.trans ?_
          exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
            (norm_nonneg _) (norm_nonneg _)
    have h2n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₂
              then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₂
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if ∃ u ∈ S, CurrentConnected G
                (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₃ u
                then 1 else 0)‖) :=
      summable_norm_prod_adc (summable_norm_weight_ofEdgeFun G β J)
        (summable_norm_weight_ofEdgeFun G β J) fun pq => by
          refine norm_triple_le_adc _ _ _ (by split_ifs <;> simp) |>.trans ?_
          exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
            (norm_nonneg _) (norm_nonneg _)
    rw [tsum_mul_tsum_prod_adc h1n h2n]
    refine tsum_congr fun q => ?_
    unfold fourCurrentWeight
    by_cases h1 : connCompSet G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ = S <;>
      by_cases h2 : ∃ u ∈ S, CurrentConnected G
          (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u <;>
      simp [h1, h2]
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum (fun S _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  unfold fourCurrentClusterIntersectSum
  refine tsum_congr fun q => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
  set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
  set S₀ : Finset V := connCompSet G m₁ x₁
  rw [Finset.sum_eq_single S₀]
  · have hiff : (∃ u ∈ S₀, CurrentConnected G m₂ x₃ u) ↔ clustersIntersect G m₁ m₂ x₁ x₃ := by
      unfold clustersIntersect
      constructor
      · rintro ⟨u, huS, hu2⟩; exact ⟨u, (mem_connCompSet G).mp huS, hu2⟩
      · rintro ⟨u, hu1, hu2⟩; exact ⟨u, (mem_connCompSet G).mpr hu1, hu2⟩
    by_cases h : clustersIntersect G m₁ m₂ x₁ x₃
    · simp [S₀, h, hiff.mpr h]
    · have hn : ¬ ∃ u ∈ S₀, CurrentConnected G m₂ x₃ u := fun hc => h (hiff.mp hc)
      simp [S₀, h, hn]
  · intro S _ hne; simp [S₀, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ S₀) h

/-- **Exact cluster-conditioning factorization of 4-current intersection cardinality:**
`fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ =`
`∑ S, Z^{A₁, B₁}[C(x₁) = S] · Z^{A₂, B₂}[|S ∩ C(x₃)|]`. -/
theorem fourCurrent_cluster_conditioning_card (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ =
      ∑ S : Finset V,
        doubleCurrentEventSum G β J A₁ B₁ (fun m => connCompSet G m x₁ = S) *
          doubleCurrentSetInterCardSum G β J A₂ B₂ S x₃ := by
  classical
  have hterm : ∀ S : Finset V,
      doubleCurrentEventSum G β J A₁ B₁ (fun m => connCompSet G m x₁ = S) *
        doubleCurrentSetInterCardSum G β J A₂ B₂ S x₃ =
      ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
          ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
        fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if connCompSet G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ = S
            then ((S.filter fun u => CurrentConnected G
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card : ℝ)
            else 0) := by
    intro S
    unfold doubleCurrentEventSum doubleCurrentSetInterCardSum
    have h1n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₁
              then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₁
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if connCompSet G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₁ = S
                then 1 else 0)‖) :=
      summable_norm_prod_adc (summable_norm_weight_ofEdgeFun G β J)
        (summable_norm_weight_ofEdgeFun G β J) fun pq => by
          refine norm_triple_le_adc _ _ _ (by split_ifs <;> simp) |>.trans ?_
          exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
            (norm_nonneg _) (norm_nonneg _)
    have h2s : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₂
              then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₂
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * ((S.filter fun u => CurrentConnected G
                (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₃ u).card : ℝ)‖) := by
      refine summable_norm_prod_adc (f := fun p => (S.card : ℝ) * ‖weight G β J (ofEdgeFun G p)‖)
        (g := fun q => ‖weight G β J (ofEdgeFun G q)‖)
        ((summable_norm_weight_ofEdgeFun G β J).mul_left (S.card : ℝ) |>.congr fun p => by
          rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))])
        ((summable_norm_weight_ofEdgeFun G β J).congr fun q => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]) ?_
      intro pq
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)),
        Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Nat.cast_nonneg _)]
      have hcard : ((S.filter fun u => CurrentConnected G
          (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x₃ u).card : ℝ) ≤ (S.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le S _
      have h1 : ‖if Sharpness.sources G (ofEdgeFun G pq.1) = A₂
          then weight G β J (ofEdgeFun G pq.1) else 0‖ ≤ ‖weight G β J (ofEdgeFun G pq.1)‖ := by
        split_ifs <;> simp
      have h2 : ‖if Sharpness.sources G (ofEdgeFun G pq.2) = B₂
          then weight G β J (ofEdgeFun G pq.2) else 0‖ ≤ ‖weight G β J (ofEdgeFun G pq.2)‖ := by
        split_ifs <;> simp
      calc _ ≤ ‖weight G β J (ofEdgeFun G pq.1)‖ * ‖weight G β J (ofEdgeFun G pq.2)‖ *
              (S.card : ℝ) :=
            mul_le_mul (mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)) hcard
              (Nat.cast_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (S.card : ℝ) * ‖weight G β J (ofEdgeFun G pq.1)‖ *
              ‖weight G β J (ofEdgeFun G pq.2)‖ := by ring
    rw [tsum_mul_tsum_prod_adc h1n h2s]
    refine tsum_congr fun q => ?_
    unfold fourCurrentWeight
    by_cases h1 : connCompSet G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ = S <;>
      simp [h1, mul_assoc]
  simp_rw [hterm]
  have hsumm_S : ∀ S : Finset V, Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if connCompSet G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ = S
          then ((S.filter fun u => CurrentConnected G
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card : ℝ)
          else 0)) := by
    intro S
    refine Summable.of_norm
      (((summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).mul_right (S.card : ℝ)).of_nonneg_of_le
        (fun _ => norm_nonneg _) fun q => ?_)
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    split_ifs
    · rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast Finset.card_filter_le S _
    · simp
  rw [← Summable.tsum_finsetSum (fun S _ => hsumm_S S)]
  unfold fourCurrentIntersectionCardSum fourCurrentClusterIntersectionCard
  refine tsum_congr fun q => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
  set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
  set S₀ : Finset V := connCompSet G m₁ x₁
  rw [Finset.sum_eq_single S₀]
  · simp only [S₀, ↓reduceIte]
    congr 2
    ext u
    simp [connCompSet]
  · intro S _ hne; simp [S₀, Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ S₀) h

end EventSwitchingAndConditioning

/-! ## B. Generalized 5-Vertex ADC Decoupling, 2-Vertex Hitting & 2nd-Moment Bounds -/

section TwoVertexHittingAndSecondMoment

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma fourCurrent_intersect_add_disjoint_adc (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) :
    fourCurrentClusterIntersectSum G β J A₁ B₁ A₂ B₂ x₁ x₃ +
      fourCurrentClusterDisjointSum G β J A₁ B₁ A₂ B₂ x₁ x₃ =
    (currentSum G β J A₁ * currentSum G β J B₁) *
      (currentSum G β J A₂ * currentSum G β J B₂) := by
  classical
  unfold fourCurrentClusterIntersectSum fourCurrentClusterDisjointSum
  rw [← (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _).tsum_add
    (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  have hsum1 : ∀ q,
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ then 1 else 0) +
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (if ¬ clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
              (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ then 1 else 0) =
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q := by
    intro q
    by_cases h : clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
        (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ <;> simp [h]
  simp_rw [hsum1]
  rw [← sourcePairSum_eq_mul G β J A₁ B₁, ← sourcePairSum_eq_mul G β J A₂ B₂]
  unfold sourcePairSum fourCurrentWeight
  have h1n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₁ then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₁
              then weight G β J (ofEdgeFun G pq.2) else 0)‖) :=
    summable_norm_prod_adc
      (summable_norm_currentSum_summand G β J A₁) (summable_norm_currentSum_summand G β J B₁)
      (fun _ => by rw [norm_mul])
  have h2n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A₂ then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B₂
              then weight G β J (ofEdgeFun G pq.2) else 0)‖) :=
    summable_norm_prod_adc
      (summable_norm_currentSum_summand G β J A₂) (summable_norm_currentSum_summand G β J B₂)
      (fun _ => by rw [norm_mul])
  exact (tsum_mul_tsum_prod_adc h1n h2n).symm

private lemma sourcePairConnSum_add_disconn_adc (β : ℝ) (J : Sym2 V → ℝ)
    (A B : Finset V) (u v : V) :
    sourcePairConnSum G β J A B u v + sourcePairDisconnSum G β J A B u v =
      currentSum G β J A * currentSum G β J B := by
  classical
  rw [← sourcePairSum_eq_mul]
  unfold sourcePairConnSum sourcePairDisconnSum sourcePairSum
  have hsumm_c : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v then 1 else 0)) := by
    refine (summable_doubleCurrentEvent G β J A B (fun m => CurrentConnected G m u v)).congr
      fun pq => by rw [ofEdgeFun_add]
  have hsumm_d : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      ((if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0))
        * (if ¬ CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v
            then 1 else 0)) := by
    refine (summable_doubleCurrentEvent G β J A B (fun m => ¬ CurrentConnected G m u v)).congr
      fun pq => by rw [ofEdgeFun_add]
  rw [← hsumm_c.tsum_add hsumm_d]
  refine tsum_congr fun pq => ?_
  by_cases hc : CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) u v <;> simp [hc]

/-- **Generalized cluster-complement disconnection decomposition for arbitrary `B : Finset V` and
arbitrary target `v : V`:**
`sourcePairDisconnSum (pairSrc x₁ x₂) B x₁ v =`
`∑_{S : v ∉ S, x₁ ∈ S, pairSrc x₁ x₂ ⊆ S} ⟨σ_{x₁} σ_{x₂}⟩_{J|S} · Z^{∅, B}[notConnComp v = S]`. -/
theorem adc_disconn_general_eq_sum_cluster_compl (β : ℝ) (J : Sym2 V → ℝ)
    (B : Finset V) (x₁ x₂ v : V) :
    sourcePairDisconnSum G β J (pairSrc x₁ x₂) B x₁ v =
      ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S),
        expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) := by
  classical
  set F := Finset.univ.filter (fun S : Finset V => v ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S)
  have hstep1 : sourcePairDisconnSum G β J (pairSrc x₁ x₂) B x₁ v =
      ∑ S ∈ F, doubleCurrentEventSum G β J (pairSrc x₁ x₂) B
        (fun m => notConnComp G m v = S) := by
    unfold sourcePairDisconnSum doubleCurrentEventSum
    rw [← Summable.tsum_finsetSum (fun S _ =>
      summable_doubleCurrentEvent G β J (pairSrc x₁ x₂) B
        (fun m => notConnComp G m v = S))]
    refine tsum_congr fun pq => ?_
    rw [← Finset.mul_sum]
    set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
    have hm_eq : ofEdgeFun G (fun e => pq.1 e + pq.2 e) = m := (ofEdgeFun_add G pq.1 pq.2).symm
    rw [hm_eq]
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₁ x₂
    · by_cases hdis : ¬ CurrentConnected G m x₁ v
      · have hdis' : ¬ CurrentConnected G m v x₁ := fun h => hdis h.symm
        set S₀ := notConnComp G m v
        have hvS₀ : v ∉ S₀ := by
          rw [mem_notConnComp]; exact not_not.mpr (SimpleGraph.Reachable.refl v)
        have hx1S₀ : x₁ ∈ S₀ := (mem_notConnComp G).mpr hdis'
        have hsub : pairSrc x₁ x₂ ⊆ S₀ := by
          intro w hw
          rw [mem_notConnComp]
          have h12 : CurrentConnected G m x₁ x₂ :=
            currentConnected_of_sources_pairSrc G pq.1 pq.2 hsrc1
          by_cases h12eq : x₁ = x₂
          · subst h12eq; simp [pairSrc_self] at hw
          · rw [pairSrc_of_ne h12eq, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact hdis'
            · intro hv2; exact hdis' (SimpleGraph.Reachable.trans hv2 h12.symm)
        have hmemS₀ : S₀ ∈ F := by simp [F, hvS₀, hx1S₀, hsub]
        have hsum1 : (∑ S ∈ F, if notConnComp G m v = S then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · simp [S₀]
          · intro S _ hne; simp [S₀, Ne.symm hne]
          · intro h; exact absurd hmemS₀ h
        rw [ite_eq_left hdis, hsum1]
      · push Not at hdis
        have hsum0 : (∑ S ∈ F, if notConnComp G m v = S then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S hS => ?_
          rw [Finset.mem_filter] at hS
          have hne : notConnComp G m v ≠ S := by
            intro hEq
            exact ((mem_notConnComp G).mp (hEq ▸ hS.2.2.1)) hdis.symm
          simp [hne]
        rw [ite_eq_right (not_not.mpr hdis), hsum0]
    · simp [hsrc1]
  rw [hstep1]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [Finset.mem_filter] at hS
  exact doubleCurrentEventSum_factor_rightB G β J S (pairSrc x₁ x₂) B
    (fun m => notConnComp G m v = S)
    (fun m hm => noCrossing_of_event G m S v hS.2.1 hm)
    (fun m m' hagree => ⟨fun hm => notConnComp_congr G m m' S v hS.2.1 hm hagree,
      fun hm' => notConnComp_congr G m' m S v hS.2.1 hm'
        (fun i hi hni => (hagree i hi hni).symm)⟩)
    hS.2.2.2

/-- **Generalized 5-vertex ADC 4-current decoupling inequality (100% unconditional finite-graph):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`), every right-current
source set `B : Finset V`, and all `x₁, x₂, v : V`:
`sourcePairConnSum G β J (pairSrc x₁ x₂) B x₁ v · Z(∅)² ≤`
`fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ B ∅ x₁ v`. -/
theorem adc_four_current_decoupling_general {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B : Finset V) (x₁ x₂ v : V) :
    sourcePairConnSum G β J (pairSrc x₁ x₂) B x₁ v * (currentSum G β J ∅) ^ 2 ≤
      fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ B ∅ x₁ v := by
  classical
  have hswap : fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ B ∅ x₁ v =
      fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ ∅ B x₁ v := by
    unfold fourCurrentClusterIntersectSum
    let E : (((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) ≃
        (((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) :=
      (Equiv.refl _).prodCongr (Equiv.prodComm _ _)
    rw [← E.tsum_eq]
    refine tsum_congr fun ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩ => ?_
    have hw : fourCurrentWeight G β J (pairSrc x₁ x₂) ∅ B ∅ (E ((p₁, p₂), (q₁, q₂))) =
        fourCurrentWeight G β J (pairSrc x₁ x₂) ∅ ∅ B ((p₁, p₂), (q₁, q₂)) := by
      unfold fourCurrentWeight
      simp only [E, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodComm_apply,
        Prod.map_apply, Prod.swap]
      ring
    have hadd : (fun e => ofEdgeFun G (E ((p₁, p₂), (q₁, q₂))).2.1 e +
          ofEdgeFun G (E ((p₁, p₂), (q₁, q₂))).2.2 e) =
        (fun e => ofEdgeFun G q₁ e + ofEdgeFun G q₂ e) := by
      funext e
      simp only [E, Equiv.prodCongr_apply, Equiv.refl_apply, Equiv.prodComm_apply,
        Prod.map_apply, Prod.swap]
      omega
    rw [hw]
    simp only [hadd]
    rfl
  rw [hswap]
  have htotL := sourcePairConnSum_add_disconn_adc G β J (pairSrc x₁ x₂) B x₁ v
  have htotR := fourCurrent_intersect_add_disjoint_adc G β J (pairSrc x₁ x₂) ∅ ∅ B x₁ v
  suffices hdis : fourCurrentClusterDisjointSum G β J (pairSrc x₁ x₂) ∅ ∅ B x₁ v ≤
      sourcePairDisconnSum G β J (pairSrc x₁ x₂) B x₁ v * (currentSum G β J ∅) ^ 2 by
    have hZeq : (currentSum G β J (pairSrc x₁ x₂) * currentSum G β J B) *
          (currentSum G β J ∅) ^ 2 =
        (currentSum G β J (pairSrc x₁ x₂) * currentSum G β J ∅) *
          (currentSum G β J ∅ * currentSum G β J B) := by ring
    nlinarith
  set F := Finset.univ.filter (fun S : Finset V => v ∉ S ∧ x₁ ∈ S ∧ pairSrc x₁ x₂ ⊆ S)
  have hdis_split : fourCurrentClusterDisjointSum G β J (pairSrc x₁ x₂) ∅ ∅ B x₁ v =
      ∑ S ∈ F,
        doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
          (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) *
        doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) := by
    have hprod_S : ∀ S : Finset V,
        doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
            (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) *
          doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) =
        ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
            ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
          fourCurrentWeight G β J (pairSrc x₁ x₂) ∅ ∅ B q *
            (if (∀ w ∈ Sᶜ, ¬ CurrentConnected G
                    (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) w x₁) ∧
                notConnComp G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v = S
              then 1 else 0) := by
      intro S
      unfold doubleCurrentEventSum
      have h1n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
          ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x₁ x₂
                then weight G β J (ofEdgeFun G pq.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G pq.2) = ∅
                  then weight G β J (ofEdgeFun G pq.2) else 0)
            * (if ∀ w ∈ Sᶜ, ¬ CurrentConnected G
                    (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) w x₁
                  then 1 else 0)‖) :=
        summable_norm_prod_adc (summable_norm_weight_ofEdgeFun G β J)
          (summable_norm_weight_ofEdgeFun G β J) fun pq => by
            refine norm_triple_le_adc _ _ _ (by split_ifs <;> simp) |>.trans ?_
            exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
              (norm_nonneg _) (norm_nonneg _)
      have h2n : Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
          ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
                then weight G β J (ofEdgeFun G pq.1) else 0)
            * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                  then weight G β J (ofEdgeFun G pq.2) else 0)
            * (if notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) v = S
                  then 1 else 0)‖) :=
        summable_norm_prod_adc (summable_norm_weight_ofEdgeFun G β J)
          (summable_norm_weight_ofEdgeFun G β J) fun pq => by
            refine norm_triple_le_adc _ _ _ (by split_ifs <;> simp) |>.trans ?_
            exact mul_le_mul (by split_ifs <;> simp) (by split_ifs <;> simp)
              (norm_nonneg _) (norm_nonneg _)
      rw [tsum_mul_tsum_prod_adc h1n h2n]
      refine tsum_congr fun q => ?_
      unfold fourCurrentWeight
      have hite : ∀ (P1 P2 : Prop) [Decidable P1] [Decidable P2] (a b : ℝ),
          (a * (if P1 then 1 else 0)) * (b * (if P2 then 1 else 0)) =
            (a * b) * (if P1 ∧ P2 then 1 else 0) := by
        intro P1 P2 _ _ a b; by_cases h1 : P1 <;> by_cases h2 : P2 <;> simp [h1, h2]
      exact hite _ _ _ _
    simp_rw [hprod_S]
    rw [← Summable.tsum_finsetSum (fun S _ =>
      summable_fourCurrent_mul_ind G β J (pairSrc x₁ x₂) ∅ ∅ B _)]
    unfold fourCurrentClusterDisjointSum
    refine tsum_congr fun q => ?_
    rw [← Finset.mul_sum]
    set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
    set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
    by_cases hsrc1 : Sharpness.sources G (ofEdgeFun G q.1.1) = pairSrc x₁ x₂
    · by_cases hdis : ¬ clustersIntersect G m₁ m₂ x₁ v
      · set S₀ := notConnComp G m₂ v
        have hvS₀ : v ∉ S₀ := by
          rw [mem_notConnComp]; exact not_not.mpr (SimpleGraph.Reachable.refl v)
        have hx1S₀ : x₁ ∈ S₀ := by
          rw [mem_notConnComp]
          intro h2
          exact hdis ⟨x₁, SimpleGraph.Reachable.refl x₁, h2⟩
        have h12S₀ : pairSrc x₁ x₂ ⊆ S₀ := by
          intro w hw
          rw [mem_notConnComp]
          have h12 : CurrentConnected G m₁ x₁ x₂ :=
            currentConnected_of_sources_pairSrc G q.1.1 q.1.2 hsrc1
          by_cases h12eq : x₁ = x₂
          · subst h12eq; simp [pairSrc_self] at hw
          · rw [pairSrc_of_ne h12eq, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact (mem_notConnComp G).mp hx1S₀
            · intro hv2; exact hdis ⟨w, h12, hv2⟩
        have hmemS₀ : S₀ ∈ F := by simp [F, hvS₀, hx1S₀, h12S₀]
        have hnoS₀ : ∀ w ∈ S₀ᶜ, ¬ CurrentConnected G m₁ w x₁ := by
          intro w hw hwx1
          have hv2 : CurrentConnected G m₂ v w := by
            rw [Finset.mem_compl, mem_notConnComp, not_not] at hw
            exact hw
          exact hdis ⟨w, hwx1.symm, hv2⟩
        have hsum1 : (∑ S ∈ F,
            if (∀ w ∈ Sᶜ, ¬ CurrentConnected G m₁ w x₁) ∧ notConnComp G m₂ v = S
              then (1 : ℝ) else 0) = 1 := by
          rw [Finset.sum_eq_single S₀]
          · rw [ite_eq_left ⟨hnoS₀, rfl⟩]
          · intro S _ hne; exact ite_eq_right (fun h => hne h.2.symm)
          · intro h; exact absurd hmemS₀ h
        rw [ite_eq_left hdis, hsum1]
      · push Not at hdis
        have hsum0 : (∑ S ∈ F,
            if (∀ w ∈ Sᶜ, ¬ CurrentConnected G m₁ w x₁) ∧ notConnComp G m₂ v = S
              then (1 : ℝ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun S _ => ?_
          have hbad : ¬ ((∀ w ∈ Sᶜ, ¬ CurrentConnected G m₁ w x₁) ∧ notConnComp G m₂ v = S) := by
            rintro ⟨hno, hEq⟩
            rcases hdis with ⟨u, hu1, hu2⟩
            have huSc : u ∈ Sᶜ := by
              rw [Finset.mem_compl, ← hEq, mem_notConnComp, not_not]
              exact hu2
            exact hno u huSc hu1.symm
          exact ite_eq_right hbad
        rw [ite_eq_right (not_not.mpr hdis), hsum0]
    · unfold fourCurrentWeight
      simp [hsrc1]
  rw [hdis_split, adc_disconn_general_eq_sum_cluster_compl G β J B x₁ x₂ v, Finset.sum_mul]
  refine Finset.sum_le_sum fun S hS => ?_
  rw [Finset.mem_filter] at hS
  have hright_nn : 0 ≤ doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) := by
    unfold doubleCurrentEventSum
    refine tsum_nonneg fun pq => ?_
    have h1 : 0 ≤ if Sharpness.sources G (ofEdgeFun G pq.1) = ∅
        then weight G β J (ofEdgeFun G pq.1) else 0 := by
      split_ifs
      · exact weight_nonneg_of_ferro G hβ hJ _
      · exact le_rfl
    have h2 : 0 ≤ if Sharpness.sources G (ofEdgeFun G pq.2) = B
        then weight G β J (ofEdgeFun G pq.2) else 0 := by
      split_ifs
      · exact weight_nonneg_of_ferro G hβ hJ _
      · exact le_rfl
    have h3 : 0 ≤ if notConnComp G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) v = S
        then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hleft_le := adc_set_disconn_le_couplingIn G hβ hJ S x₁ x₂ hS.2.2.1 hS.2.2.2
  calc doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
          (fun m => ∀ w ∈ Sᶜ, ¬ CurrentConnected G m w x₁) *
        doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S)
      ≤ (expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) * (currentSum G β J ∅) ^ 2) *
          doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) :=
        mul_le_mul_of_nonneg_right hleft_le hright_nn
    _ = expectationJ G β (couplingIn J S) (pairSrc x₁ x₂) *
          doubleCurrentEventSum G β J ∅ B (fun m => notConnComp G m v = S) *
          (currentSum G β J ∅) ^ 2 := by ring

open Classical in
/-- **Exact 4-point finite-graph 2-vertex hitting bound (100% unconditional):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and all `x, y, u, v : V`:
`Z^{xy, ∅}[x ↔ u ∧ x ↔ v] / Z(∅)² ≤ ∑ w : V, ⟨σ_x σ_w⟩ ⟨σ_w σ_u⟩ ⟨σ_w σ_v⟩ ⟨σ_u σ_y σ_v σ_w⟩`. -/
theorem sourced_doubleCurrent_twoVertex_hit_le_fourPt {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ w : V, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v * fourPt G β J u y v w := by
  classical
  set Z0 := currentSum G β J ∅
  have hZ0pos : 0 < Z0 := currentSum_empty_pos G β J
  have hZ4pos : 0 < Z0 ^ 4 := pow_pos hZ0pos 4
  have hZ0ne : Z0 ≠ 0 := hZ0pos.ne'
  -- Step 1: switch `(x, u)` to move to `(pairSrc x u, pairSrc u y)`.
  have hsw : doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) =
      sourcePairConnSum G β J (pairSrc x u) (pairSrc u y) x v := by
    have hcomm : doubleCurrentEventSum G β J (pairSrc x y) ∅
          (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) =
        doubleCurrentEventSum G β J (pairSrc x y) ∅
          (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x u) := by
      unfold doubleCurrentEventSum
      refine tsum_congr fun pq => by simp [and_comm]
    rw [hcomm, ← doubleCurrentEventSum_switch_pairSrc G β J (pairSrc x y) x u
      (fun m => CurrentConnected G m x v)]
    rw [pairSrc_symmDiff_pairSrc_left, pairSrc_comm y u, doubleCurrentEventSum_swap]
    unfold sourcePairConnSum doubleCurrentEventSum
    refine tsum_congr fun pq => by rw [ofEdgeFun_add]
  -- Step 2: generalized 5-vertex ADC decoupling + union bound over intersection vertex `w`.
  have hdec := adc_four_current_decoupling_general G hβ hJ (pairSrc u y) x u v
  have hunion := fourCurrentClusterIntersectSum_le_sum_connSum G hβ hJ
    (pairSrc x u) (pairSrc u y) x v
  -- Step 3: evaluate each `w`-summand by single-graph switching.
  have heval : ∑ w : V,
        sourcePairConnSum G β J (pairSrc x u) ∅ x w *
          sourcePairConnSum G β J (pairSrc u y) ∅ v w =
      Z0 ^ 4 * ∑ w : V,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v * fourPt G β J u y v w := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [sourcePairConnSum_pairSrc_eq_mul_currentSum, sourcePairConnSum_pairSrc_eq_mul_currentSum,
      pairSrc_symmDiff_pairSrc_left, pairSrc_comm u w, pairSrc_comm v w]
    have hquad : pairSrc u y ∆ pairSrc w v = quadSrc u y v w := by
      unfold quadSrc; rw [pairSrc_comm w v]
    rw [hquad]
    unfold twoPt fourPt
    simp only [current_representation]
    change (currentSum G β J (pairSrc w u) * currentSum G β J (pairSrc x w)) *
        (currentSum G β J (quadSrc u y v w) * currentSum G β J (pairSrc w v)) =
      Z0 ^ 4 * (currentSum G β J (pairSrc x w) / Z0 * (currentSum G β J (pairSrc w u) / Z0) *
        (currentSum G β J (pairSrc w v) / Z0) * (currentSum G β J (quadSrc u y v w) / Z0))
    field_simp [hZ0ne]
  have hmul : doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) * Z0 ^ 2 ≤
      Z0 ^ 4 * ∑ w : V,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v * fourPt G β J u y v w := by
    calc doubleCurrentEventSum G β J (pairSrc x y) ∅
            (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) * Z0 ^ 2
        = sourcePairConnSum G β J (pairSrc x u) (pairSrc u y) x v * Z0 ^ 2 := by rw [hsw]
      _ ≤ fourCurrentClusterIntersectSum G β J (pairSrc x u) ∅ (pairSrc u y) ∅ x v := hdec
      _ ≤ ∑ w : V, sourcePairConnSum G β J (pairSrc x u) ∅ x w *
            sourcePairConnSum G β J (pairSrc u y) ∅ v w := hunion
      _ = _ := heval
  rw [div_le_iff₀ (sq_pos_of_pos hZ0pos)]
  have hmul' : doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) * Z0 ^ 2 ≤
      (∑ w : V, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
        fourPt G β J u y v w) * Z0 ^ 2 * Z0 ^ 2 := by
    linarith
  exact le_of_mul_le_mul_right hmul' (sq_pos_of_pos hZ0pos)

open Classical in
/-- **100% Unconditional finite-graph 2-vertex hitting bound (pure 2-point Lebowitz form):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`) and all `x, y, u, v : V`:
`Z^{xy, ∅}[x ↔ u ∧ x ↔ v] / Z(∅)² ≤ ∑ w : V, ⟨σ_x σ_w⟩ ⟨σ_w σ_u⟩ ⟨σ_w σ_v⟩ ·`
`(⟨σ_u σ_y⟩ ⟨σ_v σ_w⟩ + ⟨σ_u σ_v⟩ ⟨σ_y σ_w⟩ + ⟨σ_u σ_w⟩ ⟨σ_y σ_v⟩)`. -/
theorem sourced_doubleCurrent_twoVertex_hit_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) /
      (currentSum G β J ∅) ^ 2 ≤
    ∑ w : V, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
      (twoPt G β J u y * twoPt G β J v w +
       twoPt G β J u v * twoPt G β J y w +
       twoPt G β J u w * twoPt G β J y v) := by
  refine (sourced_doubleCurrent_twoVertex_hit_le_fourPt G hβ hJ x y u v).trans ?_
  refine Finset.sum_le_sum fun w _ => ?_
  have hU4 := lebowitz_ursell4_nonpos G hβ hJ u y v w
  unfold ursell4 at hU4
  have h4le : fourPt G β J u y v w ≤
      twoPt G β J u y * twoPt G β J v w +
      twoPt G β J u v * twoPt G β J y w +
      twoPt G β J u w * twoPt G β J y v := by linarith
  have hpre : 0 ≤ twoPt G β J x w * twoPt G β J w u * twoPt G β J w v :=
    mul_nonneg (mul_nonneg (twoPt_nonneg_of_ferro G hβ hJ x w)
      (twoPt_nonneg_of_ferro G hβ hJ w u)) (twoPt_nonneg_of_ferro G hβ hJ w v)
  exact mul_le_mul_of_nonneg_left h4le hpre

/-- Symmetry of `twoPt` in its two vertex arguments. -/
lemma twoPt_comm (β : ℝ) (J : Sym2 V → ℝ) (x y : V) :
    twoPt G β J x y = twoPt G β J y x := by
  unfold twoPt; rw [pairSrc_comm]

open Classical in
/-- Exact expansion of `doubleCurrentSetInterCardSqSum` into pairwise 2-vertex hitting sums. -/
theorem doubleCurrentSetInterCardSqSum_eq_sum (β : ℝ) (J : Sym2 V → ℝ) (A B S : Finset V) (x : V) :
    doubleCurrentSetInterCardSqSum G β J A B S x =
      ∑ u ∈ S, ∑ v ∈ S,
        doubleCurrentEventSum G β J A B
          (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) := by
  classical
  have hinner : ∀ u ∈ S,
      (∑ v ∈ S, doubleCurrentEventSum G β J A B
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v)) =
      ∑' pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ),
        (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
                then weight G β J (ofEdgeFun G pq.2) else 0)
          * (∑ v ∈ S, if CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u ∧
                CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x v
              then (1 : ℝ) else 0) := by
    intro u _
    unfold doubleCurrentEventSum
    rw [← Summable.tsum_finsetSum (fun v _ =>
      summable_doubleCurrentEvent G β J A B
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v))]
    refine tsum_congr fun pq => by rw [← Finset.mul_sum]
  rw [Finset.sum_congr rfl hinner]
  have hsumm_u : ∀ u ∈ S, Summable (fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
      (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
        * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0)
        * (∑ v ∈ S, if CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u ∧
              CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x v
            then (1 : ℝ) else 0)) := by
    intro u _
    refine summable_doubleCurrent_mul_real G β J A B
      (fun m => ∑ v ∈ S,
        if CurrentConnected G m x u ∧ CurrentConnected G m x v then (1 : ℝ) else 0)
      ⟨(S.card : ℝ), fun m => ?_⟩
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num)]
    calc ∑ v ∈ S, (if CurrentConnected G m x u ∧ CurrentConnected G m x v then (1 : ℝ) else 0)
        ≤ ∑ _v ∈ S, (1 : ℝ) := Finset.sum_le_sum fun v _ => by split_ifs <;> norm_num
      _ = (S.card : ℝ) := by simp
  rw [← Summable.tsum_finsetSum hsumm_u]
  unfold doubleCurrentSetInterCardSqSum
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  rw [Finset.card_filter, Nat.cast_sum, sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hu : CurrentConnected G m x u <;> by_cases hv : CurrentConnected G m x v <;>
    simp [hu, hv]

/-- **100% Unconditional finite-graph second-moment bound for sourced double currents:**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`), every vertex subset
`S : Finset V`, and all `x, y : V`:
`Z^{xy, ∅}[|S ∩ C(x)|²] / Z(∅)² ≤`
`2 · ∑ w, ⟨σ_x σ_w⟩ B_S(w) (∑ u ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_y⟩) +`
`∑ w, ⟨σ_x σ_w⟩ ⟨σ_w σ_y⟩ (∑ u ∈ S, ∑ v ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_v⟩ ⟨σ_v σ_w⟩)`. -/
theorem sourced_doubleCurrent_inter_card_sq_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (x y : V) :
    doubleCurrentSetInterCardSqSum G β J (pairSrc x y) ∅ S x / (currentSum G β J ∅) ^ 2 ≤
      2 * (∑ w : V, twoPt G β J x w * setBubble G β J S w *
            (∑ u ∈ S, twoPt G β J w u * twoPt G β J u y)) +
        ∑ w : V, twoPt G β J x w * twoPt G β J w y *
          (∑ u ∈ S, ∑ v ∈ S, twoPt G β J w u * twoPt G β J u v * twoPt G β J v w) := by
  classical
  rw [doubleCurrentSetInterCardSqSum_eq_sum, Finset.sum_div]
  have hstep1 : (∑ u ∈ S, (∑ v ∈ S, doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v)) /
        (currentSum G β J ∅) ^ 2) ≤
      ∑ u ∈ S, ∑ v ∈ S, ∑ w : V,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w +
           twoPt G β J u v * twoPt G β J y w +
           twoPt G β J u w * twoPt G β J y v) := by
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun v _ => sourced_doubleCurrent_twoVertex_hit_le G hβ hJ x y u v
  refine hstep1.trans (le_of_eq ?_)
  -- Swap `w` to the outside and split into the three Lebowitz diagrams.
  have hswap1 : (∑ u ∈ S, ∑ v ∈ S, ∑ w : V,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w +
           twoPt G β J u v * twoPt G β J y w +
           twoPt G β J u w * twoPt G β J y v)) =
      ∑ w : V, ∑ u ∈ S, ∑ v ∈ S,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w +
           twoPt G β J u v * twoPt G β J y w +
           twoPt G β J u w * twoPt G β J y v) := by
    calc _ = ∑ u ∈ S, ∑ w : V, ∑ v ∈ S, _ :=
          Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hswap1, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hT1 : (∑ u ∈ S, ∑ v ∈ S,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w)) =
      twoPt G β J x w * setBubble G β J S w *
        (∑ u ∈ S, twoPt G β J w u * twoPt G β J u y) := by
    unfold setBubble
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [twoPt_comm G β J v w]; ring
  have hT2 : (∑ u ∈ S, ∑ v ∈ S,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u v * twoPt G β J y w)) =
      twoPt G β J x w * twoPt G β J w y *
        (∑ u ∈ S, ∑ v ∈ S, twoPt G β J w u * twoPt G β J u v * twoPt G β J v w) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [twoPt_comm G β J v w, twoPt_comm G β J y w]; ring
  have hT3 : (∑ u ∈ S, ∑ v ∈ S,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u w * twoPt G β J y v)) =
      twoPt G β J x w * setBubble G β J S w *
        (∑ v ∈ S, twoPt G β J w v * twoPt G β J v y) := by
    rw [Finset.sum_comm]
    unfold setBubble
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [twoPt_comm G β J u w, twoPt_comm G β J y v]; ring
  have hsplit : (∑ u ∈ S, ∑ v ∈ S,
        twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w +
           twoPt G β J u v * twoPt G β J y w +
           twoPt G β J u w * twoPt G β J y v)) =
      (∑ u ∈ S, ∑ v ∈ S, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u y * twoPt G β J v w)) +
      (∑ u ∈ S, ∑ v ∈ S, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u v * twoPt G β J y w)) +
      (∑ u ∈ S, ∑ v ∈ S, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
          (twoPt G β J u w * twoPt G β J y v)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  rw [hsplit, hT1, hT2, hT3]
  ring

/-- **100% Unconditional finite-graph second-moment bound for sourceless double currents:**
specializing `sourced_doubleCurrent_inter_card_sq_le` to `x = y` (`pairSrc x x = ∅`):
`E^{∅, ∅}[|S ∩ C(x)|²] ≤`
`2 · ∑ w, ⟨σ_x σ_w⟩ B_S(w) (∑ u ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_x⟩) +`
`∑ w, ⟨σ_x σ_w⟩² (∑ u ∈ S, ∑ v ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_v⟩ ⟨σ_v σ_w⟩)`. -/
theorem sourceless_doubleCurrent_inter_card_sq_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (x : V) :
    doubleCurrentSetInterCardSqSum G β J ∅ ∅ S x / (currentSum G β J ∅) ^ 2 ≤
      2 * (∑ w : V, twoPt G β J x w * setBubble G β J S w *
            (∑ u ∈ S, twoPt G β J w u * twoPt G β J u x)) +
        ∑ w : V, (twoPt G β J x w) ^ 2 *
          (∑ u ∈ S, ∑ v ∈ S, twoPt G β J w u * twoPt G β J u v * twoPt G β J v w) := by
  have h := sourced_doubleCurrent_inter_card_sq_le G hβ hJ S x x
  rw [pairSrc_self] at h
  refine h.trans (le_of_eq ?_)
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [twoPt_comm G β J w x, sq]

end TwoVertexHittingAndSecondMoment

/-! ## C. Weighted Countable Paley–Zygmund Inequality & Double-Current Hitting Lower Bounds -/

section PaleyZygmund

/-- **Exact weighted countable Paley–Zygmund inequality (cleared-denominator form):**
for any nonnegative summable weights `w : α → ℝ` and nonnegative `X : α → ℝ` such that
`w · 1_{X > 0}`, `w · X`, and `w · X²` are summable:
`(∑' ω, w ω * X ω)² ≤ (∑' ω, w ω * 1_{0 < X ω}) · (∑' ω, w ω * (X ω)²)`. -/
theorem tsum_paley_zygmund_mul {α : Type*} {w X : α → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hX : ∀ ω, 0 ≤ X ω)
    (hs0 : Summable fun ω => w ω * (if 0 < X ω then (1 : ℝ) else 0))
    (hs1 : Summable fun ω => w ω * X ω)
    (hs2 : Summable fun ω => w ω * (X ω) ^ 2) :
    (∑' ω, w ω * X ω) ^ 2 ≤
      (∑' ω, w ω * (if 0 < X ω then (1 : ℝ) else 0)) * (∑' ω, w ω * (X ω) ^ 2) := by
  set P := ∑' ω, w ω * (if 0 < X ω then (1 : ℝ) else 0)
  set M1 := ∑' ω, w ω * X ω
  set M2 := ∑' ω, w ω * (X ω) ^ 2
  have hP0 : 0 ≤ P := tsum_nonneg fun ω => mul_nonneg (hw ω) (by split_ifs <;> norm_num)
  have hM20 : 0 ≤ M2 := tsum_nonneg fun ω => mul_nonneg (hw ω) (sq_nonneg _)
  -- For every `t : ℝ`, `0 ≤ ∑' ω, w ω * (X ω - t * 1_{X > 0})² = M2 - 2 t M1 + t² P`.
  have hquad : ∀ t : ℝ, 0 ≤ M2 - 2 * t * M1 + t ^ 2 * P := by
    intro t
    have hpt : ∀ ω, w ω * (X ω - t * (if 0 < X ω then (1 : ℝ) else 0)) ^ 2 =
        w ω * (X ω) ^ 2 - (2 * t) * (w ω * X ω) +
          t ^ 2 * (w ω * (if 0 < X ω then (1 : ℝ) else 0)) := by
      intro ω
      by_cases hpos : 0 < X ω
      · rw [ite_eq_left hpos]; ring
      · have hX0 : X ω = 0 := le_antisymm (not_lt.mp hpos) (hX ω)
        rw [ite_eq_right hpos, hX0]; ring
    have hsum_nn : 0 ≤ ∑' ω, w ω * (X ω - t * (if 0 < X ω then (1 : ℝ) else 0)) ^ 2 :=
      tsum_nonneg fun ω => mul_nonneg (hw ω) (sq_nonneg _)
    simp_rw [hpt] at hsum_nn
    have hsub := hs2.sub (hs1.mul_left (2 * t))
    rw [hsub.tsum_add (hs0.mul_left (t ^ 2)), hs2.tsum_sub (hs1.mul_left (2 * t)),
      tsum_mul_left, tsum_mul_left] at hsum_nn
    exact hsum_nn
  rcases eq_or_lt_of_le hP0 with hPeq | hPpos
  · -- If `P = 0`, then `w ω * X ω = 0` for all `ω` (otherwise `M2 - 2 t M1` could be negative).
    have hM10 : M1 = 0 := by
      by_contra hne
      have hbad := hquad ((M2 + 1) / (2 * M1))
      rw [← hPeq, mul_zero, add_zero] at hbad
      have hsimp : 2 * ((M2 + 1) / (2 * M1)) * M1 = M2 + 1 := by field_simp [hne]
      linarith
    rw [hM10, sq, zero_mul, ← hPeq, zero_mul]
  · have hopt := hquad (M1 / P)
    have hPne : P ≠ 0 := hPpos.ne'
    have hrew : (M2 - 2 * (M1 / P) * M1 + (M1 / P) ^ 2 * P) * P = P * M2 - M1 ^ 2 := by
      field_simp [hPne]; ring
    have hmul_nn : 0 ≤ P * M2 - M1 ^ 2 := by
      rw [← hrew]
      exact mul_nonneg hopt hP0
    linarith

/-- **Exact weighted countable Paley–Zygmund inequality (ratio form):**
if `0 < ∑' ω, w ω * (X ω)²`, then
`(∑' ω, w ω * X ω)² / (∑' ω, w ω * (X ω)²) ≤ ∑' ω, w ω * 1_{0 < X ω}`. -/
theorem tsum_paley_zygmund {α : Type*} {w X : α → ℝ}
    (hw : ∀ ω, 0 ≤ w ω) (hX : ∀ ω, 0 ≤ X ω)
    (hs0 : Summable fun ω => w ω * (if 0 < X ω then (1 : ℝ) else 0))
    (hs1 : Summable fun ω => w ω * X ω)
    (hs2 : Summable fun ω => w ω * (X ω) ^ 2)
    (hM2 : 0 < ∑' ω, w ω * (X ω) ^ 2) :
    (∑' ω, w ω * X ω) ^ 2 / (∑' ω, w ω * (X ω) ^ 2) ≤
      ∑' ω, w ω * (if 0 < X ω then (1 : ℝ) else 0) := by
  rw [div_le_iff₀ hM2]
  exact tsum_paley_zygmund_mul hw hX hs0 hs1 hs2

section DoubleCurrentPaleyZygmund

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **100% Unconditional finite-graph Paley–Zygmund bound for double-current set hitting:**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`), any source sets
`A, B : Finset V`, any target subset `S : Finset V`, and any `x : V`:
`(Z^{A, B}[|S ∩ C(x)|])² ≤ Z^{A, B}[S ∩ C(x) ≠ ∅] · Z^{A, B}[|S ∩ C(x)|²]`. -/
theorem doubleCurrent_inter_card_paley_zygmund {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B S : Finset V) (x : V) :
    (doubleCurrentSetInterCardSum G β J A B S x) ^ 2 ≤
      doubleCurrentSetHitSum G β J A B S x *
        doubleCurrentSetInterCardSqSum G β J A B S x := by
  classical
  let w : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1) else 0)
      * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
            then weight G β J (ofEdgeFun G pq.2) else 0)
  let X : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    ((S.filter fun u =>
        CurrentConnected G (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u).card : ℝ)
  have hw : ∀ pq, 0 ≤ w pq := fun pq => by
    dsimp only [w]
    refine mul_nonneg ?_ ?_ <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  have hX : ∀ pq, 0 ≤ X pq := fun pq => Nat.cast_nonneg _
  have hpos_iff : ∀ pq, (0 < X pq) ↔
      (∃ u ∈ S, CurrentConnected G
        (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u) := by
    intro pq
    dsimp only [X]
    rw [Nat.cast_pos, Finset.card_pos]
    constructor
    · rintro ⟨u, hu⟩; rw [Finset.mem_filter] at hu; exact ⟨u, hu.1, hu.2⟩
    · rintro ⟨u, huS, hcu⟩; exact ⟨u, Finset.mem_filter.mpr ⟨huS, hcu⟩⟩
  have hhit : doubleCurrentSetHitSum G β J A B S x =
      ∑' pq, w pq * (if 0 < X pq then (1 : ℝ) else 0) := by
    unfold doubleCurrentSetHitSum doubleCurrentEventSum
    refine tsum_congr fun pq => ?_
    dsimp only [w]
    by_cases h : 0 < X pq
    · simp [h, (hpos_iff pq).mp h]
    · have hn : ¬ ∃ u ∈ S, CurrentConnected G
          (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u :=
        fun hc => h ((hpos_iff pq).mpr hc)
      simp [h, hn]
  have hs0 : Summable fun pq => w pq * (if 0 < X pq then (1 : ℝ) else 0) := by
    refine (summable_doubleCurrentEvent G β J A B
      (fun m => ∃ u ∈ S, CurrentConnected G m x u)).congr fun pq => ?_
    dsimp only [w]
    by_cases h : 0 < X pq
    · simp [h, (hpos_iff pq).mp h]
    · have hn : ¬ ∃ u ∈ S, CurrentConnected G
          (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) x u :=
        fun hc => h ((hpos_iff pq).mpr hc)
      simp [h, hn]
  have hs1 : Summable fun pq => w pq * X pq :=
    summable_doubleCurrent_mul_real G β J A B
      (fun m => ((S.filter fun u => CurrentConnected G m x u).card : ℝ))
      ⟨(S.card : ℝ), fun m => by
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast Finset.card_filter_le S _⟩
  have hs2 : Summable fun pq => w pq * (X pq) ^ 2 :=
    summable_doubleCurrent_mul_real G β J A B
      (fun m => ((S.filter fun u => CurrentConnected G m x u).card : ℝ) ^ 2)
      ⟨(S.card : ℝ) ^ 2, fun m => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (Nat.cast_nonneg _)
          (by exact_mod_cast Finset.card_filter_le S _) 2⟩
  rw [hhit]
  exact tsum_paley_zygmund_mul hw hX hs0 hs1 hs2

/-- **100% Unconditional finite-graph hitting-probability lower bound (Paley–Zygmund + 2-vertex
hitting):**
for every finite ferromagnetic Ising graph `(V, G, β, J)` (`β ≥ 0, J ≥ 0`), any `S : Finset V`,
and any `x : V`:
`(B_S(x))² ≤ (Z^{∅, ∅}[S ∩ C(x) ≠ ∅] / Z(∅)²) ·`
`(2 · ∑ w, ⟨σ_x σ_w⟩ B_S(w) (∑ u ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_x⟩) +`
` ∑ w, ⟨σ_x σ_w⟩² (∑ u ∈ S, ∑ v ∈ S, ⟨σ_w σ_u⟩ ⟨σ_u σ_v⟩ ⟨σ_v σ_w⟩))`. -/
theorem sourceless_doubleCurrent_hit_prob_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (x : V) :
    (setBubble G β J S x) ^ 2 ≤
      (doubleCurrentSetHitSum G β J ∅ ∅ S x / (currentSum G β J ∅) ^ 2) *
        (2 * (∑ w : V, twoPt G β J x w * setBubble G β J S w *
              (∑ u ∈ S, twoPt G β J w u * twoPt G β J u x)) +
          ∑ w : V, (twoPt G β J x w) ^ 2 *
            (∑ u ∈ S, ∑ v ∈ S, twoPt G β J w u * twoPt G β J u v * twoPt G β J v w)) := by
  set Z0 := currentSum G β J ∅
  have hZ2pos : 0 < Z0 ^ 2 := sq_pos_of_pos (currentSum_empty_pos G β J)
  have hpz := doubleCurrent_inter_card_paley_zygmund G hβ hJ ∅ ∅ S x
  have hhit_nn : 0 ≤ doubleCurrentSetHitSum G β J ∅ ∅ S x / Z0 ^ 2 := by
    refine div_nonneg ?_ hZ2pos.le
    unfold doubleCurrentSetHitSum doubleCurrentEventSum
    refine tsum_nonneg fun pq => ?_
    refine mul_nonneg (mul_nonneg ?_ ?_) (by split_ifs <;> norm_num) <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  rw [← doubleCurrent_sourceless_expected_inter_card_eq_setBubble G β J S x]
  calc (doubleCurrentSetInterCardSum G β J ∅ ∅ S x / Z0 ^ 2) ^ 2
      = (doubleCurrentSetInterCardSum G β J ∅ ∅ S x) ^ 2 / (Z0 ^ 2 * Z0 ^ 2) := by ring
    _ ≤ (doubleCurrentSetHitSum G β J ∅ ∅ S x *
          doubleCurrentSetInterCardSqSum G β J ∅ ∅ S x) / (Z0 ^ 2 * Z0 ^ 2) :=
        div_le_div_of_nonneg_right hpz (mul_nonneg hZ2pos.le hZ2pos.le)
    _ = (doubleCurrentSetHitSum G β J ∅ ∅ S x / Z0 ^ 2) *
          (doubleCurrentSetInterCardSqSum G β J ∅ ∅ S x / Z0 ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (sourceless_doubleCurrent_inter_card_sq_le G hβ hJ S x) hhit_nn

end DoubleCurrentPaleyZygmund

end PaleyZygmund

/-! ## D. Multi-Scale Disjoint-Annulus Decomposition & 4D Critical Gaussian CLT -/

section MultiScaleADC

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- 4-current sum weighted by the intersection cardinality restricted to a subset (annulus) `A`:
`#(C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) ∩ A)`. -/
noncomputable def fourCurrentAnnulusIntersectCardSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      ((A.filter fun u : V =>
        CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
        CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card : ℝ)

open Classical in
/-- 4-current sum weighted by the annulus-intersection indicator
`1_{C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) ∩ A ≠ ∅}`. -/
noncomputable def fourCurrentAnnulusIntersectHitSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if ∃ u ∈ A,
          CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
        then 1 else 0)

private lemma fourCurrentWeight_nonneg_adc {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V)
    (q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) :
    0 ≤ fourCurrentWeight G β J A₁ B₁ A₂ B₂ q := by
  unfold fourCurrentWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

open Classical in
private lemma summable_fourCurrent_annulus_card (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        ((A.filter fun u : V =>
          CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card
            : ℝ)) := by
  classical
  refine Summable.of_norm
    (((summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).mul_right (A.card : ℝ)).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun q => ?_)
  rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact_mod_cast Finset.card_filter_le A _

/-- Each annulus hitting sum is bounded above by the annulus intersection-cardinality sum. -/
theorem fourCurrentAnnulusIntersectHitSum_le_cardSum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ ≤
      fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ := by
  classical
  unfold fourCurrentAnnulusIntersectHitSum fourCurrentAnnulusIntersectCardSum
  refine Summable.tsum_le_tsum (fun q => ?_)
    (summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)
    (summable_fourCurrent_annulus_card G β J A₁ B₁ A₂ B₂ A x₁ x₃)
  refine mul_le_mul_of_nonneg_left ?_ (fourCurrentWeight_nonneg_adc G hβ hJ A₁ B₁ A₂ B₂ q)
  split_ifs with h
  · rcases h with ⟨u, huA, h1, h2⟩
    have hpos : 1 ≤ (A.filter fun w : V =>
        CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ w ∧
        CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ w).card :=
      Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨huA, h1, h2⟩⟩
    exact_mod_cast hpos
  · exact Nat.cast_nonneg _

/-- **Exact multi-scale disjoint-annulus cardinality lower bound (unconditional finite-graph):**
for any finite family of pairwise disjoint vertex subsets (e.g., dyadic annuli) `{A_j}_{j ∈ I}`:
`∑ j ∈ I, fourCurrentAnnulusIntersectHitSum (A j) ≤`
`∑ j ∈ I, fourCurrentAnnulusIntersectCardSum (A j) ≤`
`fourCurrentIntersectionCardSum`. -/
theorem fourCurrentIntersectionCardSum_ge_sum_disjoint {ι : Type*}
    {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (A₁ B₁ A₂ B₂ : Finset V) (x₁ x₃ : V) (I : Finset ι) (A : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint A) :
    (∑ j ∈ I, fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ (A j) x₁ x₃) ≤
      (∑ j ∈ I, fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ (A j) x₁ x₃) ∧
    (∑ j ∈ I, fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ (A j) x₁ x₃) ≤
      fourCurrentIntersectionCardSum G β J A₁ B₁ A₂ B₂ x₁ x₃ := by
  classical
  constructor
  · exact Finset.sum_le_sum fun j _ =>
      fourCurrentAnnulusIntersectHitSum_le_cardSum G hβ hJ A₁ B₁ A₂ B₂ (A j) x₁ x₃
  · unfold fourCurrentAnnulusIntersectCardSum fourCurrentIntersectionCardSum
    rw [← Summable.tsum_finsetSum (fun j _ =>
      summable_fourCurrent_annulus_card G β J A₁ B₁ A₂ B₂ (A j) x₁ x₃)]
    have hsumm_tot : Summable (fun q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) =>
        fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
          (fourCurrentClusterIntersectionCard G
            (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₁ x₃ : ℝ)) := by
      simpa [fourCurrentClusterIntersectionCard] using
        summable_fourCurrent_annulus_card G β J A₁ B₁ A₂ B₂ Finset.univ x₁ x₃
    refine Summable.tsum_le_tsum (fun q => ?_)
      (summable_sum fun j _ =>
        summable_fourCurrent_annulus_card G β J A₁ B₁ A₂ B₂ (A j) x₁ x₃)
      hsumm_tot
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (fourCurrentWeight_nonneg_adc G hβ hJ A₁ B₁ A₂ B₂ q)
    set P : V → Prop := fun u =>
      CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
      CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
    have hdisj_f : (I : Set ι).PairwiseDisjoint (fun j => (A j).filter P) := by
      intro i hi j hj hij
      exact (hdisj hi hj hij).mono (Finset.filter_subset P (A i)) (Finset.filter_subset P (A j))
    have hnat : ∑ j ∈ I, ((A j).filter P).card ≤ (Finset.univ.filter P).card := by
      rw [← Finset.card_biUnion hdisj_f]
      refine Finset.card_le_card fun u hu => ?_
      rw [Finset.mem_biUnion] at hu
      rcases hu with ⟨j, _, hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp hj).2⟩
    simpa [fourCurrentClusterIntersectionCard, P, Nat.cast_sum] using
      (Nat.cast_le (α := ℝ)).mpr hnat

/-- **ADC multi-scale 4-point Ursell bound (100% unconditional finite-graph):**
if on pairwise disjoint annuli `{A_j}_{j ∈ I}` each scale satisfies the conditional annulus
intersection lower bound `δ_j · Z[C₁(x₁) ∩ C₂(x₃) ≠ ∅] ≤ Z[|C₁(x₁) ∩ C₂(x₃) ∩ A_j|]` with
`0 < ∑ j ∈ I, δ_j`, then:
`0 ≤ -U_4(x₁, x₂, x₃, x₄) ≤ (2 / ∑ j ∈ I, δ_j) · ∑ u, ⟨σ₁ σ_u⟩ ⟨σ₂ σ_u⟩ ⟨σ₃ σ_u⟩ ⟨σ₄ σ_u⟩`. -/
theorem adc_multiscale_ursell4_le {ι : Type*}
    {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x₁ x₂ x₃ x₄ : V) (I : Finset ι) (A : ι → Finset V)
    (hdisj : (I : Set ι).PairwiseDisjoint A) (δ : ι → ℝ)
    (hsum_pos : 0 < ∑ j ∈ I, δ j)
    (hscale : ∀ j ∈ I,
      δ j * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
        fourCurrentAnnulusIntersectCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
    0 ≤ -ursell4 G β J x₁ x₂ x₃ x₄ ∧
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤
      (2 / ∑ j ∈ I, δ j) * ∑ u : V, twoPt G β J x₁ u * twoPt G β J x₂ u *
        twoPt G β J x₃ u * twoPt G β J x₄ u := by
  refine adc_intersection_multiplicity_bound G hβ hJ x₁ x₂ x₃ x₄ hsum_pos ?_
  calc (∑ j ∈ I, δ j) *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃
      = ∑ j ∈ I, δ j *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j ∈ I, fourCurrentAnnulusIntersectCardSum G β J
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ :=
        Finset.sum_le_sum fun j hj => hscale j hj
    _ ≤ fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        (fourCurrentIntersectionCardSum_ge_sum_disjoint G hβ hJ
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ I A hdisj).2

/-- **ADC multi-scale block-spin 4th-cumulant bound (100% unconditional finite-graph):**
if every vertex quadruple `(x₁, x₂, x₃, x₄)` admits a pairwise-disjoint annulus family whose
scale-wise conditional intersection multiplicities sum to at least `M > 0`, then for every
nonnegative test weight `f : V → ℝ`:
`0 ≤ 3 ⟨S²⟩² - ⟨S⁴⟩ ≤ (2 / M) · ∑ u : V, (∑ x : V, f x · ⟨σ_x σ_u⟩)⁴`. -/
theorem adc_multiscale_block_cumulant_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : 0 < M)
    (hquad : ∀ x₁ x₂ x₃ x₄ : V,
      ∃ (K : ℕ) (A : Fin K → Finset V) (δ : Fin K → ℝ),
        (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
        M ≤ ∑ j : Fin K, δ j ∧
        ∀ j : Fin K,
          δ j * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
            fourCurrentAnnulusIntersectCardSum G β J
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
    0 ≤ 3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
          expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ∧
    3 * (expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 2)) ^ 2 -
        expectationObsJ G β J (fun s => (∑ x : V, f x * spin s x) ^ 4) ≤
      (2 / M) * ∑ u : V, (∑ x : V, f x * twoPt G β J x u) ^ 4 := by
  refine block_spin_fourth_cumulant_le_adc G hβ hJ hf hM ?_
  intro x₁ x₂ x₃ x₄
  rcases hquad x₁ x₂ x₃ x₄ with ⟨K, A, δ, hdisj, hMle, hscale⟩
  have hsum_pos : 0 < ∑ j : Fin K, δ j := lt_of_lt_of_le hM hMle
  have hnn : 0 ≤ fourCurrentClusterIntersectSum G β J
      (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
    unfold fourCurrentClusterIntersectSum
    exact tsum_nonneg fun q => mul_nonneg (fourCurrentWeight_nonneg_adc G hβ hJ _ _ _ _ q)
      (by split_ifs <;> norm_num)
  calc M * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃
      ≤ (∑ j : Fin K, δ j) *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        mul_le_mul_of_nonneg_right hMle hnn
    _ = ∑ j : Fin K, δ j *
          fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ j : Fin K, fourCurrentAnnulusIntersectCardSum G β J
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃ :=
        Finset.sum_le_sum fun j _ => hscale j
    _ ≤ fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ :=
        (fourCurrentIntersectionCardSum_ge_sum_disjoint G hβ hJ
          (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ Finset.univ A (by simpa using hdisj)).2

end MultiScaleADC

/-! ### Conditional 4D Scaling-Limit Gaussian CLT from Multi-Scale Intersection Multiplicity -/

section ScalingLimit4DCLT

open StatMech.Ising.Infrared _root_.StatMech.Lattice

/-- **General ADC multi-scale Gaussian CLT (with explicit `O(C_tree / M_n)` cumulant rate):**
for any sequence of finite ferromagnetic Ising graphs `(V_n, G_n, β_n)` whose total-spin second
moment diverges (`⟨M_n²⟩ → +∞`), whose normalized tree-graph ratio stays bounded by `C_tree`, and
whose quadruple-wise multi-scale disjoint-annulus intersection multiplicity sums diverge
(`M_n → +∞`), the normalized 4th cumulant vanishes at rate `≤ 2 C_tree / M_n → 0` and the rescaled
total spin converges in characteristic function to exact standard Gaussian `N(0, 1)`. -/
theorem adc_4d_gaussian_clt_of_multiscale_multiplicity
    (V : ℕ → Type*) [∀ n, Fintype (V n)] [∀ n, DecidableEq (V n)] [∀ n, Nonempty (V n)]
    (G : ∀ n, SimpleGraph (V n)) [∀ n, DecidableRel (G n).Adj]
    (β : ℕ → ℝ) (hβ : ∀ n, 0 ≤ β n)
    (hm2_atTop : Tendsto
      (fun n => isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2))
      atTop atTop)
    {C_tree : ℝ}
    (htree_ratio : ∀ᶠ n in atTop,
      let m2 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2)
      (∑ u : V n, (∑ x : V n, twoPt (G n) (β n) (unitEdgeCoupling (G n)) x u) ^ 4) / m2 ^ 2 ≤
        C_tree)
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ n in atTop, ∀ x₁ x₂ x₃ x₄ : V n,
      ∃ (K : ℕ) (A : Fin K → Finset (V n)) (δ : Fin K → ℝ),
        (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
        M n ≤ ∑ j : Fin K, δ j ∧
        ∀ j : Fin K,
          δ j * fourCurrentClusterIntersectSum (G n) (β n) (unitEdgeCoupling (G n))
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
            fourCurrentAnnulusIntersectCardSum (G n) (β n) (unitEdgeCoupling (G n))
              (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
    Tendsto
      (fun n : ℕ =>
        let m2 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2)
        let m4 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun n : ℕ =>
        let m2 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2)
        totalSpinCharFun (G n) (β n) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  have hcum_zero : Tendsto
      (fun n : ℕ =>
        let m2 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2)
        let m4 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) := by
    have hup : Tendsto (fun n => 2 * C_tree / M n) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hM_atTop
    have hMpos : ∀ᶠ n in atTop, 0 < M n :=
      (tendsto_atTop.mp hM_atTop 1).mono fun _ hn => by linarith
    have hm2pos : ∀ᶠ n in atTop,
        0 < isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2) :=
      (tendsto_atTop.mp hm2_atTop 1).mono fun _ hn => by linarith
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · filter_upwards [hMpos, hm2pos, hmult] with n hMn hm2n hmn
      have hblk := adc_multiscale_block_cumulant_le (G n) (hβ n)
        (fun e _ => unitEdgeCoupling_nonneg (G n) e) (f := fun _ => (1 : ℝ))
        (fun _ => zero_le_one) hMn hmn
      simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hblk
      exact div_nonneg hblk.1 (sq_nonneg _)
    · filter_upwards [hMpos, hm2pos, htree_ratio, hmult] with n hMn hm2n htr hmn
      dsimp only
      set m2 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 2)
      set m4 := isingExpectation (G n) (β n) 0 (fun s => (∑ x : V n, spin s x) ^ 4)
      have hblk := adc_multiscale_block_cumulant_le (G n) (hβ n)
        (fun e _ => unitEdgeCoupling_nonneg (G n) e) (f := fun _ => (1 : ℝ))
        (fun _ => zero_le_one) hMn hmn
      simp only [one_mul, ← isingExpectation_eq_expectationObsJ_unitEdge] at hblk
      calc (3 * m2 ^ 2 - m4) / m2 ^ 2
          ≤ ((2 / M n) * ∑ u : V n,
              (∑ x : V n, twoPt (G n) (β n) (unitEdgeCoupling (G n)) x u) ^ 4) / m2 ^ 2 :=
            div_le_div_of_nonneg_right hblk.2 (sq_nonneg _)
        _ = (2 / M n) * ((∑ u : V n,
              (∑ x : V n, twoPt (G n) (β n) (unitEdgeCoupling (G n)) x u) ^ 4) / m2 ^ 2) := by
            ring
        _ ≤ (2 / M n) * C_tree :=
            mul_le_mul_of_nonneg_left htr (div_nonneg (by norm_num) hMn.le)
        _ = 2 * C_tree / M n := by ring
  exact ⟨hcum_zero, fun t =>
    newman_leeYang_gaussian_clt_of_cumulant_tendsto_zero V G β hβ hm2_atTop hcum_zero t⟩

/-- **Concrete `d = 4` critical-box Gaussian CLT at exact `β = Ising.betaC 4` from multi-scale
intersection multiplicity and box-doubling regularity:**
combines:
* the **unconditional** `d = 4` IR ball bound
  `∑_{z ∈ B_R} G_{β_c(4)}(0, z) ≤ C_0 / β_c(4) · (2R+1)²`
  and unconditional `⟨M_{B_{2R}}²⟩ → +∞` (`CriticalBlockScaling`), which make the 4D normalized
  tree-graph ratio automatically `O(1)` under box-doubling regularity;
* with diverging multi-scale disjoint-annulus intersection multiplicity `M_R = ∑_j δ_{R, j} → +∞`
  (the exact ADC 2021 4D mechanism),
to conclude that the normalized 4th cumulant vanishes at rate `O(1 / M_R) → 0` and the rescaled
total spin on critical 4D boxes `B_{2 R}` at exact `β = Ising.betaC 4` converges in characteristic
function to exact standard Gaussian `N(0, 1)`. -/
theorem adc_4d_critical_box_gaussian_clt_of_multiscale_multiplicity
    {C_dbl : ℝ} (hCdbl : 0 < C_dbl)
    (hdbl : ∀ᶠ R : ℕ in atTop,
      ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z ≤
        C_dbl * ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z)
    (M : ℕ → ℝ) (hM_atTop : Tendsto M atTop atTop)
    (hmult : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        ∃ (K : ℕ) (A : Fin K → Finset {v // v ∈ boxFinset 4 (2 * R)}) (δ : Fin K → ℝ),
          (Set.univ : Set (Fin K)).PairwiseDisjoint A ∧
          M R ≤ ∑ j : Fin K, δ j ∧
          ∀ j : Fin K,
            δ j * fourCurrentClusterIntersectSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
              fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) (unitEdgeCoupling G)
                (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ (A j) x₁ x₃) :
    Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        let m4 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 4)
        (3 * m2 ^ 2 - m4) / m2 ^ 2)
      atTop (nhds 0) ∧
    ∀ t : ℝ, Tendsto
      (fun R : ℕ =>
        let G := graphS 4 (boxFinset 4 (2 * R))
        let m2 := isingExpectation G (Ising.betaC 4) 0
          (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
        totalSpinCharFun G (Ising.betaC 4) (t / Real.sqrt m2))
      atTop (nhds (Real.exp (-t ^ 2 / 2))) := by
  obtain ⟨C0, hC0pos, hball⟩ :=
    critical_ising_ball_susceptibility_le_dim_ge_three (d := 4) (by omega)
  have hβc_pos : 0 < Ising.betaC 4 := by
    rw [IsingFK.ising_betaC_eq_sup_betaC_of_two_le (by omega : 2 ≤ 4),
      isingFK_betaC_eq_tildeBetaCIsing (by omega : 2 ≤ 4)]
    exact tildeBetaCIsing_pos (by omega : 2 ≤ 4)
  have hne : ∀ R : ℕ, Nonempty {v // v ∈ boxFinset 4 (2 * R)} := fun R =>
    ⟨⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩⟩
  set C_tree : ℝ := 16 * C_dbl ^ 2 * (16 * C0 / Ising.betaC 4) ^ 2
  have hm2_atTop : Tendsto
      (fun R : ℕ => isingExpectation (graphS 4 (boxFinset 4 (2 * R))) (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2))
      atTop atTop := by
    have hden_pos : 0 < (2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4) := by
      have ht : 0 < Real.tanh (Ising.betaC 4) := by
        rw [Real.tanh_eq_sinh_div_cosh]
        exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
      positivity
    have hlin : Tendsto
        (fun R : ℕ => ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)))
        atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const hden_pos
    refine tendsto_atTop_mono (fun R => ?_) hlin
    have h1 : (1 : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := one_le_pow₀ (by linarith)
    have hge : ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) ≤
        ((2 * R + 1 : ℝ) ^ 4 * ((R : ℝ) + 1)) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) :=
      div_le_div_of_nonneg_right
        (by
          simpa only [one_mul] using
            mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ (R : ℝ) + 1))
        hden_pos.le
    exact hge.trans (critical_ising_box_secondMoment_ge (d := 4) (by omega) R)
  have htree_ratio : ∀ᶠ R : ℕ in atTop,
      let G := graphS 4 (boxFinset 4 (2 * R))
      let m2 := isingExpectation G (Ising.betaC 4) 0
        (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
      (∑ u : {v // v ∈ boxFinset 4 (2 * R)},
        (∑ x : {v // v ∈ boxFinset 4 (2 * R)},
          twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u) ^ 4) / m2 ^ 2 ≤ C_tree := by
    filter_upwards [hdbl] with R hR
    dsimp only
    let G := graphS 4 (boxFinset 4 (2 * R))
    set m2 := isingExpectation G (Ising.betaC 4) 0
      (fun s => (∑ x : {v // v ∈ boxFinset 4 (2 * R)}, spin s x) ^ 2)
    set α := ∑ z ∈ boxFinset 4 (4 * R), freePhysTwoPoint 4 (Ising.betaC 4) z
    set βR := ∑ z ∈ boxFinset 4 R, corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z
    have hβR_pos : 0 < βR := by
      have hge := critical_ising_ball_susceptibility_ge (d := 4) (by omega) R
      have hpos : 0 < ((R : ℝ) + 1) / ((2 * (4 : ℕ) : ℝ) * Real.tanh (Ising.betaC 4)) := by
        have ht : 0 < Real.tanh (Ising.betaC 4) := by
          rw [Real.tanh_eq_sinh_div_cosh]
          exact div_pos (Real.sinh_pos_iff.mpr hβc_pos) (Real.cosh_pos _)
        positivity
      exact lt_of_lt_of_le hpos hge.1
    have hm2_ge : ((2 * R + 1 : ℝ) ^ 4) * βR ≤ m2 := by
      have hm2_eq : m2 = ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
          ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
        freeBox_totalSpin_secondMoment_eq_sum_freeCorr 4 (boxFinset 4 (2 * R)) (Ising.betaC 4)
      rw [hm2_eq]
      have hsub : boxFinset 4 R ⊆ boxFinset 4 (2 * R) := boxFinset_mono (by omega)
      have hinner : ∀ a : {v // v ∈ boxFinset 4 (2 * R)}, a.1 ∈ boxFinset 4 R →
          βR ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
            freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b := by
        intro a ha
        have hbox : (boxFinset 4 R).image (fun z => z + a.1) ⊆ boxFinset 4 (2 * R) := by
          intro w hw
          rcases Finset.mem_image.mp hw with ⟨z, hz, rfl⟩
          exact add_mem_boxFinset_two_mul hz ha
        have htrans : ∀ (z : Site 4) (hz : z ∈ boxFinset 4 R),
            corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z ≤
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a
                ⟨z + a.1, hbox (Finset.mem_image_of_mem _ hz)⟩ := by
          intro z hz
          unfold corrOriginInner
          rw [dite_eq_left (origin_mem_boxFinset 4 R), dite_eq_left hz,
            ← freeCorr_translate (Ising.betaC 4) (boxFinset 4 R) a.1
              ⟨Percolation.origin 4, origin_mem_boxFinset 4 R⟩ ⟨z, hz⟩]
          have hsub_tr : (boxFinset 4 R).image (fun w => w + a.1) ⊆ boxFinset 4 (2 * R) := hbox
          have h1 := freeCorr_mono_subset hβc_pos.le hsub_tr
            ⟨Percolation.origin 4 + a.1, Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R)⟩
            ⟨z + a.1, Finset.mem_image_of_mem _ hz⟩
          have h0a : (⟨Percolation.origin 4 + a.1,
              hsub_tr (Finset.mem_image_of_mem _ (origin_mem_boxFinset 4 R))⟩ :
                {v // v ∈ boxFinset 4 (2 * R)}) = a := by
            apply Subtype.ext; ext i; simp [Percolation.origin]
          simpa only [h0a] using h1
        let f : {z // z ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
          fun z => ⟨z.1 + a.1, hbox (Finset.mem_image_of_mem _ z.2)⟩
        have hfinj : Function.Injective f := fun z₁ z₂ heq =>
          Subtype.ext (add_right_cancel
            (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq))
        calc βR = ∑ z : {z // z ∈ boxFinset 4 R},
                corrOriginInner 4 (Ising.betaC 4) (boxFinset 4 R) z.1 := by
              rw [Finset.sum_coe_sort (boxFinset 4 R)]
          _ ≤ ∑ z : {z // z ∈ boxFinset 4 R},
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a (f z) :=
              Finset.sum_le_sum fun z _ => htrans z.1 z.2
          _ = ∑ b ∈ Finset.univ.image f,
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
              (Finset.sum_image (f := fun b =>
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
                (fun x _ y _ hxy => hfinj hxy)).symm
          _ ≤ ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ =>
                freeCorr_nonneg 4 hβc_pos.le _ _ _
      let incl : {v // v ∈ boxFinset 4 R} → {v // v ∈ boxFinset 4 (2 * R)} :=
        fun a => ⟨a.1, hsub a.2⟩
      have hinj : Function.Injective incl := fun a₁ a₂ heq =>
        Subtype.ext (congrArg (Subtype.val : {v // v ∈ boxFinset 4 (2 * R)} → Site 4) heq)
      calc ((2 * R + 1 : ℝ) ^ 4) * βR
          = ((boxFinset 4 R).card : ℝ) * βR := by rw [boxFinset_card, Nat.cast_pow]; push_cast; rfl
        _ = ∑ _a : {v // v ∈ boxFinset 4 R}, βR := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ a : {v // v ∈ boxFinset 4 R},
              ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) (incl a) b :=
            Finset.sum_le_sum fun a _ => hinner (incl a) a.2
        _ = ∑ a ∈ Finset.univ.image incl,
              ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            (Finset.sum_image (f := fun a => ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b)
              (fun x _ y _ hxy => hinj hxy)).symm
        _ ≤ ∑ a : {v // v ∈ boxFinset 4 (2 * R)},
              ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
                freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) a b :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ =>
              Finset.sum_nonneg fun b _ => freeCorr_nonneg 4 hβc_pos.le _ _ _
    have hrow_le_α : ∀ u : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
          twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u ≤ α := by
      intro u
      dsimp only [G]
      simp_rw [twoPt_graphS_unitEdge_eq_freeCorr]
      have hsub : (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
          (fun x => u.1 - x.1) ⊆ boxFinset 4 (4 * R) := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨x, _, rfl⟩
        simpa [show 2 * (2 * R) = 4 * R by omega] using sub_mem_boxFinset_two_mul x.2 u.2
      have hphys_nn : ∀ z : Site 4, 0 ≤ freePhysTwoPoint 4 (Ising.betaC 4) z := by
        intro z
        let n : ℕ := Finset.univ.sup fun i : Fin 4 => (z i).natAbs
        have hzn : z ∈ boxFinset 4 n := by
          rw [mem_boxFinset]
          intro i
          exact Finset.le_sup (f := fun j : Fin 4 => (z j).natAbs) (Finset.mem_univ i)
        have hle := freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 n)
          ⟨Percolation.origin 4, origin_mem_boxFinset 4 n⟩ ⟨z, hzn⟩
        have hzsub : z - Percolation.origin 4 = z := by
          ext i; simp [Percolation.origin]
        rw [hzsub] at hle
        exact (freeCorr_nonneg 4 hβc_pos.le (boxFinset 4 n) _ _).trans hle
      calc ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
              freeCorr 4 (Ising.betaC 4) (boxFinset 4 (2 * R)) x u
          ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
              freePhysTwoPoint 4 (Ising.betaC 4) (u.1 - x.1) :=
            Finset.sum_le_sum fun x _ =>
              freeCorr_le_freePhysTwoPoint_sub hβc_pos.le (boxFinset 4 (2 * R)) x u
        _ = ∑ z ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).image
              (fun x => u.1 - x.1), freePhysTwoPoint 4 (Ising.betaC 4) z := by
            rw [Finset.sum_image (f := fun z => freePhysTwoPoint 4 (Ising.betaC 4) z)]
            intro x₁ _ x₂ _ heq
            exact Subtype.ext (sub_right_inj.mp heq)
        _ ≤ α := Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hphys_nn z
    have hα_nn : 0 ≤ α := by
      have h0 := hrow_le_α ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩
      have hnn : 0 ≤ ∑ x : {v // v ∈ boxFinset 4 (2 * R)},
          twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x
            ⟨Percolation.origin 4, origin_mem_boxFinset 4 (2 * R)⟩ :=
        Finset.sum_nonneg fun x _ => by
          dsimp only [G]; rw [twoPt_graphS_unitEdge_eq_freeCorr]
          exact freeCorr_nonneg 4 hβc_pos.le _ _ _
      exact hnn.trans h0
    have hα_ir : α ≤ (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by
      have h1 := hball (4 * R)
      push_cast at h1
      have h8R : (2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2 ≤ 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2) := by
        have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
        nlinarith
      calc α ≤ C0 / Ising.betaC 4 * ((2 * (4 * (R : ℝ)) + 1 : ℝ) ^ 2) := h1
        _ ≤ C0 / Ising.betaC 4 * (16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left h8R (by positivity)
        _ = (16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2) := by ring
    have hα4_le : α ^ 4 ≤ (C_dbl ^ 2 * βR ^ 2) *
        ((16 * C0 / Ising.betaC 4) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)) := by
      have hsq1 : α ^ 2 ≤ C_dbl ^ 2 * βR ^ 2 := by
        calc α ^ 2 ≤ (C_dbl * βR) ^ 2 := pow_le_pow_left₀ hα_nn hR 2
          _ = C_dbl ^ 2 * βR ^ 2 := mul_pow _ _ _
      have hsq2 : α ^ 2 ≤ (16 * C0 / Ising.betaC 4) ^ 2 * ((2 * R + 1 : ℝ) ^ 4) := by
        calc α ^ 2 ≤ ((16 * C0 / Ising.betaC 4) * ((2 * R + 1 : ℝ) ^ 2)) ^ 2 :=
              pow_le_pow_left₀ hα_nn hα_ir 2
          _ = (16 * C0 / Ising.betaC 4) ^ 2 * ((2 * R + 1 : ℝ) ^ 4) := by ring
      calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
        _ ≤ (C_dbl ^ 2 * βR ^ 2) *
              ((16 * C0 / Ising.betaC 4) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)) :=
            mul_le_mul hsq1 hsq2 (sq_nonneg α) (by positivity)
    have h4R : (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 4 ≤ 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 4) := by
      calc (2 * (2 * (R : ℝ)) + 1 : ℝ) ^ 4
          ≤ (2 * (2 * (R : ℝ) + 1 : ℝ)) ^ 4 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 4
        _ = 16 * ((2 * (R : ℝ) + 1 : ℝ) ^ 4) := by ring
    have hnum_le : ∑ u : {v // v ∈ boxFinset 4 (2 * R)},
          (∑ x : {v // v ∈ boxFinset 4 (2 * R)},
            twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u) ^ 4 ≤
        16 * ((2 * R + 1 : ℝ) ^ 4) * α ^ 4 := by
      calc ∑ u : {v // v ∈ boxFinset 4 (2 * R)},
              (∑ x : {v // v ∈ boxFinset 4 (2 * R)},
                twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u) ^ 4
          ≤ ∑ _u : {v // v ∈ boxFinset 4 (2 * R)}, α ^ 4 :=
            Finset.sum_le_sum fun u _ =>
              pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => by
                dsimp only [G]; rw [twoPt_graphS_unitEdge_eq_freeCorr]
                exact freeCorr_nonneg 4 hβc_pos.le _ _ _) (hrow_le_α u) 4
        _ = ((boxFinset 4 (2 * R)).card : ℝ) * α ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ 16 * ((2 * R + 1 : ℝ) ^ 4) * α ^ 4 := by
            rw [boxFinset_card, Nat.cast_pow]; push_cast
            exact mul_le_mul_of_nonneg_right h4R (pow_nonneg hα_nn 4)
    have hlow_pos : 0 < ((2 * R + 1 : ℝ) ^ 4) * βR := by positivity
    have hsq_ge : (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 ≤ m2 ^ 2 :=
      pow_le_pow_left₀ hlow_pos.le hm2_ge 2
    have hRne : (2 * R + 1 : ℝ) ≠ 0 := by positivity
    calc (∑ u : {v // v ∈ boxFinset 4 (2 * R)},
            (∑ x : {v // v ∈ boxFinset 4 (2 * R)},
              twoPt G (Ising.betaC 4) (unitEdgeCoupling G) x u) ^ 4) / m2 ^ 2
        ≤ (16 * ((2 * R + 1 : ℝ) ^ 4) * α ^ 4) / (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (sq_pos_of_pos hlow_pos) hsq_ge
      _ ≤ (16 * ((2 * R + 1 : ℝ) ^ 4) *
            ((C_dbl ^ 2 * βR ^ 2) *
              ((16 * C0 / Ising.betaC 4) ^ 2 * ((2 * R + 1 : ℝ) ^ 4)))) /
            (((2 * R + 1 : ℝ) ^ 4) * βR) ^ 2 := by
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          exact mul_le_mul_of_nonneg_left hα4_le (by positivity)
      _ = C_tree := by
          dsimp [C_tree]
          field_simp [hβR_pos.ne', hRne]
  exact adc_4d_gaussian_clt_of_multiscale_multiplicity
    (fun R => {v // v ∈ boxFinset 4 (2 * R)}) (fun R => graphS 4 (boxFinset 4 (2 * R)))
    (fun _ => Ising.betaC 4) (fun _ => hβc_pos.le)
    hm2_atTop htree_ratio M hM_atTop hmult

end ScalingLimit4DCLT

end Triviality
end Ising
end StatMech
