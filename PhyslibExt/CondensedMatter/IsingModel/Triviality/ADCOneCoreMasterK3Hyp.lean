/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue

/-!
# The one-core 4D master on any Core 2 constant (P35-C23-k3hyp-wire)

Plumbing only; no new mathematics. Here `G = freePhysTwoPoint 4 β_c(4)`. Reference:
Aizenman-Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising and φ⁴₄
models* (Ann. Math. 2021), §5-§6 and Appendix A.

#170's one-core master takes Core 2 only through `K2SlackDerivZeroNonneg`, which it turns into
`K3Perm6BoundHyp 1`. Its proof uses Core 2 only through `K3Perm6BoundHyp C₃` with `C₃ = 1`, and the
two moment bounds it calls (#163) accept any `C₃ ≥ 0`. This file states the master on any such
`C₃`, so that any proof of Core 2, whatever its constant, plugs into #170 directly.

## Main results

* `adc_4d_master_of_k3Hyp_oneSided_singleMix`: `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from
  `K3Perm6BoundHyp C₃` (any `C₃ ≥ 0`), `InfVol4T2ShellOneSided5 θ` (`θ → 0`) and
  `InfVol4SingleCurrentBoxMixingGood t2T t2Rhi t2Out t2Good1 ε` (`ε → 0`). The proof is #170's,
  with `C₂ = 2 (36 · 3⁴ C₃² C') + 2` in the hit deficit.
* `adc_4d_master_of_k3Perm6_oneSided_singleMix`: the same on #155's `K3Perm6Bound C₃` (the same
  body, `k3Perm6BoundHyp_iff_k3Perm6Bound`).
* `adc_4d_master_of_derivZero_oneSided_singleMix_viaK3`: #170's headline as the `C₃ = 1` corollary.
* `FourCurrClusterDom2`: a named Prop, the two-cluster four-current domination
  `Z(∅)² Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ Z^{xu,∅ ; uy,∅}[v, w ∈ C₁(u) ∪ C₂(u)]`, where the right side
  is the four-current sum with the double currents `n₁ + n₂` (sources `xu`, `∅`) and
  `n₃ + n₄` (sources `uy`, `∅`), and `Cᵢ(u)` is the cluster of `u` in the `i`-th double current.
* `fourCurrClusterUnion_le_perm6` (0 Props): the right side is at most `Z(∅)⁴ · perm6`. A union
  bound splits it into four product terms (`fourCurrent_tsum_and_eq_mul`); the two single-cluster
  terms are four trees (#156 `dce_k3_single_le`), the two crossed terms are the two middle trees
  (`k = 1` switching, `mp_dce_conn_source`).
* `k3Perm6Bound_one_of_fourCurrDom`: `FourCurrClusterDom2 → K3Perm6Bound 1`, and
  `adc_4d_master_of_fourCurrDom_oneSided_singleMix`, the master on it.

## Planner claims checked

* #170's derivZero headline follows from the polymorphic master at `C₃ = 1`, with
  `k3Perm6BoundHyp_one_of_edgeDel (k2SlackEdgeDelMono_of_derivZero hD)` (as #170 does inline).
* The packet's notation `Z^{xu,∅,uy,∅}[v, w ∈ C₁₃(u) ∪ C₂₄(u)]` is read with the double currents
  paired as (`xu`, `∅`) and (`uy`, `∅`). Read the other way (`n₁ + n₃` with sources `xu`, `uy`
  and `n₂ + n₄` sourceless) the Prop would hold trivially and would give no tree bound; the
  reduction (`k = 1` switching on `Z^{xu,∅}[u ↔ v]`) needs this pairing.
* `FourCurrClusterDom2` is not proved here.
-/

@[expose] public section

open Finset

namespace StatMech
namespace Ising
namespace Triviality

open Filter Topology
open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-- The critical free-boundary two-point function in `d = 4` (as in the master's file). -/
local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-! ## A. The master on any Core 2 constant -/

section Master

open Classical in
/-- **The one-core 4D master on any Core 2 constant (P35-C23-k3hyp-wire).**
`(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞`, resting on Core 2 as `K3Perm6BoundHyp C₃` for some
`C₃ ≥ 0` and, on the infinite-bubble branch, on #170's two named Props on tower 2: the one-sided
window Prop `InfVol4T2ShellOneSided5 θ` (`θ → 0`) and good-source single-current box mixing
`InfVol4SingleCurrentBoxMixingGood` on `[t2Rhi, t2Out]` with `Good₁ = t2Good1` (`ε → 0`).
#170's proof, with the constant `C₃` carried into the second moment. -/
theorem adc_4d_master_of_k3Hyp_oneSided_singleMix {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hk3 : K3Perm6BoundHyp C₃)
    {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4T2ShellOneSided5 θ)
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  -- the first moment from the one-sided Prop
  obtain ⟨c, hc, hlo⟩ := firstMomentLower5_on_of_oneSided
  obtain ⟨τ₁, hτ₁, hlo'⟩ := hlo hC₃ hk3
  have hlow := hlo' (T := t2T) (A := t2Win) (rlo := t2Rlo) (rhi := t2Rhi)
    (fun R j hj => t2_window_le_adL hj) t2_shell hS (hOS hS)
  -- the second moment (0-Prop off-cluster bound)
  obtain ⟨C', hC', hup⟩ := secondMomentUpper5_on_of_offCluster
  have hoff := offClusterUpperOn_of_box hC.le hIR (L := adL) (T := t2T) (A := t2Win)
    (rlo := t2Rlo) (rhi := t2Rhi) t2_offGeo hS (fun R _ => GoodHarnack4Box R)
  have hupp := hup hC₃ hk3 (fun R j hj => t2_window_le_adL hj) hS hoff
  -- the bad weight and the glue
  obtain ⟨Kb, hKb, hbad⟩ := blockBadWeight5_goodHarnack4Box
  obtain ⟨Kg, hKg, hglue⟩ := infVol4BlockGlue_of_scales adL t2T
    (fun _ j => mwBlock (t2Win j)) (fun _ j => t2Rlo j) (fun _ j => t2Rhi j)
    (fun R => t2J R / 2) (fun _ j _ => (t2_gaps j).1) (fun _ j _ => (t2_gaps j).2.1)
    (fun _ _ hj => two_pow_mul_le_t2Rlo (t2T_ge hj))
  -- the additive hit deficit
  set C₂ : ℝ := 2 * (36 * 3 ^ 4 * C₃ ^ 2 * C') + 2 * 1 with hC₂def
  have hC₂ : 0 < C₂ := by positivity
  set c₀ := min (c ^ 2 / C₂) 1 with hc₀def
  have hc₀ : 0 < c₀ := lt_min (by positivity) one_pos
  have hhit := evHitDeficitAdd_of_five (b := fun _ j => mwBlock (t2Win j))
    (rlo := fun _ j => t2Rlo j) (rhi := fun _ j => t2Rhi j)
    (fun _ j => lt_of_lt_of_le one_pos (one_le_mwBub hS _)) hc hC₂ hc₀.le
    (min_le_left _ _) hlow hupp
  set ηL : ℕ → ℝ := fun R => θ R / τ₁
  set ηU : ℕ → ℝ := offRate C t2T t2Win t2Rhi
  have hη : ∀ R, 0 ≤ ηL R + ηU R := fun R => add_nonneg (div_nonneg (hθ R) hτ₁.le)
    (Finset.sum_nonneg fun j _ => by unfold offClusterK; positivity)
  have hηt : Tendsto (fun R => ηL R + ηU R) atTop (𝓝 0) := by
    simpa using (hθt.div_const τ₁).add (tendsto_t2_offRate C)
  -- the clean outer mixing with the bad tree as additive error
  have hout := evOuterMixingCleanAdd_of_sumBoxMixingCleanAdd
    (ivWideShellEv_sumLocal (b := fun _ j => mwBlock (t2Win j)) (rlo := fun _ j => t2Rlo j)
      (ρin := fun _ j => t2Rhi j) (ρout := fun _ j => t2Out j) (fun R j _ => le_rfl)
      fun R j _ j' _ hjj' => t2Out_le_t2Rlo hjj')
    (sumBoxMixingCleanAdd_of_singleCurrentGood (L := adL) (rlo := fun _ j => t2Rlo j)
      (Good₁ := t2Good1) (Good := fun R _ => GoodHarnack4Box R) hε
      (fun _ _ _ _ _ _ _ hg => t2Good1_of_goodHarnack4Box hg) (hSM hS))
  -- the additive clean chain, `E₁ + E₂ = (c₀ + 2) Z(∅)⁴ · bad`
  obtain ⟨Mc, ε₀, K, hM, hMct, hε₀, hε₀t, hK, hKt, hcl⟩ :=
    exists_reRootedClusteringAddOn_of_blockEv_cleanAdd
      (S := fun R => (t2T R).biUnion fun j => mwBlock (t2Win j))
      (E := fun R n x₁ x₂ x₃ x₄ => (c₀ + 2) *
        (ivZ0 n ^ 4 * ivBadTree5 (fun R _ => GoodHarnack4Box R) R n x₁ x₂ x₃ x₄))
      (fun _ _ _ h => t2Out_le_t2Rlo h)
      (fun _ _ hj => Finset.subset_biUnion_of_mem (fun j => mwBlock (t2Win j)) hj)
      (fun _ => t2Block_disjoint _) tendsto_card_t2T hc₀ (min_le_right _ _)
      (fun R => mul_nonneg hc₀.le (hη R))
      (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (hε R)))
      (fun R => mul_nonneg hKg (by positivity))
      (by simpa using hηt.const_mul c₀) (by simpa using (hεt.const_mul 4).const_mul 2)
      (tendsto_glue_error tendsto_t2J_half)
      (fun R n x₁ x₂ x₃ x₄ => le_of_eq (by ring))
      (η' := fun R => Kb / (adL R : ℝ) ^ 3)
      (fun R => div_nonneg hKb.le (by positivity)) (tendsto_tc_badRate Kb) hhit hout hglue
  -- the summed tree bound (#157, unchanged, `c₀' = c₀ + 2`) and the summed Wick limit
  have hT := summedTree_of_clusteringAddOn (c₀ := c₀ + 2) (by linarith : (0 : ℝ) ≤ c₀ + 2) hM hε₀
    hK hcl hbad
  refine adc_4d_block_wick_of_summedTree adL
    (A := fun R => 2 * (ε₀ R + 1 / Mc R))
    (ζ := fun R => 2 * (c₀ + 2) * K R * (Kb / (adL R : ℝ) ^ 3))
    (fun R => mul_nonneg zero_le_two (add_nonneg (hε₀ R) (by have := hM R; positivity)))
    hT quarter_scale_rate ?_ ?_
  · have := (hε₀t.add hMct.inv_tendsto_atTop).const_mul 2
    simpa [one_div] using this
  · have := hKt.const_mul (2 * (c₀ + 2))
    simpa [mul_assoc] using this


open Classical in
/-- **The master on #155's `K3Perm6Bound C₃`** (the same body as `K3Perm6BoundHyp C₃`). -/
theorem adc_4d_master_of_k3Perm6_oneSided_singleMix {C₃ : ℝ} (hC₃ : 0 ≤ C₃)
    (hk3 : K3Perm6Bound C₃)
    {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4T2ShellOneSided5 θ)
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_master_of_k3Hyp_oneSided_singleMix hC₃
    ((k3Perm6BoundHyp_iff_k3Perm6Bound C₃).mpr hk3) hθ hθt hε hεt hOS hSM

open Classical in
/-- **#170's headline as the `C₃ = 1` corollary.** Same statement as
`adc_4d_master_of_derivZero_oneSided_singleMix`. -/
theorem adc_4d_master_of_derivZero_oneSided_singleMix_viaK3 (hD : K2SlackDerivZeroNonneg)
    {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4T2ShellOneSided5 θ)
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_master_of_k3Hyp_oneSided_singleMix zero_le_one
    (k3Perm6BoundHyp_one_of_edgeDel (k2SlackEdgeDelMono_of_derivZero hD)) hθ hθt hε hεt hOS hSM

end Master

/-! ## B. Core 2 from two-cluster four-current domination -/

section FourCurr

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The four-current sum `Z^{A₁,B₁ ; A₂,B₂}[v, w ∈ C₁(u) ∪ C₂(u)]`, where `C₁(u)` is the cluster
of `u` in the first double current `n₁ + n₂` (sources `A₁`, `B₁`) and `C₂(u)` in the second
`n₃ + n₄` (sources `A₂`, `B₂`). -/
noncomputable def fourCurrClusterUnionSum (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (u v w : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) u v ∨
            CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) u v) ∧
          (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) u w ∨
            CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) u w)
        then 1 else 0)

end FourCurr

open Classical in
/-- **Named Prop (P35-C23): two-cluster four-current domination.** On every finite ferromagnetic
graph, `Z(∅)² Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ Z^{xu,∅ ; uy,∅}[v, w ∈ C₁(u) ∪ C₂(u)]`: splitting the
double current with sources `xu`, `uy` into two independent ones with sources (`xu`, `∅`) and
(`uy`, `∅`) can only help `u` reach `v` and `w` through one of the two clusters. -/
def FourCurrClusterDom2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ x y u v w : W,
      currentSum H β J ∅ ^ 2 * doubleCurrentEventSum H β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected H m u v ∧ CurrentConnected H m u w) ≤
        fourCurrClusterUnionSum H β J (pairSrc x u) ∅ (pairSrc u y) ∅ u v w

section FourCurrBound

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The union bound for the two-cluster event: with `a, b` (`c, d`) the events `u ↔ v`, `u ↔ w`
in the first (second) double current,
`1[(a ∨ c) ∧ (b ∨ d)] ≤ 1[(a ∧ b) ∧ ⊤] + 1[⊤ ∧ (c ∧ d)] + 1[a ∧ d] + 1[b ∧ c]`. -/
lemma ind_union_four_le (a b c d : Prop) :
    (if (a ∨ c) ∧ (b ∨ d) then (1 : ℝ) else 0) ≤
      (if (a ∧ b) ∧ True then 1 else 0) + (if True ∧ (c ∧ d) then 1 else 0) +
        (if a ∧ d then 1 else 0) + (if b ∧ c then 1 else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;>
    norm_num [ha, hb, hc, hd]

open Classical in
/-- **The two-cluster four-current sum is at most the six trees (0 Props):**
`Z^{xu,∅ ; uy,∅}[v, w ∈ C₁(u) ∪ C₂(u)] ≤ Z(∅)⁴ · perm6`. Union bound over which cluster holds
`v` and which holds `w`; each piece factors (`fourCurrent_tsum_and_eq_mul`). Both in the first
cluster: `G(u,y) Z^{xu,∅}[k3]`, two trees (`dce_k3_single_le`); both in the second: two more;
`v` in one and `w` in the other: `k = 1` switching, the two middle trees. -/
theorem fourCurrClusterUnion_le_perm6 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) :
    fourCurrClusterUnionSum G β J (pairSrc x u) ∅ (pairSrc u y) ∅ u v w ≤
      currentSum G β J ∅ ^ 2 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w) := by
  set A := pairSrc x u
  set B := pairSrc u y
  -- the four product pieces
  have e1 := fourCurrent_tsum_and_eq_mul G hβ hJ A ∅ B ∅
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) (fun _ => True)
  have e2 := fourCurrent_tsum_and_eq_mul G hβ hJ A ∅ B ∅ (fun _ => True)
    (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w)
  have e3 := fourCurrent_tsum_and_eq_mul G hβ hJ A ∅ B ∅
    (fun m => CurrentConnected G m u v) (fun m => CurrentConnected G m u w)
  have e4 := fourCurrent_tsum_and_eq_mul G hβ hJ A ∅ B ∅
    (fun m => CurrentConnected G m u w) (fun m => CurrentConnected G m u v)
  -- the union bound, pointwise then summed
  have hle : fourCurrClusterUnionSum G β J A ∅ B ∅ u v w ≤
      doubleCurrentEventSum G β J A ∅
          (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) *
          doubleCurrentEventSum G β J B ∅ (fun _ => True) +
        doubleCurrentEventSum G β J A ∅ (fun _ => True) *
          doubleCurrentEventSum G β J B ∅
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) +
        doubleCurrentEventSum G β J A ∅ (fun m => CurrentConnected G m u v) *
          doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m u w) +
        doubleCurrentEventSum G β J A ∅ (fun m => CurrentConnected G m u w) *
          doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m u v) := by
    rw [← e1, ← e2, ← e3, ← e4, ← (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _).tsum_add
      (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _),
      ← ((summable_fourCurrent_mul_ind G β J A ∅ B ∅ _).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)).tsum_add
      (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _),
      ← (((summable_fourCurrent_mul_ind G β J A ∅ B ∅ _).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)).tsum_add
      (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)]
    unfold fourCurrClusterUnionSum
    refine (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _).tsum_le_tsum (fun q => ?_)
      ((((summable_fourCurrent_mul_ind G β J A ∅ B ∅ _).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _)).add
        (summable_fourCurrent_mul_ind G β J A ∅ B ∅ _))
    clear e1 e2 e3 e4
    have hw := fourCurrentWeight_nonneg_pz G hβ hJ A ∅ B ∅ q
    simp only [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hw
    exact ind_union_four_le _ _ _ _
  -- the four pieces
  have t := twoPt_nonneg_fm G hβ hJ
  have c := mp_twoPt_comm G β J
  have hZ := currentSum_empty_pos G β J
  have hB1 : doubleCurrentEventSum G β J B ∅ (fun _ => True) =
      currentSum G β J ∅ ^ 2 * twoPt G β J u y := k3_dce_true_one G β J u y
  have hA1 : doubleCurrentEventSum G β J A ∅ (fun _ => True) =
      currentSum G β J ∅ ^ 2 * twoPt G β J x u := k3_dce_true_one G β J x u
  have h1 := dce_k3_single_le G hβ hJ x u v w
  have h2 : doubleCurrentEventSum G β J B ∅
      (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J y v * twoPt G β J v w * twoPt G β J w u +
        twoPt G β J y w * twoPt G β J w v * twoPt G β J v u) := by
    have := dce_k3_single_le G hβ hJ y u v w
    rwa [pairSrc_comm y u] at this
  have hAv : doubleCurrentEventSum G β J A ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J u v * twoPt G β J v x) := by
    rw [show A = pairSrc u x from pairSrc_comm x u]; exact mp_dce_conn_source G β J u x v
  have hAw : doubleCurrentEventSum G β J A ∅ (fun m => CurrentConnected G m u w) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J u w * twoPt G β J w x) := by
    rw [show A = pairSrc u x from pairSrc_comm x u]; exact mp_dce_conn_source G β J u x w
  have hBv : doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J u v * twoPt G β J v y) :=
    mp_dce_conn_source G β J u y v
  have hBw : doubleCurrentEventSum G β J B ∅ (fun m => CurrentConnected G m u w) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J u w * twoPt G β J w y) :=
    mp_dce_conn_source G β J u y w
  rw [hB1, hA1, hAv, hAw, hBv, hBw] at hle
  have hZ2 : 0 ≤ currentSum G β J ∅ ^ 2 := sq_nonneg _
  have p1 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hZ2 (t u y))
  have p2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hZ2 (t x u))
  have key : currentSum G β J ∅ ^ 2 * (currentSum G β J ∅ ^ 2 * mpPerm6 G β J x y u v w) =
      currentSum G β J ∅ ^ 2 * (twoPt G β J x v * twoPt G β J v w * twoPt G β J w u +
          twoPt G β J x w * twoPt G β J w v * twoPt G β J v u) *
          (currentSum G β J ∅ ^ 2 * twoPt G β J u y) +
        currentSum G β J ∅ ^ 2 * twoPt G β J x u *
          (currentSum G β J ∅ ^ 2 * (twoPt G β J y v * twoPt G β J v w * twoPt G β J w u +
            twoPt G β J y w * twoPt G β J w v * twoPt G β J v u)) +
        currentSum G β J ∅ ^ 2 * (twoPt G β J u v * twoPt G β J v x) *
          (currentSum G β J ∅ ^ 2 * (twoPt G β J u w * twoPt G β J w y)) +
        currentSum G β J ∅ ^ 2 * (twoPt G β J u w * twoPt G β J w x) *
          (currentSum G β J ∅ ^ 2 * (twoPt G β J u v * twoPt G β J v y)) := by
    unfold mpPerm6
    rw [c y v, c y w, c v x, c w x, c w v, c w u, c v u]
    ring
  linarith [hle, p1, p2, key]

open Classical in
/-- **Core 2 from four-current domination:** `FourCurrClusterDom2 → K3Perm6Bound 1`.
Divide `Z(∅)² Z^{xu,uy}[k3] ≤ Z(∅)⁴ perm6` (`fourCurrClusterUnion_le_perm6`) by `Z(∅)² > 0`. -/
theorem k3Perm6Bound_one_of_fourCurrDom (hD : FourCurrClusterDom2) : K3Perm6Bound 1 := by
  intro W _ _ H _ β J hβ hJ x y u v w
  have h := (hD W H β J hβ hJ x y u v w).trans (fourCurrClusterUnion_le_perm6 H hβ hJ x y u v w)
  have hZ : 0 < currentSum H β J ∅ ^ 2 := pow_pos (currentSum_empty_pos H β J) 2
  rw [one_mul]
  exact le_of_mul_le_mul_left h hZ

open Classical in
/-- **The master on four-current domination:** `(3 m₂² - m₄)/m₂² → 0` and `m₂ → ∞` from
`FourCurrClusterDom2` and #170's two tower-2 Props. -/
theorem adc_4d_master_of_fourCurrDom_oneSided_singleMix (hD : FourCurrClusterDom2)
    {θ ε : ℕ → ℝ} (hθ : ∀ R, 0 ≤ θ R) (hθt : Tendsto θ atTop (𝓝 0))
    (hε : ∀ R, 0 ≤ ε R) (hεt : Tendsto ε atTop (𝓝 0))
    (hOS : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4T2ShellOneSided5 θ)
    (hSM : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  exact adc_4d_master_of_k3Perm6_oneSided_singleMix zero_le_one
    (k3Perm6Bound_one_of_fourCurrDom hD) hθ hθt hε hεt hOS hSM

end FourCurrBound

end Triviality
end Ising
end StatMech
