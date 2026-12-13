/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergePiecesClosure

/-!
# Single-current two crossings and pair cover failure (P35-C19c)

Wave 31 packet P35-C19c, on #153 (`ADCBallMergePiecesClosure`). #153 reduced
`InfVol4BallMergePieces` to mixing plus two global failure Props:
`InfVol4SingleTwoCrossings` (`θ₁`) and `InfVol4PairCoverFailure` (`θ₂`). This file does three
things.

## A. Two sources `(x₁, x₂)`

`inPairW2`, `ivPairW2`, `ivBallW2`, `ivBallInter2` and `ivBallFail2` repeat #153's exterior split
for the current pair with sources `({x₁, u}, {x₂, u})`. The Props `InfVol4BallMergePieces2`,
`InfVol4BallInterMixing2`, `InfVol4BallFailureSum2` and `InfVol4PairCoverFailure2` take both
sources far from `u` and bound against `Z^{x₁u}[1] Z^{x₂u}[1]`; at `x₁ = x₂` they are #152/#153's
forms (`ballMergePieces_of_pieces2`, `pairCoverFailure_of_two`).

* `ballMergePieces2_of_mixing_failureSum`: the Markov split over the exterior pairs.
* `ivBallFailSum2_eq` (0 Props, exact):
  `Σ_a w(a) fail_a = Z^{x₁u}[2C] Z^{x₂u}[1] + Z^{x₁u}[1] Z^{x₂u}[2C] + Z^{x₁u,x₂u}[¬Cov]`.
* `ballFailureSum2_of_single_cover`: `θ = 2θ₁ + θ₂` from #153's one-source `θ₁` Prop.

## B. `θ₁`: conditioning on the cluster of `u` (0 Props)

`curCluster G m u` is the cluster `C_u(m)`, and `OutEdge C` the edges with no end in `C`.

* `wInt_singleW_cluster_le`: when the sources lie in `C_u`, the weight factorizes as
  `w_A(a + b) = w_∅(a) w_A(b)` over the edges off and on the cluster. An event that is decided off
  the cluster by a functional `F` with `Z^∅_{OutEdge C}[F] ≤ γ Z^∅_{OutEdge C}[1]` for every `C`
  then has `Z^A[E] ≤ γ Z^A[1]`.
* `wInt_curOn_eq_restrJ`: the outer sourceless weight is the full weight with couplings `restrJ`.
* `wInt_singleW_empty_conn_le` (one sourceless current under two, `dce_empty_conn_ws`), then
  `twoPt_restrJ_le` (Griffiths II): `Z^∅_{Q}[∃ (a, b) ∈ S, a ↔ b] ≤ (Σ_S ⟨σ_a σ_b⟩²) Z^∅_{Q}[1]`.
* `twoCross_cluster_or_off`: two disjoint buffer crossings are both in `C_u`
  (`ClusterTwoBufferCrossings`) or one starts off it (`OffClusterBufferCrossing`).
* `ivOffClusterCrossing_le` (0 Props, box, `β_c(4)`): under `Box4IR C`, for `1 ≤ ρin` and
  `ρin + 1 < ρout`, `Z^{xu}[OffClusterBufferCrossing] ≤ offClusterK C ρin ρout · Z^{xu}[1]`, with
  `offClusterK = (216 ρin³)(216 (ρout-1)³)(C / (ρout-1-ρin)²)²`, uniformly in `n` and `x`.

## C. The `θ₁` reduction and the headline

* Named Prop `InfVol4ClusterTwoCrossings` (`θ'`): two crossings, not joined in the buffer, both
  starting in `C_u`.
* `singleTwoCrossings_of_cluster`: `InfVol4SingleTwoCrossings` with `θ₁ = θ' + κ` for any `κ`
  above `offClusterK`.
* `offClusterK_pow4_le`, `singleTwoCrossings_of_cluster_pow4`: at `r_{i+1} = r_i⁴ + 1`,
  `r_i ≥ 2`, the off-cluster part is `≤ 746496 C² / r_i` with the constant of #25 (unconditional).
* `adc_4d_block_wick_two_branch_summed5_of_cluster`: #153's block-summed two-branch theorem with
  `InfVol4SingleTwoCrossings` replaced by `InfVol4ClusterTwoCrossings` plus the proved bound.

## Brute force before Lean (`num/rc.c`, handoff folder)

Polar graphs (centre `u`, `RM` rings of `L` angles), `x` on the outer ring, single current exact
by a zeta transform over supports (`|Z - Z_direct| / Z ≤ 4.7e-11` relative), pairs by Monte Carlo
(`3·10⁶` samples). Over 20 configurations: the split `θ₁ ≤ P(off) + P(in)` and
`P(off) ≤ Σ_S G²` held on every row (largest ratio `P(off) / Σ_S G² = 0.04943`), and a planted
wrong event was caught (`viol=0.114`). The in-cluster part dominates `θ₁` at moderate and large
`β`: at `L=3 RM=4 rin=2 rout=4 beta=0.90`, `theta1=0.018367  P(i)=0.0011167  P(ii)=0.017257`.
For pairs on the same graph, `theta2=0.0001653  P(c-i, misses C)=3.667e-06
P(c-ii, in C)=0.0001617`; with width-1 buffers `θ₂ = 0` on every sample. Small graphs say nothing
about `β_c(4)` asymptotics; `L = 4, RM = 4` (32 edges) exceeded the enumerator.

## What is not proved

* `InfVol4ClusterTwoCrossings`: two crossings inside `C_u`, the dominant part numerically.
* `θ₂` (`InfVol4PairCoverFailure`): untouched beyond the two-source form. The off-cluster half
  (c-i) should yield to the same conditioning on `C_u(n₁ + n₂)` for the pair weight, which is not
  written; the in-cluster half (c-ii) dominates numerically.
-/

@[expose] public section

open Filter Finset Topology
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Two far sources: the exterior split, the Markov choice and the global failure form -/

section TwoSource

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Interior pair weight with the sources `(∂a₁ ∆ A, ∂a₂ ∆ B)` left by the exterior pair `a`. -/
noncomputable def inPairW2 (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    ℝ :=
  pairW G β J (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
    (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ B) (b.1.1, b.2.1)

/-- With equal sources the two-source interior weight is #142's `inPairW`. -/
lemma inPairW2_self (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V) :
    inPairW2 G β J Q A A = inPairW G β J Q A := rfl

/-- **Pair weight split, two sources:** `w_{A,B}(a + b) = w(a₁) w(a₂) · w_{B₁,B₂}(b)`. -/
lemma pairW_pairSplit_symm2 (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    pairW G β J A B ((pairSplit G Q).symm (a, b)) = extW G β J Q a * inPairW2 G β J Q A B a b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rw [pairSplit_symm_apply, pairW_eq_prodW]
  unfold prodW extW inPairW2
  rw [pairW_eq_prodW]
  unfold prodW
  rw [singleW_add_of_disjoint G β J A _ _ (curOn_disjoint G a₁ b₁),
    singleW_add_of_disjoint G β J B _ _ (curOn_disjoint G a₂ b₂)]
  ring

lemma summable_inPairW2 (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) : Summable (inPairW2 G β J Q A B a) := by
  have hi : Function.Injective fun b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) =>
      ((b.1.1, b.2.1) : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) := by
    intro b b' h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  exact (summable_pairW G β J _ _).comp_injective hi

lemma inPairW2_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A B : Finset V)
    (a : CurOn G Q × CurOn G Q) (b) : 0 ≤ inPairW2 G β J Q A B a b :=
  pairW_nonneg G hβ hJ _ _ _

/-- **Exact exterior sum of an interior functional, two sources.** If `g` is bounded, then
`Σ_a w(a₁) w(a₂) Z_a[b ↦ g(a + b)] = Z^{A,B}[g]`, and the sum converges. -/
theorem tsum_extW_mul_inPair2_fun_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (A B : Finset V)
    {g : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ} {C : ℝ} (hg : ∀ p, |g p| ≤ C) :
    (Summable fun a => extW G β J Q a * wInt (inPairW2 G β J Q A B a)
        (fun b => g ((pairSplit G Q).symm (a, b)))) ∧
    ∑' a, extW G β J Q a * wInt (inPairW2 G β J Q A B a)
        (fun b => g ((pairSplit G Q).symm (a, b))) = wInt (pairW G β J A B) g := by
  have hw := summable_pairW G β J A B
  have hw0 := pairW_nonneg G hβ hJ A B
  have hs : Summable fun p => pairW G β J A B p * g p := summable_mul_of_abs_le hw hw0 hg
  have hW : Summable ((fun p => pairW G β J A B p * g p) ∘ (pairSplit G Q).symm) :=
    ((pairSplit G Q).symm.summable_iff (f := fun p => pairW G β J A B p * g p)).2 hs
  have hfib : ∀ a, (∑' b, ((fun p => pairW G β J A B p * g p) ∘ (pairSplit G Q).symm) (a, b)) =
      extW G β J Q a * wInt (inPairW2 G β J Q A B a)
        (fun b => g ((pairSplit G Q).symm (a, b))) := by
    intro a
    simp_rw [Function.comp_apply, pairW_pairSplit_symm2]
    unfold wInt
    rw [← tsum_mul_left]
    exact tsum_congr fun b => by ring
  refine ⟨hW.prod.congr hfib, ?_⟩
  have h1 : wInt (pairW G β J A B) g = ∑' p, pairW G β J A B p * g p := rfl
  rw [h1, ← (pairSplit G Q).symm.tsum_eq (fun p => pairW G β J A B p * g p),
    show (∑' c, (fun p => pairW G β J A B p * g p) ((pairSplit G Q).symm c)) =
      ∑' c, ((fun p => pairW G β J A B p * g p) ∘ (pairSplit G Q).symm) c from rfl,
    hW.tsum_prod' fun a => hW.prod_factor a]
  exact tsum_congr fun a => (hfib a).symm

end TwoSource

section TwoSourceBox

/-- The two-source pair weight `Z^{x₁u, x₂u}` of `B_n` at `β_c(4)`. -/
noncomputable abbrev ivPairW2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) :
    (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) × (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) →
      ℝ :=
  pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    (pairSrc x₁ u) (pairSrc x₂ u)

/-- The two-source interior pair weight of `B(u, ρ)` left by the exterior pair `a`. -/
noncomputable abbrev ivBallW2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ)
    (a : IvExtPair n u ρ) :=
  inPairW2 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (fun e => ¬ ivInnerEdge n u ρ e)
    (pairSrc x₁ u) (pairSrc x₂ u) a

lemma ivBallW2_self (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    ivBallW2 n x x u ρ = ivBallW n x u ρ := rfl

/-- `Z^{x₁u, x₂u}[1] = Z^{x₁u}[1] Z^{x₂u}[1]`. -/
lemma wInt_ivPairW2_one (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) :
    wInt (ivPairW2 n x₁ x₂ u) (fun _ => 1) =
      wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have h1 := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u)
  have h2 := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u)
  have := wInt_prodW_mul h1 h2 (singleW_nonneg G hβ hJ _) (singleW_nonneg G hβ hJ _)
    (f := fun _ => (1 : ℝ)) (g := fun _ => (1 : ℝ)) (C := 1) (D := 1) (fun _ => by norm_num)
    (fun _ => by norm_num)
  simp only [mul_one] at this
  exact this

lemma ivBallW2_unit (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ)
    (a : IvExtPair n u ρ) {f : _ → ℝ} (hf0 : ∀ b, 0 ≤ f b) (hf1 : ∀ b, f b ≤ 1) :
    0 ≤ wInt (ivBallW2 n x₁ x₂ u ρ a) f ∧
      wInt (ivBallW2 n x₁ x₂ u ρ a) f ≤ wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  exact wInt_le_one_of_unit
    (summable_inPairW2 G (Ising.betaC 4) (unitEdgeCoupling G) (fun e => ¬ ivInnerEdge n u ρ e)
      (pairSrc x₁ u) (pairSrc x₂ u) a)
    (inPairW2_nonneg G betaC_four_pos.le hJ _ _ _ a) hf0 hf1

open Classical in
/-- The two-source interior intersection weight `Z_a[BufCrossInter]` of `[ρin, ρout)`. -/
noncomputable def ivBallInter2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) : ℝ :=
  wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b =>
    if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 1 else 0)

open Classical in
/-- The two-source interior failure weight `Z_a[¬One₁] + Z_a[¬One₂] + Z_a[¬Cov]`. -/
noncomputable def ivBallFail2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) : ℝ :=
  wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b =>
      if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 then 1 else 0) +
    wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b =>
      if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.2.1 then 1 else 0) +
    wInt (ivBallW2 n x₁ x₂ u ρout a) (fun b =>
      if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
        (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 0 else 1)

lemma ivBallFail2_self (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    ivBallFail2 n x x u ρin ρout = ivBallFail n x u ρin ρout := rfl

lemma ivBallInter2_self (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    ivBallInter2 n x x u ρin ρout = ivBallInter n x u ρin ρout := rfl

open Classical in
/-- `0 ≤ fail_a ≤ 3 Z_a[1]` (two sources). -/
lemma ivBallFail2_bounds (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ)
    (a : IvExtPair n u ρout) :
    0 ≤ ivBallFail2 n x₁ x₂ u ρin ρout a ∧
      ivBallFail2 n x₁ x₂ u ρin ρout a ≤
        3 * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1) := by
  have h1 := ivBallW2_unit n x₁ x₂ u ρout a (f := fun b =>
    if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have h2 := ivBallW2_unit n x₁ x₂ u ρout a (f := fun b =>
    if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.2.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have h3 := ivBallW2_unit n x₁ x₂ u ρout a (f := fun b =>
    if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
      (fun e => ¬ ivInnerEdge n u ρout e) b.1.1 b.2.1 then 0 else 1)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  unfold ivBallFail2
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- `Σ_a w(a) Z_a[1]` converges (two sources); the weights are nonnegative. -/
lemma ivExtBall2_basics (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    (Summable fun a => ivExtW n u ρ a * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1)) ∧
      (∀ a, 0 ≤ ivExtW n u ρ a) ∧ (∀ a, 0 ≤ wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1)) ∧
      ∑' a, ivExtW n u ρ a * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) =
        wInt (ivPairW2 n x₁ x₂ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hX := extW_nonneg G betaC_four_pos.le hJ (fun e => ¬ ivInnerEdge n u ρ e)
  have hS : ∀ a, 0 ≤ wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) := fun a =>
    (ivBallW2_unit n x₁ x₂ u ρ a (f := fun _ => 1) (fun _ => zero_le_one) fun _ => le_rfl).1
  have heq := tsum_extW_mul_inPair2_fun_eq G betaC_four_pos.le hJ
    (fun e => ¬ ivInnerEdge n u ρ e) (pairSrc x₁ u) (pairSrc x₂ u) (g := fun _ => 1) (C := 1)
    (fun _ => by norm_num)
  exact ⟨heq.1, hX, hS, heq.2⟩

/-- `Σ_a w(a) fail_a` converges (two sources). -/
lemma summable_ivExt_fail2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    Summable fun a => ivExtW n u ρout a * ivBallFail2 n x₁ x₂ u ρin ρout a := by
  obtain ⟨hs, hX, -, -⟩ := ivExtBall2_basics n x₁ x₂ u ρout
  refine Summable.of_nonneg_of_le
    (fun a => mul_nonneg (hX a) (ivBallFail2_bounds n x₁ x₂ u ρin ρout a).1) (fun a => ?_)
    (hs.mul_left 3)
  have := (ivBallFail2_bounds n x₁ x₂ u ρin ρout a).2
  calc ivExtW n u ρout a * ivBallFail2 n x₁ x₂ u ρin ρout a
      ≤ ivExtW n u ρout a * (3 * wInt (ivBallW2 n x₁ x₂ u ρout a) (fun _ => 1)) :=
        mul_le_mul_of_nonneg_left this (hX a)
    _ = _ := by ring

open Classical in
/-- **Named Prop (P35-C19c): the good-exterior ball merge by pieces, two far sources.** #152's
`InfVol4BallMergePieces` with the interior pair weight of `Z^{x₁u, x₂u}` (`x₁, x₂` both at
distance `≥ ρout` from `u`) and the bad weight measured against `Z^{x₁u}[1] Z^{x₂u}[1]`. At
`x₁ = x₂` it is #152's Prop (`ballMergePieces_of_pieces2`). -/
def InfVol4BallMergePieces2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ) (δ ε₁ ε₂ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, GoodExt a →
          (c₁ * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
              ivBallInter2 n x₁ x₂ u (r R j i) (r R j (i + 1)) a +
              ε₁ R i * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ivBallFail2 n x₁ x₂ u (r R j i) (r R j (i + 1)) a ≤
            ε₂ R i * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
          δ R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **At `x₁ = x₂` the two-source pieces are #152's pieces (0 Props).** -/
theorem ballMergePieces_of_pieces2 {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {δ ε₁ ε₂ : ℕ → ℕ → ℝ}
    (h : InfVol4BallMergePieces2 T ρout M r c₁ δ ε₁ ε₂) :
    InfVol4BallMergePieces T ρout M r c₁ δ ε₁ ε₂ := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux i hi
  obtain ⟨GoodExt, hG, hB⟩ := hn j hj u x x hux hux i hi
  refine ⟨GoodExt, fun a ha => ⟨(hG a ha).1, ?_⟩, ?_⟩
  · have := (hG a ha).2
    rw [ivBallFail2_self] at this
    exact this
  · rw [← sq] at hB
    exact hB

open Classical in
/-- **Named Prop (P35-C19c): per-exterior intersection, two far sources.** -/
def InfVol4BallInterMixing2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ) (ε₁ δm : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∃ MixGood : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, MixGood a →
          c₁ * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
            ivBallInter2 n x₁ x₂ u (r R j i) (r R j (i + 1)) a +
              ε₁ R i * wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if MixGood a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1) ≤
          δm R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **Named Prop (P35-C19c): the summed failure weight, two far sources.** -/
def InfVol4BallFailureSum2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      ∑' a, ivExtW n u (r R j (i + 1)) a * ivBallFail2 n x₁ x₂ u (r R j i) (r R j (i + 1)) a ≤
        θ R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **The Markov choice of the good exteriors, two sources (0 Props).** `GoodExt a := MixGood a ∧
fail_a ≤ τ Z_a` gives the two-source pieces with `ε₂ = τ` and `δ = δ_mix + θ / τ`. -/
theorem ballMergePieces2_of_mixing_failureSum {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θ τ : ℕ → ℕ → ℝ}
    (hτ : ∀ R i, 0 < τ R i) (hmix : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm)
    (hfail : InfVol4BallFailureSum2 T ρout M r θ) :
    InfVol4BallMergePieces2 T ρout M r c₁ (fun R i => δm R i + θ R i / τ R i) ε₁ τ := by
  filter_upwards [hmix, hfail] with R hmR hfR
  filter_upwards [hmR, hfR] with n hmn hfn j hj u x₁ x₂ h₁ h₂ i hi
  set ρ := r R j (i + 1)
  set ρi := r R j i
  obtain ⟨MixGood, hMG, hMB⟩ := hmn j hj u x₁ x₂ h₁ h₂ i hi
  have hF := hfn j hj u x₁ x₂ h₁ h₂ i hi
  refine ⟨fun a => MixGood a ∧
    ivBallFail2 n x₁ x₂ u ρi ρ a ≤ τ R i * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1),
    fun a ha => ⟨hMG a ha.1, ha.2⟩, ?_⟩
  obtain ⟨hs, hX, hS, -⟩ := ivExtBall2_basics n x₁ x₂ u ρ
  set Z := wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)
  have hmk := tsum_markov_bad_le hX hS (fun a => (ivBallFail2_bounds n x₁ x₂ u ρi ρ a).1)
    (summable_ivExt_fail2 n x₁ x₂ u ρi ρ) (hτ R i)
  have hbnd : ∀ (P : IvExtPair n u ρ → Prop) [DecidablePred P],
      Summable fun a => ivExtW n u ρ a * (if P a then 0 else 1) *
        wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) := fun P _ =>
    Summable.of_nonneg_of_le
      (fun a => mul_nonneg (mul_nonneg (hX a) (by split_ifs <;> norm_num)) (hS a))
      (fun a => by
        have h01 : (if P a then (0 : ℝ) else 1) ≤ 1 := by split_ifs <;> norm_num
        calc ivExtW n u ρ a * (if P a then 0 else 1) * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1)
            ≤ ivExtW n u ρ a * 1 * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h01 (hX a)) (hS a)
          _ = _ := by ring) hs
  have hpt : ∀ a, ivExtW n u ρ a * (if MixGood a ∧
        ivBallFail2 n x₁ x₂ u ρi ρ a ≤ τ R i * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1)
          then 0 else 1) * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) ≤
      ivExtW n u ρ a * (if MixGood a then 0 else 1) *
          wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) +
        ivExtW n u ρ a * (if ivBallFail2 n x₁ x₂ u ρi ρ a ≤
          τ R i * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) then 0 else 1) *
          wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1) := by
    intro a
    have h := ite_and_bad_le (MixGood a)
      (ivBallFail2 n x₁ x₂ u ρi ρ a ≤ τ R i * wInt (ivBallW2 n x₁ x₂ u ρ a) (fun _ => 1))
    have hXS := mul_nonneg (hX a) (hS a)
    nlinarith
  have hsum := Summable.tsum_le_tsum hpt (hbnd _) ((hbnd _).add (hbnd _))
  rw [(hbnd _).tsum_add (hbnd _)] at hsum
  have hθ : (∑' a, ivExtW n u ρ a * ivBallFail2 n x₁ x₂ u ρi ρ a) / τ R i ≤
      θ R i / τ R i * Z := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hF (hτ R i).le
  have hfin := hsum.trans ((add_le_add hMB (hmk.trans hθ)).trans
    (le_of_eq (show δm R i * Z + θ R i / τ R i * Z = (δm R i + θ R i / τ R i) * Z by ring)))
  convert hfin using 1
  exact tsum_congr fun a => by congr

open Classical in
/-- **Named Prop (P35-C19c): pair cover failure, two far sources.** Under `Z^{x₁u, x₂u}`, the
weight of "some buffer crossing cluster of `n₁ + n₂` misses every crossing cluster of `n₁` and of
`n₂`" is `≤ θ₂ Z^{x₁u}[1] Z^{x₂u}[1]`. -/
def InfVol4PairCoverFailure2 (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ₂ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 → ∀ i < M R,
      wInt (ivPairW2 n x₁ x₂ u) (fun p =>
          if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) p.1 p.2 then 0 else 1) ≤
        θ₂ R i * (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1))

open Classical in
/-- **At `x₁ = x₂` the two-source cover Prop is #153's (0 Props).** -/
theorem pairCoverFailure_of_two {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {θ₂ : ℕ → ℕ → ℝ} (h : InfVol4PairCoverFailure2 T ρout M r θ₂) :
    InfVol4PairCoverFailure T ρout M r θ₂ := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux i hi
  have := hn j hj u x x hux hux i hi
  rw [← sq] at this
  exact this

open Classical in
/-- **Exact global form of the failure sum, two sources (0 Props).**
`Σ_a w(a) fail_a = Z^{x₁u}[two crossings] Z^{x₂u}[1] + Z^{x₁u}[1] Z^{x₂u}[two crossings]
  + Z^{x₁u,x₂u}[¬Cov]`. -/
theorem ivBallFailSum2_eq (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (ρin ρout : ℕ) :
    ∑' a, ivExtW n u ρout a * ivBallFail2 n x₁ x₂ u ρin ρout a =
      wInt (ivSingleW n x₁ u) (fun m =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
            (fun e => ¬ ivInnerEdge n u ρout e) m then 1 else 0) *
          wInt (ivSingleW n x₂ u) (fun _ => 1) +
        wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun m =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
            (fun e => ¬ ivInnerEdge n u ρout e) m then 1 else 0) +
        wInt (ivPairW2 n x₁ x₂ u) (fun p =>
          if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
            (fun e => ¬ ivInnerEdge n u ρout e) p.1 p.2 then 0 else 1) := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set Q : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u ρout e
  set Pin := ivInnerEdge n u ρin
  set A := pairSrc x₁ u
  set B := pairSrc x₂ u
  have hbuf : ∀ e, ¬ Pin e ∧ ¬ Q e → ¬ Q e := fun e h => h.2
  have hT1 : ∀ a b, TwoDisjointBufferCrossings G Pin Q ((pairSplit G Q).symm (a, b)).1 ↔
      TwoDisjointBufferCrossings G Pin Q b.1.1 :=
    fun a b => twoCross_congr G hbuf (restrictCur_split_fst G Q a b)
  have hT2 : ∀ a b, TwoDisjointBufferCrossings G Pin Q ((pairSplit G Q).symm (a, b)).2 ↔
      TwoDisjointBufferCrossings G Pin Q b.2.1 :=
    fun a b => twoCross_congr G hbuf (restrictCur_split_snd G Q a b)
  have hCv : ∀ a b, BufCrossCover G Pin Q ((pairSplit G Q).symm (a, b)).1
      ((pairSplit G Q).symm (a, b)).2 ↔ BufCrossCover G Pin Q b.1.1 b.2.1 := by
    intro a b
    refine bufCrossCover_congr G (restrictCur_congr_of_sub G hbuf (restrictCur_split_fst G Q a b))
      (restrictCur_congr_of_sub G hbuf (restrictCur_split_snd G Q a b)) ?_
    exact restrictCur_congr_of_sub G hbuf (restrictCur_pairSumE_split_in G Q a b)
  have hu : ∀ (P : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) [DecidablePred P],
      ∀ p, |(if P p then (1 : ℝ) else 0)| ≤ 1 := fun P _ p => by split_ifs <;> norm_num
  have hu' : ∀ (P : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) [DecidablePred P],
      ∀ p, |(if P p then (0 : ℝ) else 1)| ≤ 1 := fun P _ p => by split_ifs <;> norm_num
  have e1 := (tsum_extW_mul_inPair2_fun_eq G hβ hJ Q A B
    (g := fun p => if TwoDisjointBufferCrossings G Pin Q p.1 then 1 else 0) (hu _)).2
  have e2 := (tsum_extW_mul_inPair2_fun_eq G hβ hJ Q A B
    (g := fun p => if TwoDisjointBufferCrossings G Pin Q p.2 then 1 else 0) (hu _)).2
  have e3 := (tsum_extW_mul_inPair2_fun_eq G hβ hJ Q A B
    (g := fun p => if BufCrossCover G Pin Q p.1 p.2 then 0 else 1) (hu' _)).2
  simp only [hT1, hT2, hCv] at e1 e2 e3
  have hsA := summable_singleW G (Ising.betaC 4) J A
  have hsB := summable_singleW G (Ising.betaC 4) J B
  have h0A := singleW_nonneg G hβ hJ A
  have h0B := singleW_nonneg G hβ hJ B
  have f1 : wInt (pairW G (Ising.betaC 4) J A B)
      (fun p => if TwoDisjointBufferCrossings G Pin Q p.1 then 1 else 0) =
      wInt (ivSingleW n x₁ u) (fun m => if TwoDisjointBufferCrossings G Pin Q m then 1 else 0) *
        wInt (ivSingleW n x₂ u) (fun _ => 1) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hsA hsB h0A h0B
      (f := fun m => if TwoDisjointBufferCrossings G Pin Q m then (1 : ℝ) else 0)
      (g := fun _ => (1 : ℝ)) (C := 1) (D := 1) (fun m => by split_ifs <;> norm_num)
      (fun _ => by norm_num)
    simpa using this
  have f2 : wInt (pairW G (Ising.betaC 4) J A B)
      (fun p => if TwoDisjointBufferCrossings G Pin Q p.2 then 1 else 0) =
      wInt (ivSingleW n x₁ u) (fun _ => 1) *
        wInt (ivSingleW n x₂ u)
          (fun m => if TwoDisjointBufferCrossings G Pin Q m then 1 else 0) := by
    rw [pairW_eq_prodW]
    have := wInt_prodW_mul hsA hsB h0A h0B (f := fun _ => (1 : ℝ))
      (g := fun m => if TwoDisjointBufferCrossings G Pin Q m then (1 : ℝ) else 0)
      (C := 1) (D := 1) (fun _ => by norm_num) (fun m => by split_ifs <;> norm_num)
    simpa using this
  obtain ⟨hsb, hX, -, -⟩ := ivExtBall2_basics n x₁ x₂ u ρout
  have hsum : ∀ (f : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) → ℝ),
      (∀ b, 0 ≤ f b) → (∀ b, f b ≤ 1) →
      Summable fun a => ivExtW n u ρout a * wInt (ivBallW2 n x₁ x₂ u ρout a) f := by
    intro f hf0 hf1
    refine Summable.of_nonneg_of_le
      (fun a => mul_nonneg (hX a) (ivBallW2_unit n x₁ x₂ u ρout a hf0 hf1).1) (fun a => ?_) hsb
    exact mul_le_mul_of_nonneg_left (ivBallW2_unit n x₁ x₂ u ρout a hf0 hf1).2 (hX a)
  have s1 := hsum (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have s2 := hsum (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have s3 := hsum (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1)
    (fun b => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)
  have hsplit : ∑' a, ivExtW n u ρout a * ivBallFail2 n x₁ x₂ u ρin ρout a =
      (∑' a, ivExtW n u ρout a * wInt (ivBallW2 n x₁ x₂ u ρout a)
          (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)) +
        (∑' a, ivExtW n u ρout a * wInt (ivBallW2 n x₁ x₂ u ρout a)
          (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)) +
        ∑' a, ivExtW n u ρout a * wInt (ivBallW2 n x₁ x₂ u ρout a)
          (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1) := by
    rw [← s1.tsum_add s2, ← (s1.add s2).tsum_add s3]
    refine tsum_congr fun a => ?_
    unfold ivBallFail2
    ring
  rw [hsplit]
  change (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW2 G (Ising.betaC 4) J Q A B a)
      (fun b => if TwoDisjointBufferCrossings G Pin Q b.1.1 then 1 else 0)) +
    (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW2 G (Ising.betaC 4) J Q A B a)
      (fun b => if TwoDisjointBufferCrossings G Pin Q b.2.1 then 1 else 0)) +
    (∑' a, extW G (Ising.betaC 4) J Q a * wInt (inPairW2 G (Ising.betaC 4) J Q A B a)
      (fun b => if BufCrossCover G Pin Q b.1.1 b.2.1 then 0 else 1)) = _
  rw [e1, e2, e3, f1, f2]

open Classical in
/-- **The global Props give the two-source summed failure bound (0 Props)**, `θ = 2θ₁ + θ₂`.
`InfVol4SingleTwoCrossings` is #153's single-current Prop, applied once to each source. -/
theorem ballFailureSum2_of_single_cover {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {θ₁ θ₂ : ℕ → ℕ → ℝ}
    (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁)
    (h₂ : InfVol4PairCoverFailure2 T ρout M r θ₂) :
    InfVol4BallFailureSum2 T ρout M r fun R i => 2 * θ₁ R i + θ₂ R i := by
  filter_upwards [h₁, h₂] with R h₁R h₂R
  filter_upwards [h₁R, h₂R] with n h₁n h₂n j hj u x₁ x₂ hx₁ hx₂ i hi
  rw [ivBallFailSum2_eq]
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ0 : ∀ x : {v // v ∈ boxFinset 4 n}, 0 ≤ wInt (ivSingleW n x u) (fun _ => 1) :=
    fun x => tsum_nonneg fun m =>
      mul_nonneg (singleW_nonneg G betaC_four_pos.le hJ (pairSrc x u) m) zero_le_one
  have a1 := mul_le_mul_of_nonneg_right (h₁n j hj u x₁ hx₁ i hi) (hZ0 x₂)
  have a2 := mul_le_mul_of_nonneg_left (h₁n j hj u x₂ hx₂ i hi) (hZ0 x₁)
  have a3 := h₂n j hj u x₁ x₂ hx₁ hx₂ i hi
  nlinarith

open Classical in
/-- **Two-source ball merge pieces from mixing and the global Props (P35-C19c, 0 Props beyond
the three inputs).** `ε₂ = τ` and `δ = δ_mix + (2θ₁ + θ₂) / τ`. -/
theorem ballMergePieces2_of_mixing_single_cover {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {ε₁ δm θ₁ θ₂ τ : ℕ → ℕ → ℝ}
    (hτ : ∀ R i, 0 < τ R i) (hmix : InfVol4BallInterMixing2 T ρout M r c₁ ε₁ δm)
    (h₁ : InfVol4SingleTwoCrossings T ρout M r θ₁)
    (h₂ : InfVol4PairCoverFailure2 T ρout M r θ₂) :
    InfVol4BallMergePieces2 T ρout M r c₁
      (fun R i => δm R i + (2 * θ₁ R i + θ₂ R i) / τ R i) ε₁ τ :=
  ballMergePieces2_of_mixing_failureSum hτ hmix (ballFailureSum2_of_single_cover h₁ h₂)

end TwoSourceBox

/-! ## B. Conditioning a single current on the cluster of `u` (any finite graph) -/

section ClusterCond

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The cluster `C_u(m) = {v : u ↔ v in m}`. -/
noncomputable def curCluster (m : ↥G.edgeFinset → ℕ) (u : V) : Finset V :=
  univ.filter fun v => CurrentConnected G (ofEdgeFun G m) u v

omit [DecidableRel G.Adj] in
/-- Edges with no endpoint in `C`. -/
def OutEdge (C : Finset V) (e : Sym2 V) : Prop := ∀ v ∈ e, v ∉ C

lemma mem_curCluster {m : ↥G.edgeFinset → ℕ} {u v : V} :
    v ∈ curCluster G m u ↔ CurrentConnected G (ofEdgeFun G m) u v := by
  classical
  simp [curCluster]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma not_outEdge_of_mem {C : Finset V} {v w : V} (hv : v ∈ C) : ¬ OutEdge C s(v, w) :=
  fun h => h v (Sym2.mem_mk_left v w) hv

/-- A current of `CurOn (OutEdge C)` vanishes on every edge with an endpoint in `C`. -/
lemma ofEdgeFun_out_eq_zero {C : Finset V} (a : CurOn G (OutEdge C)) {v w : V} (hv : v ∈ C) :
    ofEdgeFun G a.1 s(v, w) = 0 := by
  unfold ofEdgeFun
  split_ifs with h
  · exact a.2 ⟨_, h⟩ (not_outEdge_of_mem hv)
  · rfl

/-- A current of `CurOn (¬ OutEdge C)` vanishes on every edge with no endpoint in `C`. -/
lemma ofEdgeFun_in_eq_zero {C : Finset V} (b : CurOn G (fun e => ¬ OutEdge C e)) {e : Sym2 V}
    (he : OutEdge C e) : ofEdgeFun G b.1 e = 0 := by
  unfold ofEdgeFun
  split_ifs with h
  · exact b.2 ⟨_, h⟩ (not_not.2 he)
  · rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Walking inside a closed set.** If every step of `k` out of a vertex of `S` is a step of `k'`
landing in `S`, then everything `k`-connected to `u ∈ S` is `k'`-connected to `u` and lies in
`S`. -/
lemma reach_of_closed {k k' : Current V} {S : Set V} {u : V} (hu : u ∈ S)
    (hcl : ∀ v w, v ∈ S → G.Adj v w → 1 ≤ k s(v, w) → 1 ≤ k' s(v, w) ∧ w ∈ S) {v : V}
    (h : CurrentConnected G k u v) : CurrentConnected G k' u v ∧ v ∈ S := by
  obtain ⟨p⟩ := h
  suffices H : ∀ (s t : V) (q : (currentSubgraph G k).Walk s t), s ∈ S →
      CurrentConnected G k' u s → CurrentConnected G k' u t ∧ t ∈ S from
    H u v p hu (CurrentConnected.refl G k' u)
  intro s t q
  induction q with
  | nil => exact fun hs hc => ⟨hc, hs⟩
  | @cons a b c hab q ih =>
    intro ha hc
    obtain ⟨h1, h2⟩ := hcl a b ha hab.1 hab.2
    have hab' : (currentSubgraph G k').Adj a b := ⟨hab.1, h1⟩
    exact ih h2 (SimpleGraph.Reachable.trans hc hab'.reachable)

lemma ofEdgeFun_curSplit_symm {Q : Sym2 V → Prop} (a : CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e)) :
    ofEdgeFun G ((curSplit G Q).symm (a, b)) =
      fun e => ofEdgeFun G a.1 e + ofEdgeFun G b.1 e := by
  rw [ofEdgeFun_add]
  rfl

/-- **The cluster is read off the inner part.** For `a` off `C` and `b` touching `C`:
`C_u(a + b) = C ↔ C_u(b) = C`. -/
lemma curCluster_split_iff {C : Finset V} {u : V} (a : CurOn G (OutEdge C))
    (b : CurOn G (fun e => ¬ OutEdge C e)) :
    curCluster G ((curSplit G (OutEdge C)).symm (a, b)) u = C ↔ curCluster G b.1 u = C := by
  set m := (curSplit G (OutEdge C)).symm (a, b)
  have hsum : ∀ e, ofEdgeFun G m e = ofEdgeFun G a.1 e + ofEdgeFun G b.1 e := fun e => by
    rw [ofEdgeFun_curSplit_symm]
  have hle : ∀ e, ofEdgeFun G b.1 e ≤ ofEdgeFun G m e := fun e => by rw [hsum]; omega
  -- a step of `m` out of `C` is a step of `b`
  have hstep : ∀ s t, s ∈ C → 1 ≤ ofEdgeFun G m s(s, t) → 1 ≤ ofEdgeFun G b.1 s(s, t) :=
    fun s t hs h1 => by
      have ha0 := ofEdgeFun_out_eq_zero G a (w := t) hs
      rw [hsum] at h1
      omega
  have hu_of : ∀ (k : ↥G.edgeFinset → ℕ), curCluster G k u = C → u ∈ (C : Set V) := fun k hk => by
    rw [← hk, Finset.mem_coe]
    exact (mem_curCluster G).2 (CurrentConnected.refl G _ u)
  constructor
  · intro hC
    have hcl : ∀ s t, s ∈ (C : Set V) → G.Adj s t → 1 ≤ ofEdgeFun G m s(s, t) →
        1 ≤ ofEdgeFun G b.1 s(s, t) ∧ t ∈ (C : Set V) := by
      intro s t hs hst h1
      refine ⟨hstep s t hs h1, ?_⟩
      have hs' : s ∈ curCluster G m u := by rw [hC]; exact hs
      rw [Finset.mem_coe, ← hC, mem_curCluster]
      exact SimpleGraph.Reachable.trans ((mem_curCluster G).1 hs')
        (SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hst, h1⟩)
    ext v
    constructor
    · intro hv
      rw [← hC, mem_curCluster]
      exact currentConnected_mono G hle ((mem_curCluster G).1 hv)
    · intro hv
      have hv' : v ∈ curCluster G m u := by rw [hC]; exact hv
      exact (mem_curCluster G).2 (reach_of_closed G (hu_of m hC) hcl ((mem_curCluster G).1 hv')).1
  · intro hC
    have hcl : ∀ s t, s ∈ (C : Set V) → G.Adj s t → 1 ≤ ofEdgeFun G m s(s, t) →
        1 ≤ ofEdgeFun G b.1 s(s, t) ∧ t ∈ (C : Set V) := by
      intro s t hs hst h1
      have hb := hstep s t hs h1
      refine ⟨hb, ?_⟩
      have hs' : s ∈ curCluster G b.1 u := by rw [hC]; exact hs
      rw [Finset.mem_coe, ← hC, mem_curCluster]
      exact SimpleGraph.Reachable.trans ((mem_curCluster G).1 hs')
        (SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hst, hb⟩)
    ext v
    constructor
    · intro hv
      exact (reach_of_closed G (hu_of b.1 hC) hcl ((mem_curCluster G).1 hv)).2
    · intro hv
      rw [← hC] at hv
      exact (mem_curCluster G).2 (currentConnected_mono G hle ((mem_curCluster G).1 hv))


/-- A current of `CurOn (OutEdge C)` vanishes on every edge through a vertex of `C`. -/
lemma ofEdgeFun_out_eq_zero_of_mem {C : Finset V} (a : CurOn G (OutEdge C)) {v : V} {e : Sym2 V}
    (hve : v ∈ e) (hv : v ∈ C) : ofEdgeFun G a.1 e = 0 := by
  unfold ofEdgeFun
  split_ifs with h
  · exact a.2 ⟨_, h⟩ fun hO => hO v hve hv
  · rfl

/-- `∂a` avoids `C` for `a` off `C`. -/
lemma not_mem_sources_out {C : Finset V} (a : CurOn G (OutEdge C)) {v : V} (hv : v ∈ C) :
    v ∉ Sharpness.sources G (ofEdgeFun G a.1) := by
  rw [Sharpness.mem_sources]
  have h0 : Sharpness.incidentFlux G (ofEdgeFun G a.1) v = 0 := by
    unfold Sharpness.incidentFlux
    refine Finset.sum_eq_zero fun e he => ?_
    exact ofEdgeFun_out_eq_zero_of_mem G a (Finset.mem_filter.1 he).2 hv
  rw [h0]
  exact Nat.not_odd_zero

/-- `∂b ⊆ C` for `b` touching `C` with `C_u(b) = C`. -/
lemma mem_of_mem_sources_in {C : Finset V} {u : V} (b : CurOn G (fun e => ¬ OutEdge C e))
    (hb : curCluster G b.1 u = C) {v : V} (hv : v ∈ Sharpness.sources G (ofEdgeFun G b.1)) :
    v ∈ C := by
  by_contra hvC
  rw [Sharpness.mem_sources] at hv
  have h0 : Sharpness.incidentFlux G (ofEdgeFun G b.1) v = 0 := by
    unfold Sharpness.incidentFlux
    refine Finset.sum_eq_zero fun e he => ?_
    obtain ⟨heG, hve⟩ := Finset.mem_filter.1 he
    by_cases hO : OutEdge C e
    · exact ofEdgeFun_in_eq_zero G b hO
    · by_contra hne
      have hpos : 1 ≤ ofEdgeFun G b.1 e := Nat.one_le_iff_ne_zero.2 hne
      simp only [OutEdge, not_forall, not_not] at hO
      obtain ⟨w, hwe, hwC⟩ := hO
      have hvw : v ≠ w := fun h => hvC (h ▸ hwC)
      have he' : e = s(w, v) := by
        rw [Sym2.mem_iff_exists] at hwe
        obtain ⟨z, hz⟩ := hwe
        rw [hz] at hve ⊢
        rcases Sym2.mem_iff.1 hve with h | h
        · exact absurd h hvw
        · rw [h]
      rw [he'] at heG hpos
      have hadj : G.Adj w v := SimpleGraph.mem_edgeFinset.1 heG
      have hw : w ∈ curCluster G b.1 u := by rw [hb]; exact hwC
      have : v ∈ curCluster G b.1 u := (mem_curCluster G).2
        (SimpleGraph.Reachable.trans ((mem_curCluster G).1 hw)
          (SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hadj, hpos⟩))
      rw [hb] at this
      exact hvC this
  rw [h0] at hv
  exact Nat.not_odd_zero hv

/-- **Single-current weight split along a cluster.** If `C_u(b) = C` and the sources `A` of an
`A`-current always lie in the cluster of `u`, then `w_A(a + b) = w_∅(a) w_A(b)`. -/
lemma singleW_split_cluster (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) {C : Finset V} {u : V}
    (a : CurOn G (OutEdge C)) (b : CurOn G (fun e => ¬ OutEdge C e))
    (hb : curCluster G b.1 u = C)
    (hA : ∀ m, Sharpness.sources G (ofEdgeFun G m) = A → A ⊆ curCluster G m u) :
    singleW G β J A ((curSplit G (OutEdge C)).symm (a, b)) =
      singleW G β J ∅ a.1 * singleW G β J A b.1 := by
  have hm : (curSplit G (OutEdge C)).symm (a, b) = fun e => a.1 e + b.1 e := rfl
  have hcl : curCluster G ((curSplit G (OutEdge C)).symm (a, b)) u = C :=
    (curCluster_split_iff G a b).2 hb
  rw [hm] at hcl ⊢
  rw [singleW_add_of_disjoint G β J A a.1 b.1 (curOn_disjoint G a b)]
  by_cases ha : Sharpness.sources G (ofEdgeFun G a.1) = ∅
  · unfold singleW
    rw [ha, show (∅ : Finset V) ∆ A = A by simp, ite_eq_left rfl]
  · have hR : singleW G β J ∅ a.1 = 0 := by unfold singleW; rw [ite_eq_right ha]
    rw [hR, zero_mul]
    unfold singleW
    rw [ite_eq_right]
    · ring
    intro hsb
    have hsrc : Sharpness.sources G (ofEdgeFun G fun e => a.1 e + b.1 e) = A := by
      rw [sources_ofEdgeFun_add_symmDiff, hsb, symmDiff_symmDiff_cancel_left]
    have hAC : A ⊆ C := hcl ▸ hA _ hsrc
    obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.2 ha
    have hvC : v ∉ C := fun h => not_mem_sources_out G a h hv
    have hvA : v ∉ A := fun h => hvC (hAC h)
    have hvb : v ∈ Sharpness.sources G (ofEdgeFun G b.1) := by
      rw [hsb, Finset.mem_symmDiff]
      exact Or.inl ⟨hv, hvA⟩
    exact hvC (mem_of_mem_sources_in G b hb hvb)

omit [DecidableEq V] in
/-- The outer part of a split current is its outer piece. -/
lemma restrictCur_curSplit_out {C : Finset V} [DecidablePred (OutEdge C)]
    (a : CurOn G (OutEdge C)) (b : CurOn G (fun e => ¬ OutEdge C e)) :
    restrictCur G (OutEdge C) ((curSplit G (OutEdge C)).symm (a, b)) = a.1 := by
  funext e
  have hm : (curSplit G (OutEdge C)).symm (a, b) = fun e => a.1 e + b.1 e := rfl
  rw [hm]
  unfold restrictCur
  dsimp only
  split_ifs with h
  · rw [b.2 e (not_not.2 h), add_zero]
  · rw [a.2 e h]

/-- `wInt` of a finite sum of bounded functionals. -/
lemma wInt_finset_sum {Ω ι : Type*} {w : Ω → ℝ} (s : Finset ι) (f : ι → Ω → ℝ)
    (h : ∀ i ∈ s, Summable fun ω => w ω * f i ω) :
    wInt w (fun ω => ∑ i ∈ s, f i ω) = ∑ i ∈ s, wInt w (f i) := by
  unfold wInt
  simp_rw [Finset.mul_sum]
  exact Summable.tsum_finsetSum h

open Classical in
/-- **Factorisation on a fixed cluster.** For a fixed `C` and any event `P` of the outer current:
`Z^A[C_u = C, P(m|_{out C})] = Z^∅_{out C}[P] · Z^A_{in C}[C_u = C]`. -/
lemma wInt_singleW_cluster_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (u : V)
    (hA : ∀ m, Sharpness.sources G (ofEdgeFun G m) = A → A ⊆ curCluster G m u)
    (C : Finset V) (P : (↥G.edgeFinset → ℕ) → Prop) :
    wInt (singleW G β J A) (fun m =>
        if curCluster G m u = C ∧ P (restrictCur G (OutEdge C) m) then 1 else 0) =
      wInt (fun a : CurOn G (OutEdge C) => singleW G β J ∅ a.1)
          (fun a => if P a.1 then 1 else 0) *
        wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) => singleW G β J A b.1)
          (fun b => if curCluster G b.1 u = C then 1 else 0) := by
  have hs1 : Summable fun a : CurOn G (OutEdge C) => singleW G β J ∅ a.1 :=
    (summable_singleW G β J ∅).comp_injective Subtype.val_injective
  have hs2 : Summable fun b : CurOn G (fun e => ¬ OutEdge C e) => singleW G β J A b.1 :=
    (summable_singleW G β J A).comp_injective Subtype.val_injective
  rw [← wInt_prodW_mul hs1 hs2 (fun a => singleW_nonneg G hβ hJ ∅ a.1)
    (fun b => singleW_nonneg G hβ hJ A b.1) (C := 1) (D := 1)
    (fun a => by split_ifs <;> norm_num) (fun b => by split_ifs <;> norm_num)]
  unfold wInt
  rw [← (curSplit G (OutEdge C)).symm.tsum_eq]
  refine tsum_congr fun p => ?_
  obtain ⟨a, b⟩ := p
  unfold prodW
  dsimp only
  rw [restrictCur_curSplit_out G a b]
  by_cases hb : curCluster G b.1 u = C
  · rw [singleW_split_cluster G β J A a b hb hA, ite_eq_left hb]
    have hcl := (curCluster_split_iff G a b).2 hb
    by_cases hP : P a.1
    · rw [ite_eq_left ⟨hcl, hP⟩, ite_eq_left hP]; ring
    · rw [ite_eq_right fun h => hP h.2, ite_eq_right hP]; ring
  · have hcl : ¬ curCluster G ((curSplit G (OutEdge C)).symm (a, b)) u = C :=
      fun h => hb ((curCluster_split_iff G a b).1 h)
    rw [ite_eq_right fun h => hcl h.1, ite_eq_right hb]
    ring

open Classical in
/-- **Cluster conditioning for a single current (0 Props, any finite graph).** If an event `E`
forces an outer event `F_C` of `m|_{out C}` with `C = C_u(m)`, and on every `C` the sourceless
outer weight has `Z^∅_{out C}[F_C] ≤ γ Z^∅_{out C}[1]`, then `Z^A[E] ≤ γ Z^A[1]`. -/
theorem wInt_singleW_cluster_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (u : V)
    (hA : ∀ m, Sharpness.sources G (ofEdgeFun G m) = A → A ⊆ curCluster G m u)
    (E : (↥G.edgeFinset → ℕ) → Prop) (F : Finset V → (↥G.edgeFinset → ℕ) → Prop)
    (hEF : ∀ m, E m → F (curCluster G m u) (restrictCur G (OutEdge (curCluster G m u)) m))
    {γ : ℝ}
    (hF : ∀ C : Finset V, wInt (fun a : CurOn G (OutEdge C) => singleW G β J ∅ a.1)
        (fun a => if F C a.1 then 1 else 0) ≤
      γ * wInt (fun a : CurOn G (OutEdge C) => singleW G β J ∅ a.1) (fun _ => 1)) :
    wInt (singleW G β J A) (fun m => if E m then 1 else 0) ≤
      γ * wInt (singleW G β J A) (fun _ => 1) := by
  set w := singleW G β J A
  have hs := summable_singleW G β J A
  have h0 := singleW_nonneg G hβ hJ A
  have hsu : ∀ f : (↥G.edgeFinset → ℕ) → ℝ, (∀ m, |f m| ≤ 1) → Summable fun m => w m * f m :=
    fun f hf => summable_mul_of_abs_le hs h0 hf
  -- the indicator of `F_{C_u(m)}` as a sum over clusters
  have hdec : ∀ (X : Finset V → (↥G.edgeFinset → ℕ) → Prop) m,
      (∑ C : Finset V, if curCluster G m u = C ∧ X C (restrictCur G (OutEdge C) m) then
        (1 : ℝ) else 0) =
        if X (curCluster G m u) (restrictCur G (OutEdge (curCluster G m u)) m) then 1 else 0 := by
    intro X m
    rw [Finset.sum_eq_single (curCluster G m u)]
    · simp
    · intro C _ hC
      rw [ite_eq_right fun h => hC h.1.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmono : wInt w (fun m => if E m then 1 else 0) ≤ wInt w (fun m =>
      if F (curCluster G m u) (restrictCur G (OutEdge (curCluster G m u)) m) then 1 else 0) := by
    unfold wInt
    refine Summable.tsum_le_tsum (fun m => mul_le_mul_of_nonneg_left ?_ (h0 m))
      (hsu _ fun m => by split_ifs <;> norm_num) (hsu _ fun m => by split_ifs <;> norm_num)
    dsimp only
    by_cases hE : E m
    · rw [ite_eq_left hE, ite_eq_left (hEF m hE)]
    · rw [ite_eq_right hE]; split_ifs <;> norm_num
  have hsplit : ∀ X : Finset V → (↥G.edgeFinset → ℕ) → Prop,
      wInt w (fun m =>
        if X (curCluster G m u) (restrictCur G (OutEdge (curCluster G m u)) m) then 1 else 0) =
      ∑ C : Finset V, wInt w (fun m =>
        if curCluster G m u = C ∧ X C (restrictCur G (OutEdge C) m) then 1 else 0) := by
    intro X
    rw [← wInt_finset_sum _ _ fun C _ => hsu _ fun m => by split_ifs <;> norm_num]
    unfold wInt
    exact tsum_congr fun m => by dsimp only; rw [hdec X m]
  have htot : wInt w (fun _ => 1) = ∑ C : Finset V, wInt w (fun m =>
      if curCluster G m u = C ∧ True then 1 else 0) := by
    rw [← wInt_finset_sum _ _ fun C _ => hsu _ fun m => by split_ifs <;> norm_num]
    unfold wInt
    refine tsum_congr fun m => ?_
    dsimp only
    simp
  refine hmono.trans ?_
  rw [hsplit, htot, Finset.mul_sum]
  refine Finset.sum_le_sum fun C _ => ?_
  rw [wInt_singleW_cluster_eq G hβ hJ A u hA C]
  have e2 := wInt_singleW_cluster_eq G hβ hJ A u hA C (fun _ => True)
  simp only [and_true, ite_true] at e2 ⊢
  rw [e2]
  have hW2 : 0 ≤ wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) => singleW G β J A b.1)
      (fun b => if curCluster G b.1 u = C then 1 else 0) :=
    tsum_nonneg fun b => mul_nonneg (singleW_nonneg G hβ hJ A b.1)
      (by dsimp only; split_ifs <;> norm_num)
  calc _ ≤ γ * wInt (fun a : CurOn G (OutEdge C) => singleW G β J ∅ a.1) (fun _ => 1) *
        wInt (fun b : CurOn G (fun e => ¬ OutEdge C e) => singleW G β J A b.1)
          (fun b => if curCluster G b.1 u = C then 1 else 0) :=
        mul_le_mul_of_nonneg_right (hF C) hW2
    _ = _ := by ring

end ClusterCond

/-! ## C. The sourceless outer weight: restricted couplings, one current below two -/

section Outer

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- The couplings switched off outside `Q`. -/
noncomputable def restrJ (Q : Sym2 V → Prop) (J : Sym2 V → ℝ) (e : Sym2 V) : ℝ :=
  if Q e then J e else 0

open Classical in
/-- `ofEdgeFun` of a restriction. -/
lemma ofEdgeFun_restrictCur_ite (P : Sym2 V → Prop) (m : ↥G.edgeFinset → ℕ) (e : Sym2 V) :
    ofEdgeFun G (restrictCur G P m) e = if P e then ofEdgeFun G m e else 0 := by
  unfold ofEdgeFun restrictCur
  split_ifs <;> simp_all

open Classical in
/-- On `CurOn Q` the restricted couplings give the same sourceless weight, and off it they give
`0`; so the outer weight of `CurOn Q` is the full weight with couplings `J 1_Q`. -/
lemma wInt_curOn_eq_restrJ (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    (f : (↥G.edgeFinset → ℕ) → ℝ) :
    wInt (fun a : CurOn G Q => singleW G β J A a.1) (fun a => f a.1) =
      wInt (singleW G β (restrJ Q J) A) f := by
  have hon : ∀ m : ↥G.edgeFinset → ℕ, (∀ e, ¬ Q e.1 → m e = 0) →
      singleW G β (restrJ Q J) A m = singleW G β J A m := by
    intro m hm
    unfold singleW
    rw [weight_ofEdgeFun, weight_ofEdgeFun]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    by_cases hQ : Q e.1
    · simp [restrJ, hQ]
    · simp [hm e hQ]
  have hoff : ∀ m : ↥G.edgeFinset → ℕ, ¬ (∀ e, ¬ Q e.1 → m e = 0) →
      singleW G β (restrJ Q J) A m = 0 := by
    intro m hm
    simp only [not_forall] at hm
    obtain ⟨e, hQ, he⟩ := hm
    unfold singleW
    split_ifs
    · rw [weight_ofEdgeFun]
      refine Finset.prod_eq_zero (Finset.mem_univ e) ?_
      simp [restrJ, hQ, zero_pow he]
    · rfl
  unfold wInt
  have hsupp : Function.support (fun m => singleW G β (restrJ Q J) A m * f m) ⊆
      {m | ∀ e, ¬ Q e.1 → m e = 0} := by
    intro m hm
    by_contra h
    exact hm (by simp only; rw [hoff m h, zero_mul])
  rw [← tsum_subtype_eq_of_support_subset hsupp]
  exact tsum_congr fun a => by rw [hon a.1 a.2]

open Classical in
/-- **One sourceless current below two.** For any family `S` of pairs,
`Z^∅[∃ p ∈ S, p.1 ↔ p.2] Z^∅[1] ≤ Σ_{p ∈ S} Z(∅)² ⟨σ_{p.1} σ_{p.2}⟩²`. -/
theorem wInt_singleW_empty_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset (V × V)) :
    wInt (singleW G β J ∅) (fun m => if ∃ p ∈ S, CurrentConnected G (ofEdgeFun G m) p.1 p.2
        then 1 else 0) * wInt (singleW G β J ∅) (fun _ => 1) ≤
      ∑ p ∈ S, currentSum G β J ∅ ^ 2 * twoPt G β J p.1 p.2 ^ 2 := by
  have hs := summable_singleW G β J ∅
  have h0 := singleW_nonneg G hβ hJ ∅
  rw [← wInt_prodW_mul hs hs h0 h0 (C := 1) (D := 1) (fun m => by split_ifs <;> norm_num)
    (fun _ => by norm_num)]
  have hdce : wInt (prodW (singleW G β J ∅) (singleW G β J ∅)) (fun p =>
      (if ∃ q ∈ S, CurrentConnected G (ofEdgeFun G p.1) q.1 q.2 then (1 : ℝ) else 0) * 1) ≤
      doubleCurrentEventSum G β J ∅ ∅ (fun k => ∃ q ∈ S, CurrentConnected G k q.1 q.2) := by
    unfold wInt doubleCurrentEventSum
    have hsp := summable_pairW G β J ∅ ∅
    refine Summable.tsum_le_tsum (fun p => ?_) ?_ ?_
    · unfold prodW singleW
      dsimp only
      rw [mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by
        refine mul_nonneg ?_ ?_ <;>
          (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl))
      by_cases h1 : ∃ q ∈ S, CurrentConnected G (ofEdgeFun G p.1) q.1 q.2
      · obtain ⟨q, hq, hc⟩ := h1
        rw [ite_eq_left ⟨q, hq, hc⟩, ite_eq_left ⟨q, hq,
          currentConnected_mono G (fun e => Nat.le_add_right _ _) hc⟩]
      · rw [ite_eq_right h1]
        split_ifs <;> norm_num
    · have hsp' : Summable (prodW (singleW G β J ∅) (singleW G β J ∅)) := by
        rw [← pairW_eq_prodW]; exact hsp
      exact summable_mul_of_abs_le hsp' (prodW_nonneg h0 h0) (C := 1)
        (fun p => by split_ifs <;> norm_num)
    · exact summable_doubleCurrentEvent G β J ∅ ∅
        (fun k => ∃ q ∈ S, CurrentConnected G k q.1 q.2)
  refine hdce.trans ((dce_exists_le_sum G hβ hJ ∅ ∅ S
    (fun q k => CurrentConnected G k q.1 q.2)).trans (le_of_eq ?_))
  exact Finset.sum_congr rfl fun q _ => dce_empty_conn_ws G β J q.1 q.2

open Classical in
/-- **Griffiths II for the two-point function:** switching couplings off lowers `⟨σ_a σ_b⟩`. -/
lemma twoPt_restrJ_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Q : Sym2 V → Prop) (a b : V) : twoPt G β (restrJ Q J) a b ≤ twoPt G β J a b := by
  unfold twoPt
  rw [expectationJ_eq_expJ, expectationJ_eq_expJ]
  have hw : ∀ s, wJ G.edgeFinset (fun e => β * restrJ Q J e) (fun _ => 0) s =
      wJ (G.edgeFinset.filter Q) (fun e => β * J e) (fun _ => 0) s := by
    intro s
    unfold wJ
    congr 2
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases hQ : Q e <;> simp [restrJ, hQ]
  have hE : expJ G.edgeFinset (fun e => β * restrJ Q J e) (fun _ => 0) (spinProd (pairSrc a b)) =
      expJ (G.edgeFinset.filter Q) (fun e => β * J e) (fun _ => 0) (spinProd (pairSrc a b)) := by
    unfold expJ ZJ
    simp_rw [hw]
  rw [hE]
  exact griffiths_mono _ _ _ _ (Finset.filter_subset _ _) (fun e he => mul_nonneg hβ (hJ e he))
    (fun _ => le_rfl) (fun e he _ => G.not_isDiag_of_mem_edgeFinset he) _

open Classical in
/-- **The outer crossing bound on any `CurOn Q` (0 Props).** For `J ≥ 0` and any pair family `S`:
`Z^∅_{CurOn Q}[∃ p ∈ S, p.1 ↔ p.2] ≤ (Σ_{p ∈ S} ⟨σ_{p.1} σ_{p.2}⟩_J²) Z^∅_{CurOn Q}[1]`. -/
theorem wInt_curOn_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Q : Sym2 V → Prop) (S : Finset (V × V)) :
    wInt (fun a : CurOn G Q => singleW G β J ∅ a.1)
        (fun a => if ∃ p ∈ S, CurrentConnected G (ofEdgeFun G a.1) p.1 p.2 then 1 else 0) ≤
      (∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2) *
        wInt (fun a : CurOn G Q => singleW G β J ∅ a.1) (fun _ => 1) := by
  set J' := restrJ Q J
  have hJ' : ∀ e ∈ G.edgeFinset, 0 ≤ J' e := fun e he => by
    unfold J' restrJ; split_ifs
    · exact hJ e he
    · exact le_rfl
  rw [wInt_curOn_eq_restrJ G β J Q ∅ (fun m => if ∃ p ∈ S, CurrentConnected G (ofEdgeFun G m)
      p.1 p.2 then 1 else 0), wInt_curOn_eq_restrJ G β J Q ∅ (fun _ => 1)]
  have hZ := wInt_singleW_one G β J' ∅
  have hZpos : 0 < currentSum G β J' ∅ := currentSum_empty_pos G β J'
  have key := wInt_singleW_empty_conn_le G hβ hJ' S
  rw [hZ] at key ⊢
  have hsum : ∑ p ∈ S, currentSum G β J' ∅ ^ 2 * twoPt G β J' p.1 p.2 ^ 2 ≤
      currentSum G β J' ∅ ^ 2 * ∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h0 : 0 ≤ twoPt G β J' p.1 p.2 := twoPt_nonneg_of_ferro G hβ hJ' p.1 p.2
    exact pow_le_pow_left₀ h0 (twoPt_restrJ_le G hβ hJ Q p.1 p.2) 2
  have h2 := key.trans hsum
  have h3 : wInt (singleW G β J' ∅) (fun m => if ∃ p ∈ S, CurrentConnected G (ofEdgeFun G m)
      p.1 p.2 then 1 else 0) * currentSum G β J' ∅ ≤
      ((∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2) * currentSum G β J' ∅) * currentSum G β J' ∅ := by
    calc _ ≤ _ := h2
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3 hZpos

end Outer

/-! ## D. The two crossings of a single current: off the cluster of `u`, or inside it -/

section Split2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Residual event (inside the cluster):** two buffer crossings, not joined in the buffer,
both starting in the cluster of `u`. -/
def ClusterTwoBufferCrossings (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (u : V) (m : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ a₁ a₂ b₁ b₂ : V, OnEdges G Pin a₁ ∧ OnEdges G Pin a₂ ∧ OnEdges G Pext b₁ ∧
    OnEdges G Pext b₂ ∧ bufConn G Pin Pext m a₁ b₁ ∧ bufConn G Pin Pext m a₂ b₂ ∧
    ¬ bufConn G Pin Pext m a₁ a₂ ∧ CurrentConnected G (ofEdgeFun G m) u a₁ ∧
    CurrentConnected G (ofEdgeFun G m) u a₂

/-- **Off-cluster event:** a buffer crossing that starts outside the cluster of `u`. -/
def OffClusterBufferCrossing (Pin Pext : Sym2 V → Prop) [DecidablePred Pin]
    [DecidablePred Pext] (u : V) (m : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ a b : V, OnEdges G Pin a ∧ OnEdges G Pext b ∧ bufConn G Pin Pext m a b ∧
    ¬ CurrentConnected G (ofEdgeFun G m) u a

/-- **Deterministic split:** two disjoint buffer crossings are both in the cluster of `u`, or one
of them starts off it. -/
theorem twoCross_cluster_or_off {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] (u : V) {m : ↥G.edgeFinset → ℕ}
    (h : TwoDisjointBufferCrossings G Pin Pext m) :
    ClusterTwoBufferCrossings G Pin Pext u m ∨ OffClusterBufferCrossing G Pin Pext u m := by
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, h₁, h₂, h₁₂⟩ := h
  by_cases c₁ : CurrentConnected G (ofEdgeFun G m) u a₁
  · by_cases c₂ : CurrentConnected G (ofEdgeFun G m) u a₂
    · exact Or.inl ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, h₁, h₂, h₁₂, c₁, c₂⟩
    · exact Or.inr ⟨a₂, b₂, ha₂, hb₂, h₂, c₂⟩
  · exact Or.inr ⟨a₁, b₁, ha₁, hb₁, h₁, c₁⟩

/-- The sources `{x, u}` of a current lie in the cluster of `u`. -/
lemma pairSrc_subset_curCluster {x u : V} {m : ↥G.edgeFinset → ℕ}
    (hm : Sharpness.sources G (ofEdgeFun G m) = pairSrc x u) :
    pairSrc x u ⊆ curCluster G m u := by
  intro v hv
  rw [mem_curCluster]
  have hz : (fun e => ofEdgeFun G m e + ofEdgeFun G (0 : ↥G.edgeFinset → ℕ) e) =
      ofEdgeFun G m := by
    funext e
    simp [ofEdgeFun]
  have hxu := currentConnected_of_sources_pairSrc G m 0 hm
  rw [hz] at hxu
  unfold pairSrc at hv
  rcases Finset.mem_symmDiff.1 hv with ⟨hvx, -⟩ | ⟨hvu, -⟩
  · rw [Finset.mem_singleton.1 hvx]
    exact SimpleGraph.Reachable.symm hxu
  · rw [Finset.mem_singleton.1 hvu]

open Classical in
/-- **Transfer off the cluster.** If `a` is not joined to `u` in `m` and `k ≤ m`, every `k`-path
from `a` is a path of `m` restricted to the edges off `C_u(m)`. -/
lemma conn_out_of_not_conn {m : ↥G.edgeFinset → ℕ} {k : Current V} {u a v : V}
    (hk : ∀ e, k e ≤ ofEdgeFun G m e) (ha : ¬ CurrentConnected G (ofEdgeFun G m) u a)
    (h : CurrentConnected G k a v) :
    CurrentConnected G (ofEdgeFun G (restrictCur G (OutEdge (curCluster G m u)) m)) a v := by
  set S : Set V := {w | ¬ CurrentConnected G (ofEdgeFun G m) u w}
  have hcl : ∀ s t, s ∈ S → G.Adj s t → 1 ≤ k s(s, t) →
      1 ≤ ofEdgeFun G (restrictCur G (OutEdge (curCluster G m u)) m) s(s, t) ∧ t ∈ S := by
    intro s t hs hst h1
    have hm1 : 1 ≤ ofEdgeFun G m s(s, t) := h1.trans (hk _)
    have ht : t ∈ S := fun ht => hs (SimpleGraph.Reachable.trans ht
      (SimpleGraph.Adj.reachable (G := currentSubgraph G _) ⟨hst.symm, by
        rw [Sym2.eq_swap]; exact hm1⟩))
    refine ⟨?_, ht⟩
    rw [ofEdgeFun_restrictCur_ite, ite_eq_left]
    · exact hm1
    · intro w hw hwC
      rw [mem_curCluster] at hwC
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · exact hs hwC
      · exact ht hwC
  exact (reach_of_closed G (S := S) ha hcl h).1

end Split2

section BoxCrossing

open Classical in
/-- `Σ_{(a, b) ∈ S(u, r₁) × S(u, r₂)} G(a, b)² ≤ (216 r₁³)(216 r₂³)(C / (r₂ - r₁)²)²`. -/
lemma sum_box4G_sq_spheres_le {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) (n : ℕ)
    (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ} (h1 : 1 ≤ r₁) (h12 : r₁ < r₂) :
    ∑ p ∈ box4Sphere n u r₁ ×ˢ box4Sphere n u r₂, box4G n p.1 p.2 ^ 2 ≤
      (216 * (r₁ : ℝ) ^ 3) * (216 * (r₂ : ℝ) ^ 3) * (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2 := by
  calc ∑ p ∈ box4Sphere n u r₁ ×ˢ box4Sphere n u r₂, box4G n p.1 p.2 ^ 2
      ≤ ∑ _p ∈ box4Sphere n u r₁ ×ˢ box4Sphere n u r₂, (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨ha, hb⟩ := Finset.mem_product.1 hp
        exact box4G_sq_le_of_spheres hC hIR h12 ha hb
    _ = ((box4Sphere n u r₁).card * (box4Sphere n u r₂).card : ℝ) *
          (C / ((r₂ : ℝ) - r₁) ^ 2) ^ 2 := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := by
        have hc1 := card_box4Sphere_le n u h1
        have hc2 := card_box4Sphere_le n u (h1.trans h12.le)
        gcongr

/-- `OnEdges Pin a` for the ball `B(u, ρ)` puts `a` inside it. -/
lemma supDist_lt_of_onEdges_inner {n : ℕ} {u a : {v // v ∈ boxFinset 4 n}} {ρ : ℕ}
    (h : OnEdges (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρ) a) : supDist u.1 a.1 < ρ := by
  obtain ⟨e, -, hP, ha⟩ := h
  exact hP a ha

/-- `OnEdges` of the exterior of `B(u, ρ)` puts `b` at distance `≥ ρ - 1`. -/
lemma le_supDist_of_onEdges_outer {n : ℕ} {u b : {v // v ∈ boxFinset 4 n}} {ρ : ℕ}
    (h : OnEdges (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u ρ e) b) :
    ρ ≤ supDist u.1 b.1 + 1 := by
  obtain ⟨e, he, hP, hb⟩ := h
  simp only [ivInnerEdge, not_forall, not_lt] at hP
  obtain ⟨v, hv, hvρ⟩ := hP
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hb
  have hadj : (graphS 4 (boxFinset 4 n)).Adj b w := SimpleGraph.mem_edgeFinset.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · omega
  · have := supDist_le_of_adj_nb u.1 hadj
    omega

open Classical in
/-- **The off-cluster crossing is sourceless (P35-C19c, 0 Props).** For `1 ≤ ρin`,
`ρin + 1 < ρout`, any `C` with the box infrared bound, every `n`, `x`, `u`:
`Z^{xu}[a buffer crossing of B(u, ρout) ∖ B(u, ρin) starts off C_u]
  ≤ (216 ρin³)(216 (ρout - 1)³)(C / (ρout - 1 - ρin)²)² · Z^{xu}[1]`. -/
theorem ivOffClusterCrossing_le {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) (n : ℕ)
    (x u : {v // v ∈ boxFinset 4 n}) {ρin ρout : ℕ} (h1 : 1 ≤ ρin) (h12 : ρin + 1 < ρout) :
    wInt (ivSingleW n x u) (fun m =>
        if OffClusterBufferCrossing (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u ρin)
          (fun e => ¬ ivInnerEdge n u ρout e) u m then 1 else 0) ≤
      (216 * (ρin : ℝ) ^ 3) * (216 * ((ρout - 1 : ℕ) : ℝ) ^ 3) *
        (C / (((ρout - 1 : ℕ) : ℝ) - ρin) ^ 2) ^ 2 * wInt (ivSingleW n x u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  set S := box4Sphere n u ρin ×ˢ box4Sphere n u (ρout - 1)
  set Pin := ivInnerEdge n u ρin
  set Pext : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u ρout e
  have hlt : ρin < ρout - 1 := by omega
  have key := wInt_singleW_cluster_le G hβ hJ (pairSrc x u) u
    (fun m hm => pairSrc_subset_curCluster G hm)
    (OffClusterBufferCrossing G Pin Pext u)
    (fun _ k => ∃ p ∈ S, CurrentConnected G (ofEdgeFun G k) p.1 p.2)
    (γ := ∑ p ∈ S, twoPt G (Ising.betaC 4) J p.1 p.2 ^ 2) ?_ ?_
  · refine key.trans (mul_le_mul_of_nonneg_right ?_ ?_)
    · exact sum_box4G_sq_spheres_le hC hIR n u h1 hlt
    · exact tsum_nonneg fun m =>
        mul_nonneg (singleW_nonneg G hβ hJ (pairSrc x u) m) zero_le_one
  · intro m hm
    obtain ⟨a, b, ha, hb, hab, hua⟩ := hm
    have hda := supDist_lt_of_onEdges_inner ha
    have hdb := le_supDist_of_onEdges_outer hb
    have hk : ∀ e, ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m) e ≤
        ofEdgeFun G m e := ofEdgeFun_restrictCur_le G _ m
    obtain ⟨a', haa', hra'⟩ := exists_supDist_eq_of_connected _ u.1 hab
      (r := ρin) hda.le (by omega)
    obtain ⟨b', hab', hrb'⟩ := exists_supDist_eq_of_connected _ u.1 hab
      (r := ρout - 1) (by omega) (by omega)
    refine ⟨(a', b'), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hra'⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hrb'⟩
    · exact SimpleGraph.Reachable.trans
        (SimpleGraph.Reachable.symm (conn_out_of_not_conn G hk hua haa'))
        (conn_out_of_not_conn G hk hua hab')
  · intro Cl
    convert wInt_curOn_conn_le G hβ hJ (OutEdge Cl) S using 4

end BoxCrossing

/-! ## E. `θ₁` from the in-cluster residual and the off-cluster bound -/

section ThetaOne

/-- **Union bound for two events.** -/
lemma wInt_ind_or_le {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (I A B : Ω → Prop) [DecidablePred I] [DecidablePred A] [DecidablePred B]
    (h : ∀ ω, I ω → A ω ∨ B ω) :
    wInt w (fun ω => if I ω then 1 else 0) ≤
      wInt w (fun ω => if A ω then 1 else 0) + wInt w (fun ω => if B ω then 1 else 0) := by
  have hs : ∀ (Q : Ω → Prop) [DecidablePred Q],
      Summable fun ω => w ω * (if Q ω then (1 : ℝ) else 0) :=
    fun Q _ => summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _
  have hA : Summable fun ω => w ω * (if A ω then (1 : ℝ) else 0) := hs _
  have hB : Summable fun ω => w ω * (if B ω then (1 : ℝ) else 0) := hs _
  have hI : Summable fun ω => w ω * (if I ω then (1 : ℝ) else 0) := hs _
  unfold wInt
  rw [← hA.tsum_add hB]
  refine Summable.tsum_le_tsum (fun ω => ?_) hI (hA.add hB)
  have hwω := hw0 ω
  have hω := h ω
  by_cases hi : I ω <;> by_cases ha : A ω <;> by_cases hb : B ω <;>
    simp_all

open Classical in
/-- **Named Prop (P35-C19c): two buffer crossings inside the cluster of `u`.** Under `Z^{xu}`, the
weight of "two buffer crossings of the annulus `B(u, r_{i+1}) ∖ B(u, r_i)`, not joined in the
buffer, both starting in the cluster `C_u(n)`" is `≤ θ' Z^{xu}[1]`. -/
def InfVol4ClusterTwoCrossings (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (θ' : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      wInt (ivSingleW n x u) (fun m =>
          if ClusterTwoBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) u m then 1 else 0) ≤
        θ' R i * wInt (ivSingleW n x u) (fun _ => 1)

/-- The off-cluster constant of `ivOffClusterCrossing_le`. -/
noncomputable def offClusterK (C : ℝ) (ρin ρout : ℕ) : ℝ :=
  (216 * (ρin : ℝ) ^ 3) * (216 * ((ρout - 1 : ℕ) : ℝ) ^ 3) *
    (C / (((ρout - 1 : ℕ) : ℝ) - ρin) ^ 2) ^ 2

open Classical in
/-- **`θ₁` reduction (P35-C19c).** Under the box infrared bound, with annuli of width `≥ 2`
(`1 ≤ r_i`, `r_i + 1 < r_{i+1}`) and `κ` dominating the off-cluster constant, the global
single-current Prop `InfVol4SingleTwoCrossings` of #153 holds with `θ₁ = θ' + κ`, where `θ'` is
the in-cluster residual. -/
theorem singleTwoCrossings_of_cluster {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C)
    {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ}
    {θ' κ : ℕ → ℕ → ℝ}
    (hr : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, 1 ≤ r R j i ∧ r R j i + 1 < r R j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R, offClusterK C (r R j i) (r R j (i + 1)) ≤ κ R i)
    (hcl : InfVol4ClusterTwoCrossings T ρout M r θ') :
    InfVol4SingleTwoCrossings T ρout M r (fun R i => θ' R i + κ R i) := by
  filter_upwards [hcl, hr, hκ] with R hclR hrR hκR
  filter_upwards [hclR] with n hn j hj u x hux i hi
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e :=
    fun e _ => unitEdgeCoupling_nonneg G e
  have hw := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u)
  have hw0 := singleW_nonneg G betaC_four_pos.le hJ (pairSrc x u)
  have hZ0 : 0 ≤ wInt (ivSingleW n x u) (fun _ => 1) :=
    tsum_nonneg fun m => mul_nonneg (hw0 m) zero_le_one
  obtain ⟨h1, h12⟩ := hrR j hj i hi
  have hsplit := wInt_ind_or_le hw hw0
    (TwoDisjointBufferCrossings G (ivInnerEdge n u (r R j i))
      (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e))
    (ClusterTwoBufferCrossings G (ivInnerEdge n u (r R j i))
      (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) u)
    (OffClusterBufferCrossing G (ivInnerEdge n u (r R j i))
      (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) u)
    (fun m hm => twoCross_cluster_or_off G u hm)
  have hoff := ivOffClusterCrossing_le hC hIR n x u h1 h12
  have hκ' := mul_le_mul_of_nonneg_right (hκR j hj i hi) hZ0
  have hcl' := hn j hj u x hux i hi
  unfold offClusterK at hκ'
  refine hsplit.trans ?_
  rw [add_mul]
  exact add_le_add hcl' (hoff.trans hκ')

/-- **At `r_{i+1} = r_i⁴ + 1`:** the off-cluster constant is `≤ 746496 C² / r_i` for `r_i ≥ 2`. -/
theorem offClusterK_pow4_le {C : ℝ} {s : ℕ} (h2 : 2 ≤ s) :
    offClusterK C s (s ^ 4 + 1) ≤ 746496 * C ^ 2 / s := by
  unfold offClusterK
  rw [Nat.add_sub_cancel]
  set t : ℝ := (s : ℝ) with htdef
  have ht : (2 : ℝ) ≤ t := by rw [htdef]; exact_mod_cast h2
  have ht0 : 0 < t := by linarith
  have hcast : ((s ^ 4 : ℕ) : ℝ) = t ^ 4 := by push_cast; rfl
  rw [hcast]
  set D := t ^ 4 - t
  have h2D : t ^ 4 ≤ 2 * D := by
    have h8 : (8 : ℝ) ≤ t ^ 3 := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ t ^ 3 := pow_le_pow_left₀ (by norm_num) ht 3
    have : t ^ 4 - 2 * t = t * (t ^ 3 - 2) := by ring
    nlinarith
  have hDpos : 0 < D := by nlinarith
  have hD16 : t ^ 16 ≤ 16 * D ^ 4 := by
    calc t ^ 16 = (t ^ 4) ^ 4 := by ring
      _ ≤ (2 * D) ^ 4 := pow_le_pow_left₀ (by positivity) h2D 4
      _ = 16 * D ^ 4 := by ring
  have hratio : t ^ 16 / D ^ 4 ≤ 16 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [le_div_iff₀ ht0]
  calc _ = 46656 * C ^ 2 * (t ^ 16 / D ^ 4) := by
        field_simp
        ring
    _ ≤ 46656 * C ^ 2 * 16 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = 746496 * C ^ 2 := by ring

/-- **Unconditional `θ₁` reduction with the constant of #25.** There is `C > 0` such that, for
`r_{i+1} = r_i⁴ + 1` with `r_i ≥ 2`, the in-cluster residual alone gives
`InfVol4SingleTwoCrossings` with `θ₁ = θ' + 746496 C² / r_i`. -/
theorem singleTwoCrossings_of_cluster_pow4 :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
      {r : ℕ → ℕ → ℕ → ℕ} {θ' : ℕ → ℕ → ℝ} {s : ℕ → ℕ → ℕ},
      (∀ᶠ R in atTop, ∀ j ∈ T R, ∀ i < M R,
        2 ≤ s R i ∧ r R j i = s R i ∧ r R j (i + 1) = s R i ^ 4 + 1) →
      InfVol4ClusterTwoCrossings T ρout M r θ' →
      InfVol4SingleTwoCrossings T ρout M r
        (fun R i => θ' R i + 746496 * C ^ 2 / (s R i : ℝ)) := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  refine ⟨C, hC, fun {T ρout M r θ' s} hr hcl => ?_⟩
  refine singleTwoCrossings_of_cluster hC.le hIR ?_ ?_ hcl
  · filter_upwards [hr] with R hR j hj i hi
    obtain ⟨h2, hi1, hi2⟩ := hR j hj i hi
    rw [hi1, hi2]
    constructor
    · omega
    · have : s R i < s R i ^ 4 := by
        calc s R i = s R i ^ 1 := (pow_one _).symm
          _ < s R i ^ 4 := Nat.pow_lt_pow_right (by omega) (by norm_num)
      omega
  · filter_upwards [hr] with R hR j hj i hi
    obtain ⟨h2, hi1, hi2⟩ := hR j hj i hi
    rw [hi1, hi2]
    exact offClusterK_pow4_le h2

end ThetaOne

/-! ## F. Headline: #153's block-summed theorem with `θ₁` replaced by the in-cluster residual -/

section Headline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Two-branch block-summed theorem from the in-cluster residual (P35-C19c).** #153's
`adc_4d_block_wick_two_branch_summed5_of_mixing` with `InfVol4SingleTwoCrossings` replaced by the
in-cluster Prop `InfVol4ClusterTwoCrossings` (`θ'`) plus the proved off-cluster bound, on
sub-annuli of width `≥ 2` with `κ` dominating `offClusterK C`. -/
theorem adc_4d_block_wick_two_branch_summed5_of_cluster
    {Good : IvGoodPoint5} {c C c₁ C₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hc₁₁ : c₁ ≤ 1) (hC₀ : 0 ≤ C₀) (hIR : Box4IR C₀)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δm ε₁ θ' κ θ₂ τ : ℕ → ℕ → ℝ) (hδm : ∀ R i, 0 ≤ δm R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hθ' : ∀ R i, 0 ≤ θ' R i) (hκ0 : ∀ R i, 0 ≤ κ R i) (hθ₂ : ∀ R i, 0 ≤ θ₂ R i)
    (hτ : ∀ R i, 0 < τ R i)
    (hsumt : Tendsto (fun R => ∑ i ∈ range (adSubM R),
      (c₁ * (δm R i + (2 * (θ' R i + κ R i) + θ₂ R i) / τ R i) + (ε₁ R i + τ R i))) atTop
        (𝓝 0))
    (hr : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      1 ≤ adSubR j i ∧ adSubR j i + 1 < adSubR j (i + 1))
    (hκ : ∀ᶠ R in atTop, ∀ j ∈ adT R, ∀ i < adSubM R,
      offClusterK C₀ (adSubR j i) (adSubR j (i + 1)) ≤ κ R i)
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hmix : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallInterMixing adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ ε₁ δm)
    (hcl : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4ClusterTwoCrossings adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) θ')
    (h₂ : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4PairCoverFailure adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) θ₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5_of_mixing hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt hη't
    δm ε₁ (fun R i => θ' R i + κ R i) θ₂ τ hδm hε₁ (fun R i => add_nonneg (hθ' R i) (hκ0 R i))
    hθ₂ hτ hsumt hlow hup hbad hmix
    (fun hS => singleTwoCrossings_of_cluster hC₀ hIR hr hκ (hcl hS)) h₂

end Headline

end Triviality
end Ising
end StatMech
