/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks

/-!
# Ball merge decomposition and the block-summed two-branch headline (P35-C17c)

This file has two parts.

**(b) Ball merge.** #145's good-exterior finite-ball merge bound `hgood` (on #142's half-open
sub-annuli, in particular on `T_adapt`'s nested sub-annuli `t_i = min (rhi^{4^i}) ρout` of #148)
is reduced to one named Prop, `InfVol4BallMergePieces`, by an exact deterministic decomposition:

* `not_twoDisjointBufferCrossings_of_inter_cover` (0 Props): if neither interior current has two
  disjoint buffer crossings (`One₁`, `One₂`), some crossing cluster of `b₁` meets one of `b₂`
  (`BufCrossInter`), and every crossing cluster of `b₁ + b₂` meets a crossing cluster of `b₁` or
  of `b₂` (`BufCrossCover`), then `b₁ + b₂` has no two disjoint buffer crossings (#142's merge
  event `ivSubMergeD`). It is #145's `not_twoDisjointBufferCrossings_of_merge` with `K` the
  vertices of the crossing clusters of `b₁` and `b₂`.
* `wInt_ind_le_of_decomp`, `ivBallMerge_of_pieces`: the weighted union bound
  `Z[I] ≤ Z[merge] + Z[¬One₁] + Z[¬One₂] + Z[¬Cov]` on each interior ball pair weight.
* `goodBall_of_ballMergePieces`: `InfVol4BallMergePieces T ρout M r c₁ δ ε₁ ε₂` (intersection
  lower bound `c₁` up to `ε₁`, the three failure weights `≤ ε₂`, bad exteriors `≤ δ`) gives #145's
  `hgood` with slack `ε₁ + ε₂`.

Brute force before Lean (exact float64 enumeration of the interior current pairs on polar
annuli, sources `{u} ∪ S_l` on the boundary ring; scripts in the P35-C17c handoff folder): the
implication `One₁ ∧ One₂ ∧ I ∧ Cov ⇒ merge` has 0 violations on all `2^24` support pairs of the
`L = 3, R = 3` graph and on 88 (graph, β, sources) cases; dropping any one of `One₂`, `I`, `Cov`
produces violations (13494, 21906, 8178). The loss `Z[merge ∧ ¬(One₁ ∧ One₂ ∧ I ∧ Cov)]/Z` is
`≤ 0.16` (mostly `≤ 0.07`) on the wider `R = 3` annuli and up to `0.51` on `R = 2`, driven by
`¬One_l`, which falls with annulus width (`≤ 0.028` at `R = 3`). Whether `ε₂ → 0` at `β_c(4)` on
`T_adapt` is not proved here.

**(a) Block-summed bad weight.** #148's two-branch theorem asks for #125's bad-source weight
quadruple by quadruple. Here the good predicate has the 5-point arity of P35-C17a's
`GoodHarnack4 L x₁ x₂ x₃ x₄ u` (`IvGoodPoint5`), the moment Props stay pointwise on good points
(`InfVol4WideFirstMomentLower5`, `InfVol4WideSecondMomentUpper5`), and the bad weight is summed
over the block: `InfVol4BlockBadWeight5`,
`Σ_{L-sep x ∈ B_{2R}⁴} Σ_{u not good} Π_i ⟨σ_{x_i} σ_u⟩_{B_n} ≤ η' R · m₂(R)²`.
The chain carries an additive per-quadruple error through the clean clustering step:

* `evHitDeficitAdd_of_five`: hit deficit `≤ η Z[#(C₁ ∩ C₂)] + c₀ Z(∅)⁴ badTree₅`;
* `exists_reRootedClusteringAdd_of_blockEv_clean`: clustering `≤ ε Z[#] + K E` with `K η' → 0`
  (`η'` is folded into the scale choice);
* `neg_ursell4_le_of_cluster_add`, `summedTree_of_clusteringAdd`: the summed improved tree bound
  `Σ_sep -U₄ ≤ 2(ε + 1/M) Σ_sep T + 2 c₀ K η' m₂²` (box limit `n → ∞`);
* `iv_block_cumulant_le_of_summed`, `adc_4d_block_wick_of_summedTree`: the Wick limit;
* `blockBadWeight5_of_ivTree`: the box form follows from the infinite-volume form
  `Σ_sep Σ'_{u not good} Π G(u - x_i) ≤ η' m₂²` for an `n`-independent good predicate, the
  shape of P35-C17a's bad Harnack weight.

## Headlines

* `adc_4d_block_wick_of_scales_summed5_of_goodBall`,
  `adc_4d_block_wick_adaptive_summed5_of_goodBall`, `adc_4d_block_wick_two_branch_summed5`:
  #148's generic, adaptive and two-branch theorems with the 5-point moment Props and the
  block-summed bad weight.
* `adc_4d_block_wick_two_branch_summed5_of_mergePieces`: the same with `hgood` replaced by
  `InfVol4BallMergePieces` on `T_adapt`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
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

/-! ## A. The merge decomposition (any finite graph) -/

section MergeDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `v` lies on a buffer crossing cluster of `m`: some inner point `a` is joined in `m|_buf` both
to an exterior point and to `v`. -/
def BufCrossVert (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (m : ↥G.edgeFinset → ℕ) (v : V) : Prop :=
  ∃ a b : V, OnEdges G Pin a ∧ OnEdges G Pext b ∧ bufConn G Pin Pext m a b ∧
    bufConn G Pin Pext m a v

/-- **Intersection event:** a crossing cluster of `m₁` and one of `m₂` share a vertex. -/
def BufCrossInter (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ c : V, BufCrossVert G Pin Pext m₁ c ∧ BufCrossVert G Pin Pext m₂ c

/-- **Cover event:** every buffer crossing cluster of `m₁ + m₂` meets a crossing cluster of
`m₁` or of `m₂`. -/
def BufCrossCover (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (m₁ m₂ : ↥G.edgeFinset → ℕ) : Prop :=
  ∀ a b : V, OnEdges G Pin a → OnEdges G Pext b → bufConn G Pin Pext (pairSumE G (m₁, m₂)) a b →
    ∃ v, (BufCrossVert G Pin Pext m₁ v ∨ BufCrossVert G Pin Pext m₂ v) ∧
      bufConn G Pin Pext (pairSumE G (m₁, m₂)) a v

/-- Without two disjoint buffer crossings, all crossing-cluster vertices are joined. -/
theorem bufConn_of_bufCrossVert {Pin Pext : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] {m : ↥G.edgeFinset → ℕ} (h : ¬ TwoDisjointBufferCrossings G Pin Pext m)
    {v w : V} (hv : BufCrossVert G Pin Pext m v) (hw : BufCrossVert G Pin Pext m w) :
    bufConn G Pin Pext m v w := by
  obtain ⟨a, b, ha, hb, hab, hav⟩ := hv
  obtain ⟨a', b', ha', hb', hab', haw⟩ := hw
  have haa : bufConn G Pin Pext m a a' := by
    by_contra h'
    exact h ⟨a, a', b, b', ha, ha', hb, hb', hab, hab', h'⟩
  exact SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hav)
    (SimpleGraph.Reachable.trans haa haw)

/-- **Merge decomposition (P35-C17c (b), deterministic).** If neither `m₁` nor `m₂` has two
disjoint buffer crossings, a crossing cluster of `m₁` meets one of `m₂`, and every crossing
cluster of `m₁ + m₂` meets a crossing cluster of `m₁` or `m₂`, then `m₁ + m₂` has no two disjoint
buffer crossings. Exhaustively confirmed on all `2^24` support pairs of the `3 × 3` polar
annulus before this proof; dropping any one of the four conditions is refuted there. -/
theorem not_twoDisjointBufferCrossings_of_inter_cover {Pin Pext : Sym2 V → Prop}
    [DecidablePred Pin] [DecidablePred Pext] (m₁ m₂ : ↥G.edgeFinset → ℕ)
    (h₁ : ¬ TwoDisjointBufferCrossings G Pin Pext m₁)
    (h₂ : ¬ TwoDisjointBufferCrossings G Pin Pext m₂)
    (hI : BufCrossInter G Pin Pext m₁ m₂) (hcov : BufCrossCover G Pin Pext m₁ m₂) :
    ¬ TwoDisjointBufferCrossings G Pin Pext (pairSumE G (m₁, m₂)) := by
  obtain ⟨c, hc₁, hc₂⟩ := hI
  refine not_twoDisjointBufferCrossings_of_merge G m₁ m₂ c
    {v | BufCrossVert G Pin Pext m₁ v ∨ BufCrossVert G Pin Pext m₂ v} (fun v hv => ?_)
    (fun a b ha hb hab => ?_)
  · rcases hv with hv | hv
    · exact Or.inl (bufConn_of_bufCrossVert G h₁ hv hc₁)
    · exact Or.inr (bufConn_of_bufCrossVert G h₂ hv hc₂)
  · obtain ⟨v, hv, hav⟩ := hcov a b ha hb hab
    exact ⟨v, hv, hav⟩

end MergeDecomposition

section WeightUnion

variable {Ω : Type*}

/-- **Weighted union bound for the decomposition.** If `P₁ ∧ P₂ ∧ I ∧ C → E` pointwise, then
`Z[I] ≤ Z[E] + Z[¬P₁] + Z[¬P₂] + Z[¬C]`. -/
theorem wInt_ind_le_of_decomp {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (P₁ P₂ I C E : Ω → Prop) [DecidablePred P₁] [DecidablePred P₂] [DecidablePred I]
    [DecidablePred C] [DecidablePred E] (h : ∀ ω, P₁ ω → P₂ ω → I ω → C ω → E ω) :
    wInt w (fun ω => if I ω then 1 else 0) ≤
      wInt w (fun ω => if E ω then 1 else 0) + wInt w (fun ω => if ¬ P₁ ω then 1 else 0) +
        wInt w (fun ω => if ¬ P₂ ω then 1 else 0) + wInt w (fun ω => if ¬ C ω then 1 else 0) := by
  have hs : ∀ (Q : Ω → Prop) [DecidablePred Q],
      Summable fun ω => w ω * (if Q ω then (1 : ℝ) else 0) :=
    fun Q _ => summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _
  have hE : Summable fun ω => w ω * (if E ω then (1 : ℝ) else 0) := hs _
  have h1 : Summable fun ω => w ω * (if ¬ P₁ ω then (1 : ℝ) else 0) := hs _
  have h2 : Summable fun ω => w ω * (if ¬ P₂ ω then (1 : ℝ) else 0) := hs _
  have hC : Summable fun ω => w ω * (if ¬ C ω then (1 : ℝ) else 0) := hs _
  have hI : Summable fun ω => w ω * (if I ω then (1 : ℝ) else 0) := hs _
  unfold wInt
  dsimp only
  rw [← hE.tsum_add h1, ← (hE.add h1).tsum_add h2, ← ((hE.add h1).add h2).tsum_add hC]
  refine Summable.tsum_le_tsum (fun ω => ?_) hI (((hE.add h1).add h2).add hC)
  have hwω := hw0 ω
  clear hs hE h1 h2 hC hI
  by_cases hp₁ : P₁ ω <;> by_cases hp₂ : P₂ ω <;> by_cases hi : I ω <;> by_cases hc : C ω <;>
    by_cases he : E ω <;> simp_all <;> linarith [hw0 ω]

end WeightUnion

/-! ## B. The decomposition on the interior ball pair -/

section BallPieces

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The interior pair weight of #142 is summable. -/
lemma summable_inPairW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    (a : CurOn G Q × CurOn G Q) : Summable (inPairW G β J Q A a) := by
  have hi : Function.Injective fun b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e) =>
      ((b.1.1, b.2.1) : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) := by
    intro b b' h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  exact (summable_pairW G β J _ _).comp_injective hi

/-- The interior pair weight of #142 is nonnegative (ferromagnetic). -/
lemma inPairW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Q : Sym2 V → Prop) (A : Finset V) (a : CurOn G Q × CurOn G Q) (b) :
    0 ≤ inPairW G β J Q A a b :=
  pairW_nonneg G hβ hJ _ _ _

end BallPieces

section InfiniteVolumePieces

open Classical in
/-- **Ball merge from its pieces (P35-C17c (b)).** For an exterior pair `a` of `B(u, r_{i+1})`,
if the crossing clusters of the two interior currents meet with weight `≥ (c₁ - ε₁) Z`, and the
weights of `{b₁ has two disjoint buffer crossings}`, `{b₂ has two}` and `{some crossing cluster
of b₁ + b₂ misses the crossing clusters of b₁ and b₂}` add up to `≤ ε₂ Z`, then the merge event
`ivSubMergeD` of #142 has weight `≥ (c₁ - ε₁ - ε₂) Z`. -/
theorem ivBallMerge_of_pieces (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) (r : ℕ → ℕ) (i : ℕ)
    (a : IvExtPair n u (r (i + 1))) {c₁ ε₁ ε₂ : ℝ}
    (hI : c₁ * wInt (ivBallW n x u (r (i + 1)) a) (fun _ => 1) ≤
      wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
        if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
          (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) +
        ε₁ * wInt (ivBallW n x u (r (i + 1)) a) (fun _ => 1))
    (hP : wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 then 1 else 0) +
        wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
          if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.2.1 then 1 else 0) +
        wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
          if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 0 else 1) ≤
        ε₂ * wInt (ivBallW n x u (r (i + 1)) a) (fun _ => 1)) :
    c₁ * wInt (ivBallW n x u (r (i + 1)) a) (fun _ => 1) ≤
      wInt (ivBallW n x u (r (i + 1)) a)
          (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0) +
        (ε₁ + ε₂) * wInt (ivBallW n x u (r (i + 1)) a) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hdec := wInt_ind_le_of_decomp (w := ivBallW n x u (r (i + 1)) a)
    (summable_inPairW G (Ising.betaC 4) (unitEdgeCoupling G)
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSrc x u) a)
    (inPairW_nonneg G betaC_four_pos.le hJ _ _ a)
    (fun b => ¬ TwoDisjointBufferCrossings G (ivInnerEdge n u (r i))
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1)
    (fun b => ¬ TwoDisjointBufferCrossings G (ivInnerEdge n u (r i))
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.2.1)
    (fun b => BufCrossInter G (ivInnerEdge n u (r i))
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1)
    (fun b => BufCrossCover G (ivInnerEdge n u (r i))
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1)
    (fun b => ivSubMergeD n u r i (b.1.1, b.2.1))
    (fun b h₁ h₂ hI hC => not_twoDisjointBufferCrossings_of_inter_cover G b.1.1 b.2.1 h₁ h₂ hI hC)
  simp only [not_not] at hdec
  have hcov : wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
        if ¬ BufCrossCover G (ivInnerEdge n u (r i))
          (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) =
      wInt (ivBallW n x u (r (i + 1)) a) (fun b =>
        if BufCrossCover G (ivInnerEdge n u (r i))
          (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 0 else 1) := by
    unfold wInt
    refine tsum_congr fun b => ?_
    dsimp only
    split_ifs <;> simp_all
  rw [hcov] at hdec
  change c₁ * _ ≤ _
  linarith

open Classical in
/-- **Named Prop (P35-C17c): the good-exterior ball merge, by pieces.** On every chosen block `j`
and sub-annulus `i < M R` there is a set of good exterior pairs of `B(u, r_{i+1})` on which the
crossing clusters of the two interior currents meet with weight `≥ (c₁ - ε₁) Z`, and the weights
of "`b₁` has two disjoint buffer crossings", "`b₂` has two" and "a crossing cluster of `b₁ + b₂`
misses those of `b₁` and `b₂`" add up to `≤ ε₂ Z`; the bad exterior pairs carry
`≤ δ · Z^{xu,xu}[1]`. This is #145's `hgood` with the merge event replaced by per-current
crossing-cluster events (`ivBallMerge_of_pieces`). -/
def InfVol4BallMergePieces (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₁ : ℝ) (δ ε₁ ε₂ : ℕ → ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
      ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
        (∀ a, GoodExt a →
          (c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun b =>
                if BufCrossInter (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                  (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) b.1.1 b.2.1 then 1 else 0) +
              ε₁ R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          wInt (ivBallW n x u (r R j (i + 1)) a) (fun b =>
              if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) b.1.1 then 1 else 0) +
            wInt (ivBallW n x u (r R j (i + 1)) a) (fun b =>
              if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) b.2.1 then 1 else 0) +
            wInt (ivBallW n x u (r R j (i + 1)) a) (fun b =>
              if BufCrossCover (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j i))
                (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) b.1.1 b.2.1 then 0 else 1) ≤
            ε₂ R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
        ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
            wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
          δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

open Classical in
/-- **The pieces give #145's good-exterior ball bound** with interior slack `ε₁ + ε₂`. -/
theorem goodBall_of_ballMergePieces {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {δ ε₁ ε₂ : ℕ → ℕ → ℝ}
    (h : InfVol4BallMergePieces T ρout M r c₁ δ ε₁ ε₂) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                (ε₁ R i + ε₂ R i) * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux i hi
  obtain ⟨GoodExt, hG, hB⟩ := hn j hj u x hux i hi
  refine ⟨GoodExt, fun a ha => ?_, hB⟩
  obtain ⟨hI, hP⟩ := hG a ha
  exact ivBallMerge_of_pieces n x u (r R j) i a hI hP

end InfiniteVolumePieces


/-! ## C. The block-summed chain: hit deficit and clustering with an additive per-quadruple error
-/

section AdditiveChain

/-- `IvSeparated4` is a conjunction of six order relations on `ℕ`, hence decidable. -/
instance ivSeparated4Decidable (L : ℕ) (x₁ x₂ x₃ x₄ : Site 4) :
    Decidable (IvSeparated4 L x₁ x₂ x₃ x₄) := by
  unfold IvSeparated4; infer_instance

open Classical in
/-- **Hit deficit with an additive per-quadruple error.** As `InfVol4EvHitDeficit`, with the
bound `η R · Z[#(C₁ ∩ C₂)] + E R n x` (`E` depends on the quadruple, not on the scale). -/
def InfVol4EvHitDeficitAdd (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (Ev : IvEventFamily) (c₀ : ℝ)
    (η : ℕ → ℝ) (E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          max 0 (c₀ * wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun _ => 1) -
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (fun q => if Ev R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k q then 1 else 0)) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ + E R n x₁.1 x₂.1 x₃.1 x₄.1

open Classical in
/-- **Re-rooted clustering with an additive per-quadruple error:**
`Σ_u Z[u ∈ C₁ ∩ C₂, N_u < M R] ≤ ε R · Z[#(C₁ ∩ C₂)] + K R · E R n x`. -/
def InfVol4ReRootedClusteringAdd (L : ℕ → ℕ) (M ε K : ℕ → ℝ)
    (E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n),
      ∑ u : {v // v ∈ boxFinset 4 n},
          fourCurrentReRootedFewSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
            (ivScaleSet (L R)) (fun u k => ivAnnulus n u.1 k) (M R)
            ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u ≤
        ε R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ + K R * E R n x₁.1 x₂.1 x₃.1 x₄.1

/-- **Chain on clean blocks with an additive error.** #120's
`infVol4ReRootedClustering_of_blockEv_clean` with the hit deficit bounded by
`η₁ R · Z[#(C₁ ∩ C₂)] + E`; the error `E` comes out multiplied by
`K R = e^{t M R} a Σ_{i < #(T R)} ρ^i / ρ^4`. -/
theorem infVol4ReRootedClusteringAdd_of_blockEv_clean {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R)) {c₀ t : ℝ}
    {η₁ η₂ γ : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (ht : 0 ≤ t) (M : ℕ → ℝ)
    {E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ}
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    InfVol4ReRootedClusteringAdd L M (fun R =>
      Real.exp (t * M R) * ((1 - c₀ * (1 - Real.exp (-t))) ^ (T R).card +
        (1 - Real.exp (-t)) * (η₁ R + η₂ R) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) /
        (1 - c₀ * (1 - Real.exp (-t))) ^ 4 + γ R)
      (fun R => Real.exp (t * M R) * ((1 - Real.exp (-t)) *
          ∑ i ∈ Finset.range (T R).card, (1 - c₀ * (1 - Real.exp (-t))) ^ i) /
        (1 - c₀ * (1 - Real.exp (-t))) ^ 4) E := by
  classical
  filter_upwards [h₁, h₂, hg] with R hR₁ hR₂ hRg x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR₁ x₁ x₂ x₃ x₄ hsep, hR₂ x₁ x₂ x₃ x₄ hsep, hRg x₁ x₂ x₃ x₄ hsep] with
    n hn₁ hn₂ hng g₁ g₂ g₃ g₄
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, g₁⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, g₃⟩
  set xs : Fin 4 → Site 4 := ![x₁.1, x₂.1, x₃.1, x₄.1]
  set Zs := ivCard n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩
  set Eb := E R n x₁.1 x₂.1 x₃.1 x₄.1
  set w := fun u => ivRW n X₁ ⟨x₂.1, g₂⟩ X₃ ⟨x₄.1, g₄⟩ u
  set I : {v // v ∈ boxFinset 4 n} → Finset ℕ :=
    fun u => (T R).filter fun j => IvClean (rlo R) (ρout R) xs u.1 j
  set a := 1 - Real.exp (-t) with ha_def
  set ρ := 1 - c₀ * a with hρ_def
  have he1 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have ha0 : 0 ≤ a := by linarith
  have hρpos : 0 < ρ := by
    have := Real.exp_pos (-t)
    nlinarith
  have hρ1 : ρ ≤ 1 := by nlinarith
  have hw : ∀ u, Summable (w u) := fun u => summable_reRootedWeight G _ _ _ _ _ _ _ _ u
  have hw0 : ∀ u, ∀ q, 0 ≤ w u q := fun u =>
    reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u
  have hIS : ∀ u, I u ⊆ T R := fun u => Finset.filter_subset _ _
  have hID : ∀ u, (T R \ I u).card ≤ 4 := fun u =>
    card_sdiff_filter_ivClean_le (hord R) (T R) xs u.1
  -- the deficits on clean blocks
  set Dc : {v // v ∈ boxFinset 4 n} → ℕ → ℝ := fun u k =>
    if k ∈ I u then condHitDeficit (w u) (Ev R n X₁ X₃ u) (I u) c₀ k else 0
  have hDc : ∀ k ∈ T R, ∑ u, Dc u k ≤ (η₁ R + η₂ R) * Zs + Eb := by
    intro k hk
    have hpt : ∀ u, Dc u k ≤
        max 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0)) +
        (if IvClean (rlo R) (ρout R) xs u.1 k then
          outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0) := by
      intro u
      simp only [Dc]
      by_cases hku : k ∈ I u
      · have hcl : IvClean (rlo R) (ρout R) xs u.1 k := (Finset.mem_filter.1 hku).2
        rw [ite_eq_left hku, ite_eq_left hcl]
        exact condHitDeficit_le_hit_add_mixing (hw u) (hw0 u) _ (I u) c₀ k
      · rw [ite_eq_right hku]
        have : 0 ≤ if IvClean (rlo R) (ρout R) xs u.1 k then
            outerMixingDefect (w u) (Ev R n X₁ X₃ u) (I u) k else 0 := by
          split_ifs
          · exact outerMixingDefect_nonneg _ _ _ _
          · exact le_rfl
        have := le_max_left 0 (c₀ * wInt (w u) (fun _ => 1) -
          wInt (w u) (fun q => if Ev R n X₁ X₃ u k q then 1 else 0))
        linarith
    refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
    rw [Finset.sum_add_distrib]
    have e₁ := hn₁ g₁ g₂ g₃ g₄ k hk
    have e₂ := hn₂ g₁ g₂ g₃ g₄ k hk
    change _ ≤ η₁ R * Zs + Eb at e₁
    change _ ≤ η₂ R * Zs at e₂
    linarith
  have hDc0 : ∀ u k, 0 ≤ Dc u k := fun u k => by
    simp only [Dc]
    split_ifs
    · exact condHitDeficit_nonneg _ _ _ _ _
    · exact le_rfl
  -- per point: block reduction, glue, clean Chernoff
  have hu : ∀ u : {v // v ∈ boxFinset 4 n},
      ρ ^ 4 * wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
          then 1 else 0) ≤
        Real.exp (t * M R) * (ρ ^ (T R).card * wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * Dc u k) := by
    intro u
    have := wInt_count_lt_le_clean (hw u) (hw0 u) (Ev R n X₁ X₃ u) hc0 hc₀ ht (hIS u) (hID u)
      (M R)
    refine this.trans (le_of_eq ?_)
    congr 2
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Dc]
    split_ifs
    · rfl
    · simp
  have hZu := sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ (pairSrc X₁ ⟨x₂.1, g₂⟩) ∅
    (pairSrc X₃ ⟨x₄.1, g₄⟩) ∅ X₁ X₃
  have hch : ρ ^ 4 * ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) * Zs +
        Real.exp (t * M R) * (a * ∑ i ∈ Finset.range (T R).card, ρ ^ i) * Eb := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun u _ => hu u).trans ?_
    have hswap : ∑ u : {v // v ∈ boxFinset 4 n}, ∑ k ∈ T R,
          ρ ^ ((T R).filter (· < k)).card * Dc u k =
        ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    calc _ = Real.exp (t * M R) * (ρ ^ (T R).card * ∑ u, wInt (w u) (fun _ => 1) +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ∑ u, Dc u k) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            hswap]
      _ ≤ Real.exp (t * M R) * (ρ ^ (T R).card * Zs +
          a * ∑ k ∈ T R, ρ ^ ((T R).filter (· < k)).card * ((η₁ R + η₂ R) * Zs + Eb)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Real.exp_pos _).le
          · exact mul_le_mul_of_nonneg_left hZu (pow_nonneg hρpos.le _)
          · refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) ha0
            exact mul_le_mul_of_nonneg_left (hDc k hk) (pow_nonneg hρpos.le _)
      _ = _ := by
          rw [← Finset.sum_mul, sum_rank_pow_eq_geom]
          ring
  have hglue := hng g₁ g₂ g₃ g₄
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρpos 4
  have hch' : ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
        if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R then 1 else 0) ≤
      Real.exp (t * M R) * (ρ ^ (T R).card + a * (η₁ R + η₂ R) *
        ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 * Zs +
        Real.exp (t * M R) * (a * ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 * Eb := by
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, le_div_iff₀ hρ4]
    linarith
  calc _ = ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (fun k q => ivHit n X₁ X₃ u k q) (ivScaleSet (L R)) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => fourCurrentReRootedFewSum_eq_wInt G _ _ _ _ _ _ _ _ _ _ _ _
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n}, wInt (w u) (fun q =>
          if ((hitPattern (blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R)) (T R) q).card : ℝ) <
            M R then 1 else 0) :=
        Finset.sum_le_sum fun u _ =>
          wInt_mono (hw0 u) (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            (summable_mul_of_abs_le (hw u) (hw0 u) fun ω => abs_ite_one_zero_le _)
            fun q => ite_card_lt_le_block _ (b R) (T R) (ivScaleSet (L R)) (hb R) (hd R) (M R) q
    _ ≤ ∑ u : {v // v ∈ boxFinset 4 n},
          (wInt (w u) (fun q => if ((hitPattern (Ev R n X₁ X₃ u) (T R) q).card : ℝ) < M R
              then 1 else 0) +
            ∑ j ∈ T R, wInt (w u) (fun q => if Ev R n X₁ X₃ u j q ∧
              ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q then 1 else 0)) :=
        Finset.sum_le_sum fun u _ => wInt_count_lt_le_glue (hw u) (hw0 u) _ _ (T R) (M R)
    _ ≤ _ := by
        rw [Finset.sum_add_distrib]
        change _ ≤ _ * Zs + _ * Eb
        rw [add_mul]
        linarith [hch', hglue]

theorem exists_reRootedClusteringAdd_of_blockEv_clean {L : ℕ → ℕ} {T : ℕ → Finset ℕ}
    {b : ℕ → ℕ → Finset ℕ} {Ev : IvEventFamily} {rlo ρout : ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (L R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) {η₁ η₂ γ : ℕ → ℝ} (hη₁ : ∀ R, 0 ≤ η₁ R)
    (hη₂ : ∀ R, 0 ≤ η₂ R) (hγ : ∀ R, 0 ≤ γ R) (hη₁t : Tendsto η₁ atTop (nhds 0))
    (hη₂t : Tendsto η₂ atTop (nhds 0)) (hγt : Tendsto γ atTop (nhds 0))
    {E : (R n : ℕ) → (x₁ x₂ x₃ x₄ : Site 4) → ℝ} {η' : ℕ → ℝ} (hη' : ∀ R, 0 ≤ η' R)
    (hη't : Tendsto η' atTop (nhds 0))
    (h₁ : InfVol4EvHitDeficitAdd L T Ev c₀ η₁ E) (h₂ : InfVol4EvOuterMixingClean L T Ev rlo ρout η₂)
    (hg : InfVol4BlockGlue L T b Ev γ) :
    ∃ M ε K : ℕ → ℝ, (∀ R, 0 < M R) ∧ Tendsto M atTop atTop ∧ (∀ R, 0 ≤ ε R) ∧
      Tendsto ε atTop (nhds 0) ∧ (∀ R, 0 ≤ K R) ∧ Tendsto (fun R => K R * η' R) atTop (nhds 0) ∧
      InfVol4ReRootedClusteringAdd L M ε K E := by
  set η : ℕ → ℝ := fun R => η₁ R + η₂ R with hηdef
  have hη : ∀ R, 0 ≤ η R := fun R => add_nonneg (hη₁ R) (hη₂ R)
  have hηt : Tendsto η atTop (nhds 0) := by simpa using hη₁t.add hη₂t
  set ρ := 1 - c₀ * (1 - Real.exp (-1)) with hρ
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  have hρ0 : 0 < ρ := by nlinarith
  have hρ1 : ρ < 1 := by nlinarith
  have hρ4 : 0 < ρ ^ 4 := pow_pos hρ0 4
  set f : ℕ → ℝ := fun R => ρ ^ (T R).card + η R / c₀ + η' R with hf
  have hf0 : ∀ R, 0 < f R := fun R => by
    have := hη R
    have : 0 ≤ η R / c₀ := div_nonneg this hc₀.le
    have := pow_pos hρ0 (T R).card
    have := hη' R
    simp only [hf]; linarith
  have hft : Tendsto f atTop (nhds 0) := by
    have h1 : Tendsto (fun R => ρ ^ (T R).card) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp hTt
    have h2 : Tendsto (fun R => η R / c₀) atTop (nhds 0) := by
      simpa using hηt.div_const c₀
    simpa [hf] using (h1.add h2).add hη't
  set g : ℕ → ℝ := fun R => Real.sqrt (f R) with hg'
  have hg0 : ∀ R, 0 < g R := fun R => Real.sqrt_pos.2 (hf0 R)
  have hgsq : ∀ R, g R ^ 2 = f R := fun R => Real.sq_sqrt (hf0 R).le
  have hgt : Tendsto g atTop (nhds 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hft
    rw [Real.sqrt_zero] at this
    exact this
  set M : ℕ → ℝ := fun R => max 1 (Real.log (g R)⁻¹) with hM
  have hX0 : ∀ R, 0 ≤ Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) := fun R => by
    have := hη R
    have ha : 0 ≤ 1 - Real.exp (-1) := by linarith
    simp only [hηdef] at *
    positivity
  have ha0 : 0 ≤ 1 - Real.exp (-1) := by linarith
  refine ⟨M, fun R => Real.exp (1 * M R) * (ρ ^ (T R).card +
      (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4 +
        γ R, fun R => Real.exp (1 * M R) * ((1 - Real.exp (-1)) *
          ∑ i ∈ Finset.range (T R).card, ρ ^ i) / ρ ^ 4,
    fun R => lt_of_lt_of_le one_pos (le_max_left _ _), ?_, fun R => ?_, ?_, fun R => ?_, ?_,
    infVol4ReRootedClusteringAdd_of_blockEv_clean hord hb hd hc₀.le hc₁ zero_le_one M h₁ h₂ hg⟩
  · have hg'' : Tendsto g atTop (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_iff.2 ⟨hgt, Eventually.of_forall hg0⟩
    have hlog : Tendsto (fun R => Real.log (g R)⁻¹) atTop atTop :=
      Real.tendsto_log_atTop.comp hg''.inv_tendsto_nhdsGT_zero
    exact tendsto_atTop_mono (fun R => le_max_right _ _) hlog
  · exact add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)
  · have hup : Tendsto (fun R => (Real.exp 1 * f R + g R) / ρ ^ 4 + γ R) atTop (nhds 0) := by
      simpa using (((hft.const_mul (Real.exp 1)).add hgt).div_const (ρ ^ 4)).add hγt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => add_nonneg (div_nonneg (hX0 R) hρ4.le) (hγ R)) fun R => ?_
    have hmain : Real.exp (1 * M R) * (ρ ^ (T R).card +
        (1 - Real.exp (-1)) * (η₁ R + η₂ R) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤
        Real.exp 1 * f R + g R :=
      calc _ ≤ Real.exp (M R) * (ρ ^ (T R).card + η R / c₀) := mixingError_le hc₀ hc₁ (hη R) _
        _ ≤ Real.exp (M R) * f R := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            simp only [hf]; linarith [hη' R]
        _ = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]
    have := div_le_div_of_nonneg_right hmain hρ4.le
    linarith
  · exact div_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i))) hρ4.le
  · have hup : Tendsto (fun R => (Real.exp 1 * f R + g R) / (c₀ * ρ ^ 4)) atTop (nhds 0) := by
      simpa using ((hft.const_mul (Real.exp 1)).add hgt).div_const (c₀ * ρ ^ 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun R => mul_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le
        (mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i))) hρ4.le) (hη' R))
      fun R => ?_
    have hgeom := one_sub_mul_geom_le_one hρ0.le (T R).card
    have hS : (1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i ≤ 1 / c₀ := by
      rw [le_div_iff₀ hc₀]
      have h1ρ : 1 - ρ = c₀ * (1 - Real.exp (-1)) := by rw [hρ]; ring
      rw [h1ρ] at hgeom
      linarith
    have hfη : η' R ≤ f R := by
      have := hη R
      have := div_nonneg this hc₀.le
      have := pow_pos hρ0 (T R).card
      simp only [hf]; linarith
    have hmain : Real.exp (M R) * f R ≤ Real.exp 1 * f R + g R := by
      calc Real.exp (M R) * f R = Real.exp (max 1 (Real.log (g R)⁻¹)) * g R ^ 2 := by rw [hgsq]
        _ ≤ Real.exp 1 * g R ^ 2 + g R := exp_max_log_inv_mul_sq_le (hg0 R)
        _ = Real.exp 1 * f R + g R := by rw [hgsq]
    have hSn : 0 ≤ (1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i :=
      mul_nonneg ha0 (Finset.sum_nonneg fun i _ => pow_nonneg hρ0.le i)
    calc Real.exp (1 * M R) * ((1 - Real.exp (-1)) * ∑ i ∈ Finset.range (T R).card, ρ ^ i) /
          ρ ^ 4 * η' R
        ≤ Real.exp (M R) * (1 / c₀) / ρ ^ 4 * f R := by
          rw [one_mul]
          have h1 : Real.exp (M R) * ((1 - Real.exp (-1)) *
              ∑ i ∈ Finset.range (T R).card, ρ ^ i) ≤ Real.exp (M R) * (1 / c₀) :=
            mul_le_mul_of_nonneg_left hS (Real.exp_pos _).le
          have h2 := div_le_div_of_nonneg_right h1 hρ4.le
          exact mul_le_mul h2 hfη (hη' R) (by positivity)
      _ = Real.exp (M R) * f R / (c₀ * ρ ^ 4) := by field_simp
      _ ≤ (Real.exp 1 * f R + g R) / (c₀ * ρ ^ 4) :=
          div_le_div_of_nonneg_right hmain (by positivity)


end AdditiveChain

/-! ## D. Five-point good points and the block-summed bad weight -/

section FivePoint

/-- A **5-point good predicate** on lattice sites `(x₁, x₂, x₃, x₄, u)`, block-independent
(the arity of P35-C17a's `GoodHarnack4`). -/
abbrev IvGoodPoint5 : Type := (R n : ℕ) → (x₁ x₂ x₃ x₄ u : Site 4) → Prop

open Classical in
/-- **Named Prop (5-point form of P35-C10a-L): wide first moment from below on good points.** -/
def InfVol4WideFirstMomentLower5 (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint5) (β : ℕ → ℕ → ℝ) (c : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            firstMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) (c * β R j) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

open Classical in
/-- **Named Prop (5-point form of P35-C10a-U): wide second moment from above on good points.** -/
def InfVol4WideSecondMomentUpper5 (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (Good : IvGoodPoint5) (β : ℕ → ℕ → ℝ) (C : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            secondMomentBad (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u)
              (ivWideShellCount n u (b R j) (rlo R j) (rhi R j)) (C * β R j ^ 2) else 0) ≤
        η R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- The box two-point function `⟨σ_a σ_b⟩_{B_n}` on lattice sites (`0` off the box). -/
noncomputable def ivCorrT (n : ℕ) (a b : Site 4) : ℝ :=
  if h : a ∈ boxFinset 4 n ∧ b ∈ boxFinset 4 n then ivCorr n ⟨a, h.1⟩ ⟨b, h.2⟩ else 0

lemma ivCorrT_nonneg (n : ℕ) (a b : Site 4) : 0 ≤ ivCorrT n a b := by
  unfold ivCorrT
  split_ifs
  · exact ivCorr_nonneg n _ _
  · exact le_rfl

lemma ivCorrT_eq {n : ℕ} {a : Site 4} (ha : a ∈ boxFinset 4 n) (u : {v // v ∈ boxFinset 4 n}) :
    ivCorrT n a u.1 = ivCorr n ⟨a, ha⟩ u := by
  unfold ivCorrT
  simp only [ha, u.2, and_self, dite_true]

open Classical in
/-- The **bad tree weight** of a quadruple in `B_n`: `Σ_{u not good} Π_i ⟨σ_{x_i} σ_u⟩_{B_n}`. -/
noncomputable def ivBadTree5 (Good : IvGoodPoint5) (R n : ℕ) (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ∑ u : {v // v ∈ boxFinset 4 n}, if Good R n x₁ x₂ x₃ x₄ u.1 then 0 else
    ivCorrT n x₁ u.1 * ivCorrT n x₂ u.1 * ivCorrT n x₃ u.1 * ivCorrT n x₄ u.1

lemma ivBadTree5_nonneg (Good : IvGoodPoint5) (R n : ℕ) (x₁ x₂ x₃ x₄ : Site 4) :
    0 ≤ ivBadTree5 Good R n x₁ x₂ x₃ x₄ := by
  classical
  unfold ivBadTree5
  refine Finset.sum_nonneg fun u _ => ?_
  split_ifs
  · exact le_rfl
  · have := ivCorrT_nonneg n x₁ u.1; have := ivCorrT_nonneg n x₂ u.1
    have := ivCorrT_nonneg n x₃ u.1; have := ivCorrT_nonneg n x₄ u.1
    positivity

open Classical in
/-- **Named Prop (P35-C17c (a)): block-summed bad weight.** Eventually in `R`, eventually in `n`:
`Σ_{x₁..x₄ ∈ B_{2R}, L-separated} Σ_{u not good} Π_i ⟨σ_{x_i} σ_u⟩_{B_n} ≤ η' R · m₂(R)²`.
The content is `η' → 0`. -/
def InfVol4BlockBadWeight5 (L : ℕ → ℕ) (Good : IvGoodPoint5) (η' : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop,
    ∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0) ≤
      η' R * ivBlockM2 R ^ 2

/-- The empty current sum `Z(∅)` of `B_n` at `β_c(4)`. -/
noncomputable abbrev ivZ0 (n : ℕ) : ℝ :=
  currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅

/-- `Z_u[1] = Z(∅)⁴ Π_i ⟨σ_{x_i} σ_u⟩_{B_n}` on lattice sites. -/
lemma wInt_ivRW_one_eq_corrT {n : ℕ} {x₁ x₂ x₃ x₄ : Site 4} (h₁ : x₁ ∈ boxFinset 4 n)
    (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n)
    (u : {v // v ∈ boxFinset 4 n}) :
    wInt (ivRW n ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ u) (fun _ => 1) =
      ivZ0 n ^ 4 * (ivCorrT n x₁ u.1 * ivCorrT n x₂ u.1 * ivCorrT n x₃ u.1 * ivCorrT n x₄ u.1) := by
  rw [wInt_ivRW_one_eq_prod, ivCorrT_eq h₁, ivCorrT_eq h₂, ivCorrT_eq h₃, ivCorrT_eq h₄,
    Fin.prod_univ_four]
  rfl

open Classical in
/-- **5-point split with an additive error (P35-C17c (a)).** The 5-point wide moment Props give
the wide-shell hit deficit with `η = c₀ (η_L + η_U)` and the additive error
`c₀ Z(∅)⁴ · ivBadTree5` (the bad points enter with their full tree weight). -/
theorem evHitDeficitAdd_of_five {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ}
    {rlo rhi : ℕ → ℕ → ℕ} {Good : IvGoodPoint5} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j)
    {c C c₀ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₀0 : 0 ≤ c₀) (hc₀ : c₀ ≤ c ^ 2 / C)
    {ηL ηU : ℕ → ℝ}
    (hlow : InfVol4WideFirstMomentLower5 L T b rlo rhi Good β c ηL)
    (hup : InfVol4WideSecondMomentUpper5 L T b rlo rhi Good β C ηU) :
    InfVol4EvHitDeficitAdd L T (ivWideShellEv b rlo rhi) c₀ (fun R => c₀ * (ηL R + ηU R))
      (fun R n x₁ x₂ x₃ x₄ => c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁ x₂ x₃ x₄)) := by
  filter_upwards [hlow, hup] with R hR hR' x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep, hR' x₁ x₂ x₃ x₄ hsep] with n hn hn' h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set w := fun u => ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u
  set X := fun u => ivWideShellCount n u (b R j) (rlo R j) (rhi R j)
  have hw : ∀ u, Summable (w u) := fun u => summable_reRootedWeight G _ _ _ _ _ _ _ _ u
  have hw0 : ∀ u, ∀ q, 0 ≤ w u q := fun u =>
    reRootedWeight_nonneg G betaC_four_pos.le hJ _ _ _ _ _ _ u
  have hpt : ∀ u, max 0 (c₀ * wInt (w u) (fun _ => 1) -
        wInt (w u) (fun q => if ivWideShellEv b rlo rhi R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j q
          then 1 else 0)) ≤
      c₀ * ((if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
          firstMomentBad (w u) (X u) (c * β R j) else 0) +
        (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
          secondMomentBad (w u) (X u) (C * β R j ^ 2) else 0)) +
      c₀ * (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else wInt (w u) (fun _ => 1)) := by
    intro u
    have hD := hitDeficit_le_momentRatioBad (hw u) (hw0 u)
      (ivWideShellCount_nonneg n u (b R j) (rlo R j) (rhi R j))
      (ivWideShellCount_le n u (b R j) (rlo R j) (rhi R j)) hc₀0
      (f := fun q => if ivWideShellEv b rlo rhi R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j q then 1 else 0)
      fun q => by
        simp only [ivWideShellEv]
        by_cases hq : 0 < ivWideShellCount n u (b R j) (rlo R j) (rhi R j) q <;> simp [hq]
    by_cases hg : Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1
    · simp only [hg, ite_true, mul_zero, add_zero]
      have hm := momentRatioBad_le_first_add_second (hw u) (hw0 u)
        (ivWideShellCount_nonneg n u (b R j) (rlo R j) (rhi R j))
        (ivWideShellCount_le n u (b R j) (rlo R j) (rhi R j)) hc hC (hβ R j) hc₀
      exact hD.trans (mul_le_mul_of_nonneg_left hm hc₀0)
    · simp only [hg, ite_false, mul_zero, add_zero, zero_add]
      refine max_le (mul_nonneg hc₀0 (wInt_nonneg (hw0 u) fun _ => zero_le_one)) ?_
      have := wInt_nonneg (hw0 u)
        (f := fun q => if ivWideShellEv b rlo rhi R n ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u j q then
          (1 : ℝ) else 0) fun q => by split_ifs <;> norm_num
      linarith
  refine (Finset.sum_le_sum fun u _ => hpt u).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hb : ∑ u : {v // v ∈ boxFinset 4 n},
      (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then 0 else wInt (w u) (fun _ => 1)) =
      ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 := by
    unfold ivBadTree5
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs
    · simp
    · exact wInt_ivRW_one_eq_corrT h₁ h₂ h₃ h₄ u
  rw [hb]
  have e₁ := hn h₁ h₂ h₃ h₄ j hj
  have e₂ := hn' h₁ h₂ h₃ h₄ j hj
  have : c₀ * (∑ u : {v // v ∈ boxFinset 4 n},
      (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then firstMomentBad (w u) (X u) (c * β R j) else 0) +
      ∑ u : {v // v ∈ boxFinset 4 n},
      (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
        secondMomentBad (w u) (X u) (C * β R j ^ 2) else 0)) ≤
      c₀ * (ηL R + ηU R) * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ := by
    rw [mul_assoc, add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add e₁ e₂) hc₀0
  linarith

end FivePoint

/-! ## E. The summed improved tree bound -/

section SummedTree

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Improved tree bound with an additive error (finite graphs).** If
`Z[C₁ ∩ C₂ ≠ ∅] ≤ a · Z[#(C₁ ∩ C₂)] + D` then `-U₄ ≤ 2a · T + 2D / Z(∅)⁴`. -/
theorem neg_ursell4_le_of_cluster_add {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ : V) {a D : ℝ}
    (hcl : fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ ≤
      a * fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ + D) :
    -ursell4 G β J x₁ x₂ x₃ x₄ ≤
      2 * a * treeDiagram G β J x₁ x₂ x₃ x₄ + 2 * D / currentSum G β J ∅ ^ 4 := by
  set Z0 := currentSum G β J ∅
  have hZ4 : 0 < Z0 ^ 4 := pow_pos (currentSum_empty_pos G β J) 4
  have hswitch := ursell4_mul_Z_sq_eq_neg_two_sourcePairConnSum G β J x₁ x₂ x₃ x₄
  have hdec := adc_four_current_decoupling_le G hβ hJ x₁ x₂ x₃ x₄
  have hcard := fourCurrentIntersectionCardSum_eq_treeGraph G β J x₁ x₂ x₃ x₄
  have hmul : -ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4 ≤
      (2 * a * treeDiagram G β J x₁ x₂ x₃ x₄) * Z0 ^ 4 + 2 * D := by
    have hZ2 : 0 ≤ Z0 ^ 2 := sq_nonneg _
    calc -ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4
        = 2 * (sourcePairConnSum G β J (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ * Z0 ^ 2) := by
          have : ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4 =
              (ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 2) * Z0 ^ 2 := by ring
          rw [neg_mul, this, hswitch]; ring
      _ ≤ 2 * fourCurrentClusterIntersectSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ := by
          linarith
      _ ≤ 2 * (a * fourCurrentIntersectionCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅
            x₁ x₃ + D) := by linarith
      _ = (2 * a * treeDiagram G β J x₁ x₂ x₃ x₄) * Z0 ^ 4 + 2 * D := by
          rw [hcard]; unfold treeDiagram; ring
  rw [← sub_nonneg] at hmul ⊢
  have : (2 * a * treeDiagram G β J x₁ x₂ x₃ x₄ + 2 * D / Z0 ^ 4 -
      -ursell4 G β J x₁ x₂ x₃ x₄) * Z0 ^ 4 =
      (2 * a * treeDiagram G β J x₁ x₂ x₃ x₄) * Z0 ^ 4 + 2 * D -
        -ursell4 G β J x₁ x₂ x₃ x₄ * Z0 ^ 4 := by
    have hZ0 : Z0 ^ 4 ≠ 0 := hZ4.ne'
    rw [sub_mul, add_mul, div_mul_cancel₀ _ hZ0]
  rw [← this] at hmul
  exact nonneg_of_mul_nonneg_left hmul hZ4

/-- The box approximant `-U₄^{B_n}` of the infinite-volume `-U₄`, as a function of `n`
(the integrals of the free box measures, so that it is defined for every `n`). -/
noncomputable def ivBoxNegU4 (x₁ x₂ x₃ x₄ : Site 4) (n : ℕ) : ℝ :=
  -(∫ ω, spinProd (quadSrc x₁ x₂ x₃ x₄) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4))) -
      (∫ ω, spinProd (pairSrc x₁ x₂) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
        (∫ ω, spinProd (pairSrc x₃ x₄) ω
          ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) -
      (∫ ω, spinProd (pairSrc x₁ x₃) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
        (∫ ω, spinProd (pairSrc x₂ x₄) ω
          ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) -
      (∫ ω, spinProd (pairSrc x₁ x₄) ω
        ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
        (∫ ω, spinProd (pairSrc x₂ x₃) ω
          ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))))

lemma tendsto_ivBoxNegU4 (x₁ x₂ x₃ x₄ : Site 4) :
    Tendsto (ivBoxNegU4 x₁ x₂ x₃ x₄) atTop (𝓝 (-ivUrsell4 x₁ x₂ x₃ x₄)) := by
  unfold ivUrsell4
  exact (((((tendsto_box_fourPt x₁ x₂ x₃ x₄).sub ((tendsto_box_twoPt x₁ x₂).mul
    (tendsto_box_twoPt x₃ x₄))).sub ((tendsto_box_twoPt x₁ x₃).mul
    (tendsto_box_twoPt x₂ x₄))).sub ((tendsto_box_twoPt x₁ x₄).mul
    (tendsto_box_twoPt x₂ x₃)))).neg

lemma ivBoxNegU4_eq {n : ℕ} {x₁ x₂ x₃ x₄ : Site 4} (h₁ : x₁ ∈ boxFinset 4 n)
    (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n) :
    ivBoxNegU4 x₁ x₂ x₃ x₄ n = -ursell4 (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ := by
  unfold ivBoxNegU4
  rw [integral_freeMeasure_spinProd_quadSrc h₁ h₂ h₃ h₄,
    integral_freeMeasure_spinProd_pairSrc h₁ h₂, integral_freeMeasure_spinProd_pairSrc h₃ h₄,
    integral_freeMeasure_spinProd_pairSrc h₁ h₃, integral_freeMeasure_spinProd_pairSrc h₂ h₄,
    integral_freeMeasure_spinProd_pairSrc h₁ h₄, integral_freeMeasure_spinProd_pairSrc h₂ h₃]
  rfl

open Classical in
/-- **Named shape (block-summed improved tree bound).** Eventually in `R`,
`Σ_{L-separated x ∈ B_{2R}⁴} -U₄(x) ≤ A R · Σ_{L-separated} T(x) + Q R`. -/
def InfVol4SummedTreeDiagram (L : ℕ → ℕ) (A Q : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop,
    ∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1 else 0) ≤
      A R * (∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1 else 0)) +
        Q R

open Classical in
/-- **Summed tree bound from additive clustering and the block-summed bad weight.** With the
hit-deficit error `E = c₀ Z(∅)⁴ · badTree₅`, `InfVol4ReRootedClusteringAdd L M ε K E` and
`InfVol4BlockBadWeight5 L Good η'` give
`InfVol4SummedTreeDiagram L (2(ε + 1/M)) (2 c₀ K η' m₂²)`. -/
theorem summedTree_of_clusteringAdd {L : ℕ → ℕ} {M ε K η' : ℕ → ℝ} {Good : IvGoodPoint5}
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hM : ∀ R, 0 < M R) (hε : ∀ R, 0 ≤ ε R) (hK : ∀ R, 0 ≤ K R)
    (hcl : InfVol4ReRootedClusteringAdd L M ε K
      (fun R n x₁ x₂ x₃ x₄ => c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁ x₂ x₃ x₄)))
    (hbad : InfVol4BlockBadWeight5 L Good η') :
    InfVol4SummedTreeDiagram L (fun R => 2 * (ε R + 1 / M R))
      (fun R => 2 * c₀ * K R * η' R * ivBlockM2 R ^ 2) := by
  filter_upwards [hcl, hbad] with R hR hbR
  set B := {v // v ∈ boxFinset 4 (2 * R)}
  set a := ε R + 1 / M R
  have ha : 0 ≤ a := add_nonneg (hε R) (by have := hM R; positivity)
  have hkc : 0 ≤ 2 * c₀ * K R := by have := hK R; positivity
  -- per quadruple, eventually in `n`
  have hq : ∀ x₁ x₂ x₃ x₄ : B, ∀ᶠ n : ℕ in atTop,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0) ≤
        2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0) := by
    intro x₁ x₂ x₃ x₄
    by_cases hs : IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1
    · filter_upwards [hR x₁ x₂ x₃ x₄ hs, eventually_ge_atTop (2 * R)] with n hn hnR
      have hm : ∀ x : B, x.1 ∈ boxFinset 4 n := fun x => boxFinset_mono hnR x.2
      simp only [hs, ite_true]
      set G := graphS 4 (boxFinset 4 n)
      have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
        unitEdgeCoupling_nonneg G e
      have hle := fourCurrentClusterIntersectSum_le_reRooted G betaC_four_pos.le hJ
        (pairSrc ⟨x₁.1, hm x₁⟩ ⟨x₂.1, hm x₂⟩) ∅ (pairSrc ⟨x₃.1, hm x₃⟩ ⟨x₄.1, hm x₄⟩) ∅
        (ivScaleSet (L R)) (fun u k => ivAnnulus n u.1 k)
        (fun u _ _ hjj => ivAnnulus_disjoint n u.1 hjj) (hM R) ⟨x₁.1, hm x₁⟩ ⟨x₃.1, hm x₃⟩
      have hc := hn (hm x₁) (hm x₂) (hm x₃) (hm x₄)
      have hD := neg_ursell4_le_of_cluster_add G betaC_four_pos.le hJ
        ⟨x₁.1, hm x₁⟩ ⟨x₂.1, hm x₂⟩ ⟨x₃.1, hm x₃⟩ ⟨x₄.1, hm x₄⟩ (a := a)
        (D := K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1)))
        (by simp only [a, add_mul]; linarith)
      have hZ4 : 0 < ivZ0 n ^ 4 := pow_pos (currentSum_empty_pos G _ _) 4
      have hDe : 2 * (K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1))) /
          currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅ ^ 4 =
          2 * c₀ * K R * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 := by
        change _ / ivZ0 n ^ 4 = _
        rw [show 2 * (K R * (c₀ * (ivZ0 n ^ 4 * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1))) =
          (2 * c₀ * K R * ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1) * ivZ0 n ^ 4 by ring,
          mul_div_cancel_right₀ _ hZ4.ne']
      rw [hDe] at hD
      rw [ivBoxNegU4_eq (hm x₁) (hm x₂) (hm x₃) (hm x₄)]
      have htr := box_treeDiagram_le_ivTree (hm x₁) (hm x₂) (hm x₃) (hm x₄)
      have h2a : 0 ≤ 2 * a := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htr h2a]
    · exact Eventually.of_forall fun n => by
        simp only [hs, ite_false, mul_zero, add_zero, le_refl]
  have hall : ∀ᶠ n : ℕ in atTop, ∀ x₁ x₂ x₃ x₄ : B,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0) ≤
        2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0) :=
    eventually_all.2 fun x₁ => eventually_all.2 fun x₂ => eventually_all.2 fun x₃ =>
      eventually_all.2 fun x₄ => hq x₁ x₂ x₃ x₄
  have hlim : Tendsto (fun n => ∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
      (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivBoxNegU4 x₁.1 x₂.1 x₃.1 x₄.1 n else 0))
      atTop (𝓝 (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
        (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1
          else 0))) := by
    refine tendsto_finsetSum _ fun x₁ _ => tendsto_finsetSum _ fun x₂ _ =>
      tendsto_finsetSum _ fun x₃ _ => tendsto_finsetSum _ fun x₄ _ => ?_
    by_cases hs : IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1
    · simp only [hs, ite_true]; exact tendsto_ivBoxNegU4 _ _ _ _
    · simp only [hs, ite_false]; exact tendsto_const_nhds
  refine le_of_tendsto hlim ?_
  filter_upwards [hall, hbR] with n hn hbn
  calc _ ≤ ∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
        (2 * a * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1
          else 0) +
        2 * c₀ * K R * (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
          ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0)) :=
        Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
          Finset.sum_le_sum fun x₃ _ => Finset.sum_le_sum fun x₄ _ => hn x₁ x₂ x₃ x₄
    _ = 2 * a * (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1 else 0)) +
        2 * c₀ * K R * (∑ x₁ : B, ∑ x₂ : B, ∑ x₃ : B, ∑ x₄ : B,
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
            ivBadTree5 Good R n x₁.1 x₂.1 x₃.1 x₄.1 else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hbn hkc
        simp only [a] at this ⊢
        linarith

end SummedTree

/-! ## F. The summed cumulant bound and the summed-tree Wick limit -/

section SummedWick

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The block `B_{2R}` as a type. -/
abbrev IvBlk (R : ℕ) : Type := {v // v ∈ boxFinset 4 (2 * R)}

/-- The sup-distance on `B_{2R}`. -/
abbrev ivBlkDist (R : ℕ) : IvBlk R → IvBlk R → ℕ := fun a b => supDist a.1 b.1

/-- **Split cumulant bound from a summed tree bound.** If the `L`-separated quadruples satisfy
`Σ_sep -U₄ ≤ A Σ_sep T + Q` (`A ≥ 0`) and rows satisfy the ball bound `nb`, then
`Σ_{x ∈ B⁴} -U₄(x) ≤ A Σ'_u row⁴ + 12 nb Σ'_u row³ + Q`. -/
theorem iv_block_cumulant_le_of_summed (R L : ℕ) {A Q nb : ℝ} (hA : 0 ≤ A)
    (hsum : ∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
        (if IvSeparated4 L x₁.1 x₂.1 x₃.1 x₄.1 then -ivUrsell4 x₁.1 x₂.1 x₃.1 x₄.1 else 0) ≤
      A * (∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          (if IvSeparated4 L x₁.1 x₂.1 x₃.1 x₄.1 then ivTree x₁.1 x₂.1 x₃.1 x₄.1 else 0)) + Q)
    (hrow : ∀ (u : Site 4) (a : {v // v ∈ boxFinset 4 (2 * R)}),
      ∑ b ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 (2 * R)}).filter
        (fun b => supDist a.1 b.1 < L), Gc (u - b.1) ≤ nb)
    (h3 : Summable fun u => ivRow R u ^ 3) :
    ∑ a : {v // v ∈ boxFinset 4 (2 * R)}, ∑ b : {v // v ∈ boxFinset 4 (2 * R)},
      ∑ c : {v // v ∈ boxFinset 4 (2 * R)}, ∑ d : {v // v ∈ boxFinset 4 (2 * R)},
        -ivUrsell4 a.1 b.1 c.1 d.1 ≤
      A * ∑' u, ivRow R u ^ 4 + 12 * nb * ∑' u, ivRow R u ^ 3 + Q := by
  -- pointwise split
  have hpt : ∀ a b c d : IvBlk R, -ivUrsell4 a.1 b.1 c.1 d.1 ≤
      (if IvSeparated4 L a.1 b.1 c.1 d.1 then -ivUrsell4 a.1 b.1 c.1 d.1 else 0) +
        2 * (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1) := by
    intro a b c d
    have hb := neg_ivUrsell4_bounds a.1 b.1 c.1 d.1
    have ht := ivTree_nonneg a.1 b.1 c.1 d.1
    by_cases h4s : Separated4 (ivBlkDist R) L a b c d
    · have hiv : IvSeparated4 L a.1 b.1 c.1 d.1 := ivSeparated4_of_separated4 h4s
      simp only [hiv, h4s, ite_true]; linarith
    · by_cases hiv : IvSeparated4 L a.1 b.1 c.1 d.1
      · simp only [hiv, h4s, ite_true, ite_false]; linarith
      · simp only [hiv, h4s, ite_false]; linarith
  -- the row identities
  have hrowg : ∀ u : Site 4, ∑ v : IvBlk R, Gc (u - v.1) = ivRow R u := fun u =>
    Finset.sum_coe_sort (boxFinset 4 (2 * R)) (fun x => Gc (u - x))
  have hrow4 : ∀ u : Site 4, ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
      ivTreeTerm a.1 b.1 c.1 d.1 u = ivRow R u ^ 4 := by
    intro u
    rw [← hrowg]
    unfold ivTreeTerm
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hTs : ∀ a b c d : IvBlk R,
      Summable (fun u => ivTreeTerm a.1 b.1 c.1 d.1 u) := fun a b c d => by
    unfold ivTreeTerm; exact ivTree_summable a.1 b.1 c.1 d.1
  have hall : ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R, ivTree a.1 b.1 c.1 d.1 =
      ∑' u, ivRow R u ^ 4 :=
    calc _ = ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
          ∑' u, ivTreeTerm a.1 b.1 c.1 d.1 u := by
          unfold ivTree ivTreeTerm; rfl
      _ = ∑' u, ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
          ivTreeTerm a.1 b.1 c.1 d.1 u :=
        sum4_tsum_comm (V := IvBlk R) (fun a b c d u => ivTreeTerm a.1 b.1 c.1 d.1 u) hTs
      _ = _ := tsum_congr hrow4
  have hsepT : ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
      (if IvSeparated4 L a.1 b.1 c.1 d.1 then ivTree a.1 b.1 c.1 d.1 else 0) ≤
      ∑' u, ivRow R u ^ 4 := by
    rw [← hall]
    refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
    split_ifs
    · exact le_rfl
    · exact ivTree_nonneg _ _ _ _
  have hF : ∀ a b c d : IvBlk R, Summable fun u =>
      if Separated4 (ivBlkDist R) L a b c d then (0 : ℝ) else ivTreeTerm a.1 b.1 c.1 d.1 u := by
    intro a b c d
    split_ifs
    · exact summable_zero
    · exact ivTree_summable a.1 b.1 c.1 d.1
  have hnear : ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
      (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1) ≤
      6 * nb * ∑' u, ivRow R u ^ 3 := by
    have hc : ∀ a b c d : IvBlk R,
        (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1) =
          ∑' u, (if Separated4 (ivBlkDist R) L a b c d then (0 : ℝ) else
            ivTreeTerm a.1 b.1 c.1 d.1 u) := by
      intro a b c d
      split_ifs
      · exact tsum_zero.symm
      · rfl
    simp only [hc]
    rw [sum4_tsum_comm (V := IvBlk R) (fun a b c d u =>
      if Separated4 (ivBlkDist R) L a b c d then (0 : ℝ) else ivTreeTerm a.1 b.1 c.1 d.1 u) hF,
      ← Summable.tsum_mul_left _ h3]
    refine Summable.tsum_le_tsum (fun u => ?_)
      (summable_sum fun a _ => summable_sum fun b _ => summable_sum fun c _ =>
        summable_sum fun d _ => hF a b c d) (h3.mul_left _)
    have hg0 : ∀ v : IvBlk R, 0 ≤ Gc (u - v.1) := fun v => Gc_nonneg _
    have := near_quadruple_sum_le_of_ball (ivBlkDist R) L hg0 (fun a => hrow u a)
    rw [hrowg] at this
    exact this
  have hnear0 : 0 ≤ ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
      (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      Finset.sum_nonneg fun d _ => by split_ifs; exacts [le_rfl, ivTree_nonneg _ _ _ _]
  calc _ ≤ ∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
        ((if IvSeparated4 L a.1 b.1 c.1 d.1 then -ivUrsell4 a.1 b.1 c.1 d.1 else 0) +
          2 * (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => hpt a b c d
    _ = (∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
          (if IvSeparated4 L a.1 b.1 c.1 d.1 then -ivUrsell4 a.1 b.1 c.1 d.1 else 0)) +
        2 * (∑ a : IvBlk R, ∑ b : IvBlk R, ∑ c : IvBlk R, ∑ d : IvBlk R,
          (if Separated4 (ivBlkDist R) L a b c d then 0 else ivTree a.1 b.1 c.1 d.1)) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left hsepT hA
        linarith

/-- **Headline (summed tree input):** under `InfVol4SummedTreeDiagram L A (ζ m₂²)` with
`A ≥ 0`, `A → 0`, `ζ → 0` and `(2L_R+1)² / (R+1) → 0`, the normalised Wick deviation of the block
spin `T_R = Σ_{x ∈ B_{2R}} σ_x` in the critical infinite-volume free state tends to `0`, and
`m₂ → ∞`. -/
theorem adc_4d_block_wick_of_summedTree (L : ℕ → ℕ) {A ζ : ℕ → ℝ} (hA0 : ∀ R, 0 ≤ A R)
    (hT : InfVol4SummedTreeDiagram L A (fun R => ζ R * ivBlockM2 R ^ 2))
    (hL : Tendsto (fun R : ℕ => (2 * (L R : ℝ) + 1) ^ 2 / ((R : ℝ) + 1)) atTop (𝓝 0))
    (hA : Tendsto A atTop (𝓝 0)) (hζ : Tendsto ζ atTop (𝓝 0)) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  obtain ⟨Kb, hKb, hballG⟩ := Gc_ball_le
  obtain ⟨K4, K3, hK4, hK3, hK⟩ := ivRow_power_sums_le_chi
  obtain ⟨c, hc, hχc⟩ := ivChi_ge_linear
  have hm2 : ∀ R : ℕ, (2 * R + 1 : ℝ) ^ 4 * ivChi R ≤ ivBlockM2 R := fun R => ivBlockM2_ge R
  have hD : ∀ᶠ R in atTop, 0 ≤ 3 * ivBlockM2 R ^ 2 - ivBlockM4 R ∧
      3 * ivBlockM2 R ^ 2 - ivBlockM4 R ≤
        A R * (K4 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R ^ 2)) +
          12 * (Kb * (2 * L R + 1 : ℝ) ^ 2) * (K3 * ((2 * R + 1 : ℝ) ^ 8 * ivChi R)) +
          ζ R * ivBlockM2 R ^ 2 := by
    filter_upwards [hT, eventually_ge_atTop 2] with R hTR hR
    rw [ivBlock_cumulant_eq R]
    refine ⟨Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      Finset.sum_nonneg fun c _ => Finset.sum_nonneg fun d _ =>
        (neg_ivUrsell4_bounds a.1 b.1 c.1 d.1).1, ?_⟩
    have hnn : ∀ p : ℕ, 0 ≤ fun u => ivRow R u ^ p := fun p u => pow_nonneg (ivRow_nonneg R u) p
    have hs3 := summable_of_sum_le (hnn 3) (fun S => (hK R hR S).2)
    have ht4 := Real.tsum_le_of_sum_le (hnn 4) (fun S => (hK R hR S).1)
    have ht3 := Real.tsum_le_of_sum_le (hnn 3) (fun S => (hK R hR S).2)
    refine (iv_block_cumulant_le_of_summed R (L R) (hA0 R) hTR (ivRow_ball hballG R (L R))
      hs3).trans ?_
    have hl0 : 0 ≤ 12 * (Kb * (2 * L R + 1 : ℝ) ^ 2) := by positivity
    linarith [mul_le_mul_of_nonneg_left ht4 (hA0 R), mul_le_mul_of_nonneg_left ht3 hl0]
  have hΦ : Tendsto (fun R : ℕ => A R * K4 +
      12 * Kb * K3 * ((2 * (L R : ℝ) + 1) ^ 2 / ((R : ℝ) + 1) / c) + ζ R) atTop (𝓝 0) := by
    have := ((hA.mul_const K4).add ((hL.div_const c).const_mul (12 * Kb * K3))).add hζ
    simpa using this
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΦ ?_ ?_, ?_⟩
  · filter_upwards [hD] with R hDR
    exact div_nonneg hDR.1 (sq_nonneg _)
  · filter_upwards [hD] with R hDR
    set χ := ivChi R
    set r : ℝ := 2 * R + 1 with hr
    set l : ℝ := (2 * (L R : ℝ) + 1) ^ 2 with hl
    have hr0 : 0 < r := by positivity
    have hχ1 : 1 ≤ χ := one_le_ivChi R
    have hχ0 : 0 < χ := by linarith
    have hden : 0 < r ^ 4 * χ := by positivity
    have hcR : c * ((R : ℝ) + 1) ≤ χ := hχc R
    have hcR0 : 0 < c * ((R : ℝ) + 1) := by positivity
    have hsq : (r ^ 4 * χ) ^ 2 ≤ ivBlockM2 R ^ 2 := pow_le_pow_left₀ hden.le (hm2 R) 2
    have hm0 : 0 < ivBlockM2 R ^ 2 := lt_of_lt_of_le (by positivity) hsq
    set X := A R * (K4 * (r ^ 8 * χ ^ 2)) + 12 * (Kb * l) * (K3 * (r ^ 8 * χ))
    have hX0 : 0 ≤ X := by have := hA0 R; positivity
    have hsplit : (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2 ≤
        X / ivBlockM2 R ^ 2 + ζ R := by
      rw [div_add' _ _ _ hm0.ne']
      exact div_le_div_of_nonneg_right (by linarith [hDR.2]) hm0.le
    calc (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2
        ≤ X / ivBlockM2 R ^ 2 + ζ R := hsplit
      _ ≤ X / (r ^ 4 * χ) ^ 2 + ζ R := by
          gcongr
      _ = A R * K4 + 12 * Kb * K3 * (l / χ) + ζ R := by
          simp only [X]
          field_simp
      _ ≤ A R * K4 + 12 * Kb * K3 * (l / ((R : ℝ) + 1) / c) + ζ R := by
          have hlc : l / χ ≤ l / ((R : ℝ) + 1) / c := by
            rw [div_div, mul_comm ((R : ℝ) + 1) c]
            exact div_le_div_of_nonneg_left (by positivity) hcR0 hcR
          have hk0 : 0 ≤ 12 * Kb * K3 := by positivity
          linarith [mul_le_mul_of_nonneg_left hlc hk0]
  · have hle4 : ∀ R : ℕ, (2 * R + 1 : ℝ) ^ 4 ≤ ivBlockM2 R := fun R => by
      have h2 : 1 ≤ ivChi R := one_le_ivChi R
      have h3 : (0 : ℝ) ≤ (2 * R + 1 : ℝ) ^ 4 := by positivity
      calc (2 * R + 1 : ℝ) ^ 4 = (2 * R + 1 : ℝ) ^ 4 * 1 := by ring
        _ ≤ (2 * R + 1 : ℝ) ^ 4 * ivChi R := mul_le_mul_of_nonneg_left h2 h3
        _ ≤ ivBlockM2 R := hm2 R
    have hlin : Tendsto (fun R : ℕ => (2 * R + 1 : ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
    exact tendsto_atTop_mono hle4 ((tendsto_pow_atTop (by norm_num : (4 : ℕ) ≠ 0)).comp hlin)

end SummedWick

/-! ## G. The block-summed bad weight from its infinite-volume form -/

section BadWeightBridge

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The box two-point function is at most the infinite-volume one. -/
lemma ivCorrT_le_Gc (n : ℕ) (a b : Site 4) : ivCorrT n a b ≤ Gc (b - a) := by
  unfold ivCorrT
  split_ifs with h
  · change twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨a, h.1⟩ ⟨b, h.2⟩ ≤ _
    rw [twoPt_graphS_unitEdge_eq_freeCorr]
    exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ ⟨a, h.1⟩ ⟨b, h.2⟩
  · exact Gc_nonneg _

lemma summable_ivTreeTerm_bad (P : Site 4 → Prop) [DecidablePred P] (x₁ x₂ x₃ x₄ : Site 4) :
    Summable fun u => if P u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u := by
  have hs : Summable fun u => ivTreeTerm x₁ x₂ x₃ x₄ u := by
    unfold ivTreeTerm; exact ivTree_summable x₁ x₂ x₃ x₄
  refine Summable.of_nonneg_of_le (fun u => ?_) (fun u => ?_) hs
  · split_ifs
    · exact le_rfl
    · exact ivTreeTerm_nonneg _ _ _ _ _
  · split_ifs
    · exact ivTreeTerm_nonneg _ _ _ _ _
    · exact le_rfl

open Classical in
/-- The box bad tree weight is at most the infinite-volume one, `Σ'_{u not good} Π G(u - x_i)`. -/
lemma ivBadTree5_le_tsum (Good : (R : ℕ) → (x₁ x₂ x₃ x₄ u : Site 4) → Prop) (R n : ℕ)
    (x₁ x₂ x₃ x₄ : Site 4) :
    ivBadTree5 (fun R _ => Good R) R n x₁ x₂ x₃ x₄ ≤
      ∑' u, if Good R x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u := by
  set f : Site 4 → ℝ := fun u => if Good R x₁ x₂ x₃ x₄ u then 0 else ivTreeTerm x₁ x₂ x₃ x₄ u
  have hf0 : ∀ u, 0 ≤ f u := fun u => by
    simp only [f]; split_ifs
    · exact le_rfl
    · exact ivTreeTerm_nonneg _ _ _ _ _
  have hpt : ∀ u : {v // v ∈ boxFinset 4 n},
      (if Good R x₁ x₂ x₃ x₄ u.1 then 0 else
        ivCorrT n x₁ u.1 * ivCorrT n x₂ u.1 * ivCorrT n x₃ u.1 * ivCorrT n x₄ u.1) ≤ f u.1 := by
    intro u
    simp only [f]
    split_ifs
    · exact le_rfl
    · unfold ivTreeTerm
      have := ivCorrT_nonneg n x₁ u.1; have := ivCorrT_nonneg n x₂ u.1
      have := ivCorrT_nonneg n x₃ u.1; have := ivCorrT_nonneg n x₄ u.1
      exact mul_le_mul (mul_le_mul (mul_le_mul (ivCorrT_le_Gc n x₁ u.1) (ivCorrT_le_Gc n x₂ u.1)
        (by assumption) (Gc_nonneg _)) (ivCorrT_le_Gc n x₃ u.1) (by assumption)
          (by have := Gc_nonneg (u.1 - x₁); have := Gc_nonneg (u.1 - x₂); positivity))
        (ivCorrT_le_Gc n x₄ u.1) (by assumption)
          (by have := Gc_nonneg (u.1 - x₁); have := Gc_nonneg (u.1 - x₂)
              have := Gc_nonneg (u.1 - x₃); positivity)
  calc ivBadTree5 (fun R _ => Good R) R n x₁ x₂ x₃ x₄
      ≤ ∑ u : {v // v ∈ boxFinset 4 n}, f u.1 := Finset.sum_le_sum fun u _ => hpt u
    _ = ∑ u ∈ boxFinset 4 n, f u := Finset.sum_coe_sort (boxFinset 4 n) f
    _ ≤ ∑' u, f u :=
        (summable_ivTreeTerm_bad (Good R x₁ x₂ x₃ x₄) x₁ x₂ x₃ x₄).sum_le_tsum _
          fun u _ => hf0 u

open Classical in
/-- **The block-summed bad weight from its infinite-volume form.** For an `n`-independent good
predicate (such as P35-C17a's `fun R => GoodHarnack4 (L R)`), the bound
`Σ_{sep x ∈ B_{2R}⁴} Σ'_{u not good} Π G(u - x_i) ≤ η' m₂²` gives `InfVol4BlockBadWeight5`. -/
theorem blockBadWeight5_of_ivTree {L : ℕ → ℕ}
    {Good : (R : ℕ) → (x₁ x₂ x₃ x₄ u : Site 4) → Prop} {η' : ℕ → ℝ}
    (h : ∀ᶠ R in atTop,
      ∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
            ∑' u, (if Good R x₁.1 x₂.1 x₃.1 x₄.1 u then 0 else ivTreeTerm x₁.1 x₂.1 x₃.1 x₄.1 u)
            else 0) ≤
        η' R * ivBlockM2 R ^ 2) :
    InfVol4BlockBadWeight5 L (fun R _ => Good R) η' := by
  filter_upwards [h] with R hR
  refine Eventually.of_forall fun n => le_trans ?_ hR
  refine Finset.sum_le_sum fun x₁ _ => Finset.sum_le_sum fun x₂ _ =>
    Finset.sum_le_sum fun x₃ _ => Finset.sum_le_sum fun x₄ _ => ?_
  split_ifs
  · exact ivBadTree5_le_tsum Good R n _ _ _ _
  · exact le_rfl

end BadWeightBridge

/-! ## H. Block-summed headlines -/

section SummedHeadline

open Classical in
/-- **Block-summed headline on any admissible block scales (P35-C17c (a)).** As #148's
`adc_4d_block_wick_of_scales_momentSplit_of_goodBall`, with the 5-point good predicate (arity of
P35-C17a's `GoodHarnack4`): the pointwise moment Props on good points and the **block-summed** bad
weight `Σ_{sep x ∈ B_{2R}⁴} Σ_{u not good} Π⟨σ_{x_i} σ_u⟩ ≤ η' m₂²` replace #125's per-quadruple
bad-source weight. -/
theorem adc_4d_block_wick_of_scales_summed5_of_goodBall
    {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ} {rlo rhi ρout : ℕ → ℕ → ℕ} {t M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (adL R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    (hgaps : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ^ 4 ≤ rhi R j ∧ rhi R j + 1 < ρout R j ∧
      rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j)
    (hρ : ∀ R j, rhi R j ≤ ρout R j) (hR : ∀ R, ∀ j ∈ T R, rlo R j ≤ R)
    (hlo : ∀ R, ∀ j ∈ T R, 2 ^ t R * 2 ^ j ≤ rlo R j) (ht : Tendsto t atTop atTop)
    (hrin : ∀ R j i, i < M R → rhi R j ≤ r R j i)
    (hrout : ∀ R j i, i < M R → r R j (i + 1) ≤ ρout R j)
    (hrmono : ∀ R j, Monotone (r R j)) (hMt : Tendsto M atTop atTop)
    {Good : IvGoodPoint5} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLower5 adL T b rlo rhi Good β c ηL)
    (hup : InfVol4WideSecondMomentUpper5 adL T b rlo rhi Good β C ηU)
    (hbad : InfVol4BlockBadWeight5 adL Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  -- glue (#128) and near crossings (#139) on these scales
  obtain ⟨Kg, hKg, hglue⟩ := infVol4BlockGlue_of_scales adL T b rlo rhi t
    (fun R j hj => (hgaps R j hj).1) (fun R j hj => (hgaps R j hj).2.1) hlo
  have hgap' : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ≤ rhi R j ∧ 4 ≤ rhi R j ∧
      rhi R j + 1 < ρout R j ∧ rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j := by
    intro R j hj
    obtain ⟨h4, hp, h1, h2, h3⟩ := hgaps R j hj
    have hle : rlo R j ≤ rhi R j :=
      (Nat.le_self_pow (by norm_num) _).trans hp
    exact ⟨h4, hle, h4.trans hle, h1, h2, h3⟩
  obtain ⟨Kn, hKn, hnear⟩ := infVol4NearBufferTwoDisjointCrossings_of_scales T rlo rhi ρout t
    hgap' hR fun R j hj => (Nat.le_mul_of_pos_right _ (by positivity)).trans (hlo R j hj)
  -- far crossings from the good-exterior merge bound (#145, #142)
  have hmerge := subAnnulusCondMergeD_of_goodBall (T := T) (ρout := ρout) (M := M) hc₁.le
    hrmono δ ε hε hgood
  have hcross := bufferTwoCrossings_of_subAnnulusCondMergeD hc₁.le hc₁₁ hrin hrout hmerge
  -- the additive hit deficit from the 5-point moment Props
  set c₀ := min (c ^ 2 / C) 1
  have hc₀ : 0 < c₀ := lt_min (by positivity) one_pos
  have hhit := evHitDeficitAdd_of_five (b := b) (rlo := rlo) (rhi := rhi) hβ hc hC hc₀.le
    (min_le_left (c ^ 2 / C) 1) hlow hup
  have hη : ∀ R, 0 ≤ ηL R + ηU R := fun R => add_nonneg (hηL R) (hηU R)
  have hηt : Tendsto (fun R => ηL R + ηU R) atTop (𝓝 0) := by simpa using hηLt.add hηUt
  set εf : ℕ → ℝ := fun R => (1 - c₁) ^ M R + ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)
  have hεf : ∀ R, 0 ≤ εf R := fun R => add_nonneg (pow_nonneg (by linarith) _)
    (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg hc₁.le (hδ R i)) (hε R i))
  have hεft : Tendsto εf atTop (𝓝 0) := tendsto_subMerge_eps hc₁ hc₁₁ hMt hδεt
  set εn : ℕ → ℝ := fun R => Kn * (1 / 2) ^ t R
  have hεn : ∀ R, 0 ≤ εn R := fun R => mul_nonneg hKn (by positivity)
  have hεnt : Tendsto εn atTop (𝓝 0) := tendsto_glue_error ht
  have hγ : ∀ R, 0 ≤ Kg * (1 / 2 : ℝ) ^ t R := fun R => mul_nonneg hKg (by positivity)
  have hγt : Tendsto (fun R => Kg * (1 / 2 : ℝ) ^ t R) atTop (𝓝 0) := tendsto_glue_error ht
  -- the additive clean chain
  obtain ⟨Mc, ε₀, K, hM, hMct, hε₀, hε₀t, hK, hKt, hcl⟩ :=
    exists_reRootedClusteringAdd_of_blockEv_clean
    hord hb hd hTt hc₀ (min_le_right _ _)
    (fun R => mul_nonneg hc₀.le (hη R))
    (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (add_nonneg (hεf R) (hεn R))))
    hγ (by simpa using hηt.const_mul c₀)
    (by simpa using ((hεft.add hεnt).const_mul 4).const_mul 2) hγt hη' hη't hhit
    (evOuterMixingClean_of_sumBoxMixingClean
      (ivWideShellEv_sumLocal (ρin := rhi) (fun R j _ => le_rfl)
        fun R j _ j' _ hjj' => hord R j j' hjj')
      (sumBoxMixingClean_of_singleCurrent hεf hεn (singleCurrentBoxMixing_of_twoCrossings hρ hcross)
        (nearSingleCurrentBoxMixing_of_twoCrossings hρ hnear))) hglue
  -- the summed tree bound and the summed Wick limit
  have hT := summedTree_of_clusteringAdd hc₀.le hM hε₀ hK hcl hbad
  refine adc_4d_block_wick_of_summedTree adL
    (A := fun R => 2 * (ε₀ R + 1 / Mc R)) (ζ := fun R => 2 * c₀ * K R * η' R)
    (fun R => mul_nonneg zero_le_two (add_nonneg (hε₀ R) (by have := hM R; positivity)))
    hT quarter_scale_rate ?_ ?_
  · have := (hε₀t.add hMct.inv_tendsto_atTop).const_mul 2
    simpa [one_div] using this
  · have := hKt.const_mul (2 * c₀)
    simpa [mul_assoc] using this

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **Block-summed infinite-bubble branch on the adaptive blocks.** #148's adaptive branch with the
5-point moment Props and the block-summed bad weight `InfVol4BlockBadWeight5`. -/
theorem adc_4d_block_wick_adaptive_summed5_of_goodBall
    (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2)
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : InfVol4BlockBadWeight5 adL Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_of_scales_summed5_of_goodBall (T := adT)
    (b := fun R j => adBlock (adL R) j) (rlo := fun _ j => adRlo j) (rhi := fun _ j => adRhi j)
    (ρout := fun _ j => adOut j) (t := fun R => adJ R / 2) (M := adSubM)
    (r := fun _ j i => adSubR j i)
    (fun _ _ _ h => adOut_le_adRlo h) (fun _ j _ => adBlock_subset _ j)
    (fun _ => adBlock_disjoint _ _) tendsto_card_adT
    (fun _ j _ => ⟨four_le_adRlo j, adRlo_pow_four_le j, adRhi_add_one_lt j,
      adRhi_pow_four_le j, adRlo_pow_seven_le j⟩)
    (fun _ j => adRhi_le_adOut j)
    (fun R j hj => ((adRlo_le_adRhi j).trans (adRhi_le_adOut j)).trans
      ((adOut_le_adL hj).trans (adL_le R)))
    (fun _ _ hj => two_pow_mul_le_adRlo (adT_ge hj)) tendsto_adJ_half
    (fun _ j i _ => adRhi_le_adSubR j i) (fun _ j i _ => adSubR_le_adOut j (i + 1))
    (fun _ j => adSubR_mono j) tendsto_adSubM
    (fun _ j => lt_of_lt_of_le one_pos (one_le_adBub hS j)) hc hC hc₁ hc₁₁ hηL hηU hη'
    hηLt hηUt hη't δ ε hδ hε hδεt hlow hup hbad hgood

open Classical in
/-- **The two-branch 4D block-Wick theorem, block-summed (P35-C17c (a)).** As #148's
`adc_4d_block_wick_two_branch`, with the 5-point good predicate and the block-summed bad weight;
every hypothesis is used only on the infinite-bubble branch `¬ Summable G²`. -/
theorem adc_4d_block_wick_two_branch_summed5
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hgood : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  · exact adc_4d_block_wick_adaptive_summed5_of_goodBall hS hc hC hc₁ hc₁₁ hηL hηU hη'
      hηLt hηUt hη't δ ε hδ hε hδεt (hlow hS) (hup hS) (hbad hS) (hgood hS)

open Classical in
/-- **Two-branch block-summed theorem from the merge pieces (P35-C17c (a)+(b)).** The good-exterior
ball bound of `adc_4d_block_wick_two_branch_summed5` is replaced by the single named Prop
`InfVol4BallMergePieces` on `T_adapt`'s nested sub-annuli, with slack `ε₁ + ε₂`. -/
theorem adc_4d_block_wick_two_branch_summed5_of_mergePieces
    {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε₁ : ∀ R i, 0 ≤ ε₁ R i)
    (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5 hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt hη't δ
    (fun R i => ε₁ R i + ε₂ R i) hδ (fun R i => add_nonneg (hε₁ R i) (hε₂ R i)) hδεt
    hlow hup hbad fun hS => goodBall_of_ballMergePieces (hpieces hS)

end SummedHeadline

end Triviality
end Ising
end StatMech
