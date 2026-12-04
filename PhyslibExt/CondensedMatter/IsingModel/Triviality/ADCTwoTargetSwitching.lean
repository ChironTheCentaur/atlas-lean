/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCReRootedSecondMoment

/-!
# Two-target switching and the three-vertex diagram (P35-C5a)

PR #114 (`ADCReRootedSecondMoment`) re-rooted the second moment of `N_A = #(A ∩ C₁ ∩ C₂)` at an
intersection point `u`:
`Z_u[N_A²] = Σ_{v, v' ∈ A} Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] · Z^{x₃x₄,∅}[x₃ ↔ u, v, v']`,
and `Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] = Z^{x₁u, ux₂}[x₁ ↔ v, x₁ ↔ v']` by switching. A three-vertex bound
needs ADC's decoupling inequality for the joint event `x₁ ↔ v ∧ x₁ ↔ v'`; the existing one
(`adc_four_current_decoupling_general`) is for the single event `x₁ ↔ v`.

This file proves everything around that inequality on an arbitrary finite ferromagnetic graph, and
isolates the inequality itself as one named finite-graph Prop.

## Proved without hypotheses (any finite graph, `β ≥ 0`, `J ≥ 0`)

* `doubleCurrentEventSum_switch_general`: the switching lemma with **both** currents sourced,
  `Z^{A ∆ ab, C ∆ ab}[P ∧ a ↔ b] = Z^{A, C}[P ∧ a ↔ b]` for all `A, C, a, b` and every event `P`.
* `doubleCurrentEventSum_twoConn_le`: two separate connections, by switching twice,
  `Z^{B,∅}[v ↔ w ∧ v' ↔ w'] ≤ Z(B ∆ vw ∆ v'w') · Z(vw ∆ v'w')`.
* `fourCurrentTwoTargetSum_le_sum`: union bound over two intersection points,
  `Z^{A₁,∅,A₂,∅}[C₁(x) meets C₂(v) and C₂(v')] ≤`
  `Σ_{w,w'} Z^{A₁,∅}[x ↔ w, w'] Z^{A₂,∅}[v ↔ w, v' ↔ w']`.
* `adcTwoTargetDecoupling_diag`: the named inequality holds on the diagonal `v = v'` (it is then
  `adc_four_current_decoupling_general`).

## Named Prop and what it gives

* `AdcTwoTargetDecoupling G β J`: for `A = {x, a}`, any `B` and targets `v, v'`,
  `Z^{A,B}[x ↔ v ∧ x ↔ v'] · Z(∅)² ≤ Z^{A,∅,B,∅}[C₁(x) meets C₂(v) and C₂(v')]`.
* `threeVertex_hit_le_diagram`: under it, `Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] ≤ Z(∅)² · D₃(x₁, x₂; u, v, v')`
  with the explicit correlation diagram `threeVertexDiagram` (a tree at `z` from `x₁` to the two
  intersection points `w, w'`, times a four-point function, times two switched correlations).
* `wInt_reRootedWeight_cardSq_le_diagram`: the re-rooted second moment
  `Z_u[N_A²] ≤ Z(∅)⁴ Σ_{v,v' ∈ A} D₃(x₁,x₂;u,v,v') D₃(x₃,x₄;u,v,v')`, and
  `wInt_reRootedWeight_one_eq`: `Z_u[1] = Z(∅)⁴ G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`.
* Infinite volume: `InfVol4ThreeVertexDiagramBound L S K` (the box diagram sum at scale `k` is at
  most `K k` times the four two-point functions) plus the decoupling Prop on every box give
  `InfVol4ReRootedSecondMomentUpperK L S K 0`, the scale-dependent form of #114's upper half;
  with constant `K` it is #114's `InfVol4ReRootedSecondMomentUpper` itself (`_const_iff`).

## Evidence for the named inequality (not a proof)

Exact enumeration of double currents on random graphs with `4`–`6` vertices and up to `8` edges
(per-edge states: closed, or open with each current's parity; weights `cosh`/`sinh`): no violation
in about `1,400` graphs, including the re-rooted shape `A = {x₁,u}, B = {u,x₂}` and three targets;
the reversed inequality fails in about half of them, so the harness can fail. The natural proof by
conditioning on `C(v')` reduces the case `x ↔ v, x ↮ v'` to a *lower* bound on a connection
probability, which the single decoupling does not give; so the inequality is left named.

## Form finding: fixed `K` on dyadic annuli

`D₃` is a tree diagram. With `G(z) ≍ |z|^{-2}` the near-diagonal pairs `|v - v'| ≪ 4ᵏ` contribute
`Σ_{v ∈ A_k(u)} G(u,v)² Σ_{v'} G(v,v')² ≍ k` to `E_u[N_k²]` (the 4D bubble's logarithm), while
`E_u[N_k] ≍ 1`. So no tree bound gives `E_u[N_k²] ≤ K` uniformly in `k` (heuristic, not
machine-checked); `K k ≍ k` is the expected shape, which is why the infinite-volume statement here
is scale-dependent. A constant moment ratio needs wide annuli or ADC's super-exponential scales.

## Not done here

* `AdcTwoTargetDecoupling` itself.
* The 4D lattice estimate `InfVol4ThreeVertexDiagramBound` from the IR bound `G ≤ C/r²` (#25) and
  regular-scale doubling (#37): it needs lattice convolution bounds for the tree diagram, which
  are not in the tree yet.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §6.
- M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, Comm. Math. Phys. 86 (1982),
  1–48 (switching lemma).
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality
open StatMech.Sharpness.FluxEdgeCopy

/-! ## A. Finite graphs -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private lemma eq_symmDiff_iff_ts (X Y p : Finset V) : X = Y ∆ p ↔ X ∆ p = Y :=
  ⟨fun h => by rw [h, symmDiff_symmDiff_cancel_right],
    fun h => by rw [← h, symmDiff_symmDiff_cancel_right]⟩

private lemma compl_symmDiff_ts {α : Type*} [Fintype α] [DecidableEq α] (S P : Finset α) :
    (univ \ (S ∆ P) : Finset α) = (univ \ S) ∆ P := by
  ext x
  by_cases hS : x ∈ S <;> by_cases hP : x ∈ P <;> simp [Finset.mem_symmDiff, hS, hP]

/-- Event-congruence for `doubleCurrentEventSum`. -/
lemma doubleCurrentEventSum_congr_ts (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V)
    {P Q : Current V → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m ↔ Q m) :
    doubleCurrentEventSum G β J A B P = doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  · simp [hp, (h _).mp hp]
  · simp [hp, mt (h _).mpr hp]

/-- Event monotonicity for `doubleCurrentEventSum` (ferromagnetic). -/
lemma doubleCurrentEventSum_mono_ts {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V)
    {P Q : Current V → Prop} [DecidablePred P] [DecidablePred Q] (h : ∀ m, P m → Q m) :
    doubleCurrentEventSum G β J A B P ≤ doubleCurrentEventSum G β J A B Q := by
  unfold doubleCurrentEventSum
  refine (summable_doubleCurrentEvent G β J A B P).tsum_le_tsum (fun pq => ?_)
    (summable_doubleCurrentEvent G β J A B Q)
  have h1 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = A
      then weight G β J (ofEdgeFun G pq.1) else 0) := by
    split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl
  have h2 : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.2) = B
      then weight G β J (ofEdgeFun G pq.2) else 0) := by
    split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg h1 h2)
  by_cases hp : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
  · simp [hp, h _ hp]
  · simp only [hp, ↓reduceIte]; split_ifs <;> norm_num

/-- Any double-current event sum is at most the product of the two partition functions. -/
lemma doubleCurrentEventSum_le_mul_ts {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] :
    doubleCurrentEventSum G β J A B P ≤ currentSum G β J A * currentSum G β J B := by
  classical
  have htrue : doubleCurrentEventSum G β J A B (fun _ => True) =
      currentSum G β J A * currentSum G β J B := by
    rw [← sourcePairSum_eq_mul]
    unfold doubleCurrentEventSum sourcePairSum
    refine tsum_congr fun pq => ?_
    simp
  rw [← htrue]
  exact doubleCurrentEventSum_mono_ts G hβ hJ A B fun _ _ => trivial

open Classical in
/-- **Switching lemma with both currents sourced:** for all `A, C : Finset V`, `a, b : V` and every
event `P`, `Z^{A ∆ ab, C ∆ ab}[P ∧ a ↔ b] = Z^{A, C}[P ∧ a ↔ b]`. -/
theorem doubleCurrentEventSum_switch_general (β : ℝ) (J : Sym2 V → ℝ) (A C : Finset V)
    (a b : V) (P : Current V → Prop) [DecidablePred P] :
    doubleCurrentEventSum G β J (A ∆ pairSrc a b) (C ∆ pairSrc a b)
        (fun m => P m ∧ CurrentConnected G m a b) =
      doubleCurrentEventSum G β J A C (fun m => P m ∧ CurrentConnected G m a b) := by
  rw [doubleCurrentEventSum_eq_edgecopy, doubleCurrentEventSum_eq_edgecopy]
  refine tsum_congr fun m => ?_
  by_cases hc : CurrentConnected G (ofEdgeFun G m) a b
  · congr 2
    by_cases hab : a = b
    · subst hab
      have h0 : ∀ X : Finset V, X ∆ (∅ : Finset V) = X := fun X => symmDiff_bot X
      simp only [pairSrc_self, h0]
    obtain ⟨Q, -, hQ⟩ := RandomCurrent.exists_conn_set (endsM G m) univ
      ((connK_univ_iff G m a b).mpr hc) hab
    rw [← pairSrc_of_ne hab] at hQ
    refine Fintype.sum_bijective (fun S => S ∆ Q)
      (Function.Involutive.bijective fun S => symmDiff_symmDiff_cancel_right Q S) _ _
      fun S => ?_
    simp only [compl_symmDiff_ts, RandomCurrent.sources_symmDiff, hQ, eq_symmDiff_iff_ts]
  · simp [hc]

open Classical in
/-- **Two separate connections, by switching twice:**
`Z^{B,∅}[v ↔ w ∧ v' ↔ w'] ≤ Z(B ∆ vw ∆ v'w') · Z(vw ∆ v'w')`. -/
theorem doubleCurrentEventSum_twoConn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B : Finset V) (v w v' w' : V) :
    doubleCurrentEventSum G β J B ∅
        (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w') ≤
      currentSum G β J (B ∆ pairSrc v w ∆ pairSrc v' w') *
        currentSum G β J (pairSrc v w ∆ pairSrc v' w') := by
  have h1 := doubleCurrentEventSum_switch_pairSrc G β J B v w
    (fun m => CurrentConnected G m v' w')
  have h2 := doubleCurrentEventSum_switch_general G β J (B ∆ pairSrc v w) (pairSrc v w) v' w'
    (fun _ => True)
  calc doubleCurrentEventSum G β J B ∅
          (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w')
      = doubleCurrentEventSum G β J B ∅
          (fun m => CurrentConnected G m v' w' ∧ CurrentConnected G m v w) :=
        doubleCurrentEventSum_congr_ts G β J B ∅ fun m => and_comm
    _ = doubleCurrentEventSum G β J (B ∆ pairSrc v w) (pairSrc v w)
          (fun m => CurrentConnected G m v' w') := h1.symm
    _ = doubleCurrentEventSum G β J (B ∆ pairSrc v w) (pairSrc v w)
          (fun m => True ∧ CurrentConnected G m v' w') :=
        doubleCurrentEventSum_congr_ts G β J _ _ fun m => ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    _ = doubleCurrentEventSum G β J (B ∆ pairSrc v w ∆ pairSrc v' w')
          (pairSrc v w ∆ pairSrc v' w') (fun m => True ∧ CurrentConnected G m v' w') := h2.symm
    _ ≤ _ := doubleCurrentEventSum_le_mul_ts G hβ hJ _ _ _

open Classical in
/-- Four-current sum weighted by `1_{C₁(x) meets C₂(v)} · 1_{C₁(x) meets C₂(v')}`, where
`C₁ = C_{n₁+n₃}` and `C₂ = C_{n₂+n₄}`. -/
noncomputable def fourCurrentTwoTargetSum (β : ℝ) (J : Sym2 V → ℝ) (A₁ B₁ A₂ B₂ : Finset V)
    (x v v' : V) : ℝ :=
  ∑' q : FourCurrentConfig G,
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      (if clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v ∧
          clustersIntersect G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e)
            (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x v'
        then 1 else 0)

private lemma fourCurrentWeight_nonneg_ts {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (q : FourCurrentConfig G) :
    0 ≤ fourCurrentWeight G β J A₁ B₁ A₂ B₂ q := by
  unfold fourCurrentWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

open Classical in
/-- **Union bound over two intersection points:**
`Z^{A₁,∅,A₂,∅}[C₁(x) meets C₂(v) and C₂(v')] ≤`
`Σ_{w, w'} Z^{A₁,∅}[x ↔ w, x ↔ w'] · Z^{A₂,∅}[v ↔ w, v' ↔ w']`. -/
theorem fourCurrentTwoTargetSum_le_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (x v v' : V) :
    fourCurrentTwoTargetSum G β J A₁ ∅ A₂ ∅ x v v' ≤
      ∑ w : V, ∑ w' : V,
        doubleCurrentEventSum G β J A₁ ∅
            (fun m => CurrentConnected G m x w ∧ CurrentConnected G m x w') *
          doubleCurrentEventSum G β J A₂ ∅
            (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w') := by
  have hprod : ∀ w w' : V,
      doubleCurrentEventSum G β J A₁ ∅
          (fun m => CurrentConnected G m x w ∧ CurrentConnected G m x w') *
        doubleCurrentEventSum G β J A₂ ∅
          (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w') =
      ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ ∅ A₂ ∅ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w') ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v' w')
          then 1 else 0) := fun w w' =>
    (fourCurrent_tsum_and_eq_mul G hβ hJ A₁ ∅ A₂ ∅
      (fun m => CurrentConnected G m x w ∧ CurrentConnected G m x w')
      (fun m => CurrentConnected G m v w ∧ CurrentConnected G m v' w')).symm
  simp_rw [hprod]
  have hsw : ∀ w : V,
      (∑ w' : V, ∑' q : FourCurrentConfig G, fourCurrentWeight G β J A₁ ∅ A₂ ∅ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w') ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v' w')
          then 1 else 0)) =
      ∑' q : FourCurrentConfig G, ∑ w' : V, fourCurrentWeight G β J A₁ ∅ A₂ ∅ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x w') ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v w ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) v' w')
          then 1 else 0) := fun w =>
    (Summable.tsum_finsetSum fun w' _ => summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _).symm
  simp_rw [hsw]
  rw [← Summable.tsum_finsetSum (fun w _ => summable_sum fun w' _ =>
    summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _)]
  unfold fourCurrentTwoTargetSum
  refine (summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _).tsum_le_tsum (fun q => ?_)
    (summable_sum fun w _ => summable_sum fun w' _ =>
      summable_fourCurrent_mul_ind G β J A₁ ∅ A₂ ∅ _)
  simp_rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (fourCurrentWeight_nonneg_ts G hβ hJ _ _ _ _ q)
  set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
  set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
  by_cases hex : clustersIntersect G m₁ m₂ x v ∧ clustersIntersect G m₁ m₂ x v'
  · rw [ite_eq_left hex]
    obtain ⟨⟨w₀, hw1, hw2⟩, ⟨w₀', hw1', hw2'⟩⟩ := hex
    have hnn : ∀ w w' : V, (0 : ℝ) ≤
        if (CurrentConnected G m₁ x w ∧ CurrentConnected G m₁ x w') ∧
          (CurrentConnected G m₂ v w ∧ CurrentConnected G m₂ v' w') then 1 else 0 :=
      fun _ _ => by split_ifs <;> norm_num
    have hin : (1 : ℝ) ≤ ∑ w' : V,
        if (CurrentConnected G m₁ x w₀ ∧ CurrentConnected G m₁ x w') ∧
          (CurrentConnected G m₂ v w₀ ∧ CurrentConnected G m₂ v' w') then 1 else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun w' _ => hnn w₀ w') (Finset.mem_univ w₀'))
      rw [ite_eq_left ⟨⟨hw1, hw1'⟩, hw2, hw2'⟩]
    exact hin.trans (Finset.single_le_sum (f := fun w => ∑ w' : V,
        if (CurrentConnected G m₁ x w ∧ CurrentConnected G m₁ x w') ∧
          (CurrentConnected G m₂ v w ∧ CurrentConnected G m₂ v' w') then (1 : ℝ) else 0)
      (fun w _ => Finset.sum_nonneg fun w' _ => hnn w w') (Finset.mem_univ w₀))
  · rw [ite_eq_right hex]
    exact Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun w' _ => by split_ifs <;> norm_num

open Classical in
/-- **Named Prop (P35-C5a): ADC two-target decoupling on the graph `(G, β, J)`.** For sources
`A = {x, a}` of the first current, any `B` and targets `v, v'`:
`Z^{A,B}[x ↔ v ∧ x ↔ v'] · Z(∅)² ≤ Z^{A,∅,B,∅}[C₁(x) meets C₂(v) and C₂(v')]`.
For `v = v'` it is `adc_four_current_decoupling_general` (`adcTwoTargetDecoupling_diag`). -/
def AdcTwoTargetDecoupling (β : ℝ) (J : Sym2 V → ℝ) : Prop :=
  ∀ (B : Finset V) (x a v v' : V),
    doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v') *
        (currentSum G β J ∅) ^ 2 ≤
      fourCurrentTwoTargetSum G β J (pairSrc x a) ∅ B ∅ x v v'

open Classical in
/-- **The diagonal `v = v'` of the named Prop holds:** it is ADC's single-target decoupling. -/
theorem adcTwoTargetDecoupling_diag {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (B : Finset V) (x a v : V) :
    doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v) *
        (currentSum G β J ∅) ^ 2 ≤
      fourCurrentTwoTargetSum G β J (pairSrc x a) ∅ B ∅ x v v := by
  have hL : doubleCurrentEventSum G β J (pairSrc x a) B
        (fun m => CurrentConnected G m x v ∧ CurrentConnected G m x v) =
      sourcePairConnSum G β J (pairSrc x a) B x v := by
    unfold sourcePairConnSum doubleCurrentEventSum
    refine tsum_congr fun pq => ?_
    rw [ofEdgeFun_add]
    simp only [and_self]
  have hR : fourCurrentTwoTargetSum G β J (pairSrc x a) ∅ B ∅ x v v =
      fourCurrentClusterIntersectSum G β J (pairSrc x a) ∅ B ∅ x v := by
    unfold fourCurrentTwoTargetSum fourCurrentClusterIntersectSum
    simp only [and_self]
  rw [hL, hR]
  exact adc_four_current_decoupling_general G hβ hJ B x a v

/-- The three-vertex correlation diagram
`D₃(x₁, x₂; u, v, v') = Σ_{w, w'} (Σ_z G(x₁,z) G(z,w) G(z,w') ⟨σ_w σ_u σ_{w'} σ_z⟩)`
`· ⟨σ_{ux₂ ∆ vw ∆ v'w'}⟩ · ⟨σ_{vw ∆ v'w'}⟩`. -/
noncomputable def threeVertexDiagram (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ u v v' : V) : ℝ :=
  ∑ w : V, ∑ w' : V,
    (∑ z : V, twoPt G β J x₁ z * twoPt G β J z w * twoPt G β J z w' * fourPt G β J w u w' z) *
      (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') *
        expectationJ G β J (pairSrc v w ∆ pairSrc v' w'))

private lemma expectationJ_nonneg_ts {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

lemma threeVertexDiagram_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ u v v' : V) :
    0 ≤ threeVertexDiagram G β J x₁ x₂ u v v' := by
  unfold threeVertexDiagram
  refine Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun w' _ => mul_nonneg ?_
    (mul_nonneg (expectationJ_nonneg_ts G hβ hJ _) (expectationJ_nonneg_ts G hβ hJ _))
  refine Finset.sum_nonneg fun z _ => mul_nonneg (mul_nonneg (mul_nonneg
    (twoPt_nonneg_of_ferro G hβ hJ _ _) (twoPt_nonneg_of_ferro G hβ hJ _ _))
    (twoPt_nonneg_of_ferro G hβ hJ _ _)) ?_
  unfold fourPt
  exact expectationJ_nonneg_ts G hβ hJ _

open Classical in
/-- **Three-vertex hitting bound from two-target decoupling:**
`Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] · Z(∅)² ≤`
`Σ_{w,w'} Z^{x₁u,∅}[x₁ ↔ w, w'] · Z(ux₂ ∆ vw ∆ v'w') · Z(vw ∆ v'w')`. -/
theorem threeVertex_hit_le_of_twoTarget {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hD : AdcTwoTargetDecoupling G β J)
    (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') * (currentSum G β J ∅) ^ 2 ≤
      ∑ w : V, ∑ w' : V,
        doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
            (fun m => CurrentConnected G m x₁ w ∧ CurrentConnected G m x₁ w') *
          (currentSum G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') *
            currentSum G β J (pairSrc v w ∆ pairSrc v' w')) := by
  rw [doubleCurrentEventSum_reRoot₂, pairSrc_symmDiff_pairSrc_left, doubleCurrentEventSum_swap,
    pairSrc_comm x₂ u]
  refine (hD (pairSrc u x₂) x₁ u v v').trans
    ((fourCurrentTwoTargetSum_le_sum G hβ hJ (pairSrc x₁ u) (pairSrc u x₂) x₁ v v').trans ?_)
  refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun w' _ => ?_
  exact mul_le_mul_of_nonneg_left (doubleCurrentEventSum_twoConn_le G hβ hJ _ v w v' w')
    (doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _)

open Classical in
/-- **Three-vertex hitting bound, correlation form:**
`Z^{x₁x₂,∅}[x₁ ↔ u, v, v'] ≤ Z(∅)² · D₃(x₁, x₂; u, v, v')`. -/
theorem threeVertex_hit_le_diagram {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hD : AdcTwoTargetDecoupling G β J)
    (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') ≤
      (currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v' := by
  have hcs : ∀ A : Finset V, currentSum G β J A = expectationJ G β J A * currentSum G β J ∅ :=
    fun A => by rw [current_representation, div_mul_cancel₀ _ (currentSum_empty_pos G β J).ne']
  set Z0 := currentSum G β J ∅
  have hZ0 : 0 < Z0 := currentSum_empty_pos G β J
  have hstep := threeVertex_hit_le_of_twoTarget G hβ hJ hD x₁ x₂ u v v'
  have hbound : ∀ w w' : V,
      doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
          (fun m => CurrentConnected G m x₁ w ∧ CurrentConnected G m x₁ w') *
        (currentSum G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') *
          currentSum G β J (pairSrc v w ∆ pairSrc v' w')) ≤
      Z0 ^ 4 * ((∑ z : V, twoPt G β J x₁ z * twoPt G β J z w * twoPt G β J z w' *
          fourPt G β J w u w' z) *
        (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') *
          expectationJ G β J (pairSrc v w ∆ pairSrc v' w'))) := by
    intro w w'
    have h2v := sourced_doubleCurrent_twoVertex_hit_le_fourPt G hβ hJ x₁ u w w'
    rw [div_le_iff₀ (pow_pos hZ0 2)] at h2v
    have he1 := expectationJ_nonneg_ts G hβ hJ (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w')
    have he2 := expectationJ_nonneg_ts G hβ hJ (pairSrc v w ∆ pairSrc v' w')
    rw [hcs, hcs]
    calc doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
            (fun m => CurrentConnected G m x₁ w ∧ CurrentConnected G m x₁ w') *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') * Z0 *
            (expectationJ G β J (pairSrc v w ∆ pairSrc v' w') * Z0))
        ≤ ((∑ z : V, twoPt G β J x₁ z * twoPt G β J z w * twoPt G β J z w' *
              fourPt G β J w u w' z) * Z0 ^ 2) *
          (expectationJ G β J (pairSrc u x₂ ∆ pairSrc v w ∆ pairSrc v' w') * Z0 *
            (expectationJ G β J (pairSrc v w ∆ pairSrc v' w') * Z0)) :=
          mul_le_mul_of_nonneg_right h2v (by positivity)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum fun w (_ : w ∈ univ) =>
    Finset.sum_le_sum fun w' (_ : w' ∈ univ) => hbound w w'
  simp_rw [← Finset.mul_sum] at hsum
  have hfin : doubleCurrentEventSum G β J (pairSrc x₁ x₂) ∅
        (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v ∧
          CurrentConnected G m x₁ v') * Z0 ^ 2 ≤
      (Z0 ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v') * Z0 ^ 2 := by
    refine hstep.trans (hsum.trans (le_of_eq ?_))
    unfold threeVertexDiagram
    ring
  exact le_of_mul_le_mul_right hfin (pow_pos hZ0 2)

open Classical in
/-- **Re-rooted mass in correlation form:**
`Z_u[1] = Z(∅)⁴ ⟨σ_{x₁}σ_u⟩⟨σ_uσ_{x₂}⟩⟨σ_{x₃}σ_u⟩⟨σ_uσ_{x₄}⟩`. -/
theorem wInt_reRootedWeight_one_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) =
      (currentSum G β J ∅) ^ 4 *
        (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄) := by
  rw [wInt_reRootedWeight_one G hβ hJ]
  have hone : ∀ x y : V,
      doubleCurrentEventSum G β J (pairSrc x y) ∅ (fun m => CurrentConnected G m x u) =
        (currentSum G β J ∅) ^ 2 * (twoPt G β J x u * twoPt G β J u y) := by
    intro x y
    have h1 : doubleCurrentEventSum G β J (pairSrc x y) ∅ (fun m => CurrentConnected G m x u) =
        sourcePairConnSum G β J (pairSrc x y) ∅ x u := by
      unfold sourcePairConnSum doubleCurrentEventSum
      exact tsum_congr fun pq => by rw [ofEdgeFun_add]
    rw [h1, sourcePairConnSum_pairSrc_eq_mul_currentSum, pairSrc_symmDiff_pairSrc_left]
    have hZ0 : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
    unfold twoPt
    rw [current_representation, current_representation, pairSrc_comm u y]
    field_simp
  rw [hone, hone]
  ring

open Classical in
/-- **Re-rooted second moment from two-target decoupling:**
`Z_u[N_A²] ≤ Z(∅)⁴ · Σ_{v, v' ∈ A} D₃(x₁,x₂;u,v,v') · D₃(x₃,x₄;u,v,v')`. -/
theorem wInt_reRootedWeight_cardSq_le_diagram {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hD : AdcTwoTargetDecoupling G β J)
    (x₁ x₂ x₃ x₄ : V) (A : V → ℕ → Finset V) (u : V) (k : ℕ) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => reRootedAnnulusCard G A x₁ x₃ u k q ^ 2) ≤
      (currentSum G β J ∅) ^ 4 * ∑ v ∈ A u k, ∑ v' ∈ A u k,
        threeVertexDiagram G β J x₁ x₂ u v v' * threeVertexDiagram G β J x₃ x₄ u v v' := by
  rw [wInt_reRootedWeight_cardSq G hβ hJ, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun v' _ => ?_
  have h1 := threeVertex_hit_le_diagram G hβ hJ hD x₁ x₂ u v v'
  have h3 := threeVertex_hit_le_diagram G hβ hJ hD x₃ x₄ u v v'
  have hn3 := doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x₃ x₄) ∅
    (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v ∧
      CurrentConnected G m x₃ v')
  have hd1 : 0 ≤ (currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v' :=
    mul_nonneg (sq_nonneg _) (threeVertexDiagram_nonneg G hβ hJ _ _ _ _ _)
  calc _ ≤ ((currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₁ x₂ u v v') *
          ((currentSum G β J ∅) ^ 2 * threeVertexDiagram G β J x₃ x₄ u v v') :=
        mul_le_mul h1 h3 hn3 hd1
    _ = _ := by ring

open Classical in
/-- **No upper failure where the diagram is small:** if
`Σ_{v,v' ∈ A} D₃(x₁,x₂;u,v,v') D₃(x₃,x₄;u,v,v') ≤ K · G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`, then
`E_u[N_A²] ≤ K`, i.e. #114's upper failure weight at `u` vanishes. -/
theorem upperMomentBad_eq_zero_of_diagram {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (hD : AdcTwoTargetDecoupling G β J)
    (x₁ x₂ x₃ x₄ : V) (A : V → ℕ → Finset V) (u : V) (k : ℕ) (K : ℝ)
    (hK : ∑ v ∈ A u k, ∑ v' ∈ A u k,
        threeVertexDiagram G β J x₁ x₂ u v v' * threeVertexDiagram G β J x₃ x₄ u v v' ≤
      K * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄)) :
    upperMomentBad (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
      (reRootedAnnulusCard G A x₁ x₃ u k) K = 0 := by
  unfold upperMomentBad
  rw [ite_eq_left]
  rw [wInt_reRootedWeight_one_eq G hβ hJ]
  refine (wInt_reRootedWeight_cardSq_le_diagram G hβ hJ hD x₁ x₂ x₃ x₄ A u k).trans ?_
  have hZ4 : 0 ≤ (currentSum G β J ∅) ^ 4 := pow_nonneg (currentSum_empty_pos G β J).le 4
  calc (currentSum G β J ∅) ^ 4 * _ ≤ (currentSum G β J ∅) ^ 4 *
        (K * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄)) :=
      mul_le_mul_of_nonneg_left hK hZ4
    _ = _ := by ring

end FiniteGraph

/-! ## B. Infinite volume: scale-dependent upper half -/

section InfiniteVolume

/-- **Scale-dependent upper half.** As #114's `InfVol4ReRootedSecondMomentUpper`, with the
threshold `K k` at scale `k`. -/
def InfVol4ReRootedSecondMomentUpperK (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℕ → ℝ)
    (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          upperMomentBad
            (reRootedWeight (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
              (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u)
            (reRootedAnnulusCard (graphS 4 (boxFinset 4 n)) (fun u k => ivAnnulus n u.1 k)
              ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩ u k)
            (K k) ≤
        η R * fourCurrentIntersectionCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩) ∅ (pairSrc ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩) ∅
          ⟨x₁.1, h₁⟩ ⟨x₃.1, h₃⟩

/-- With a constant threshold the scale-dependent upper half is #114's upper half. -/
theorem infVol4ReRootedSecondMomentUpperK_const_iff (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℝ)
    (η : ℕ → ℝ) :
    InfVol4ReRootedSecondMomentUpperK L S (fun _ => K) η ↔
      InfVol4ReRootedSecondMomentUpper L S K η :=
  Iff.rfl

/-- **Named Prop (P35-C5a, lattice half): the three-vertex diagram at `β_c(4)`.** Eventually in
`R`, for every `L R`-separated quadruple in `B_{2R}`, eventually in `n`, in `B_n` at `β_c(4)`, for
every chosen scale `k ∈ S R` and every `u`:
`Σ_{v,v' ∈ A_k(u)} D₃(x₁,x₂;u,v,v') D₃(x₃,x₄;u,v,v') ≤ K k · G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`. -/
def InfVol4ThreeVertexDiagramBound (L : ℕ → ℕ) (S : ℕ → Finset ℕ) (K : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ k ∈ S R,
      ∀ u : {v // v ∈ boxFinset 4 n},
        ∑ v ∈ ivAnnulus n u.1 k, ∑ v' ∈ ivAnnulus n u.1 k,
            threeVertexDiagram (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ u v v' *
              threeVertexDiagram (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
                (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u v v' ≤
          K k * (twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₁.1, h₁⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₂.1, h₂⟩ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ⟨x₃.1, h₃⟩ u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u ⟨x₄.1, h₄⟩)

/-- **Reduction (P35-C5a):** two-target decoupling on every box at `β_c(4)` and the lattice
diagram bound with thresholds `K k` give the scale-dependent upper half with **no** failure
weight, `η ≡ 0`. -/
theorem reRootedSecondMomentUpperK_of_twoTarget_of_diagram {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {K : ℕ → ℝ}
    (hD : ∀ n : ℕ, AdcTwoTargetDecoupling (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound L S K) :
    InfVol4ReRootedSecondMomentUpperK L S K fun _ => 0 := by
  filter_upwards [hdiag] with R hR x₁ x₂ x₃ x₄ hsep
  filter_upwards [hR x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄ k hk
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  rw [zero_mul]
  refine le_of_eq (Finset.sum_eq_zero fun u _ => ?_)
  exact upperMomentBad_eq_zero_of_diagram G betaC_four_pos.le hJ (hD n) _ _ _ _
    (fun u k => ivAnnulus n u.1 k) u k (K k) (hn h₁ h₂ h₃ h₄ k hk u)

/-- **Constant thresholds (P35-C5a → #114):** with a constant `K` the same inputs give #114's
`InfVol4ReRootedSecondMomentUpper L S K 0`. -/
theorem reRootedSecondMomentUpper_of_twoTarget_of_diagram {L : ℕ → ℕ} {S : ℕ → Finset ℕ}
    {K : ℝ}
    (hD : ∀ n : ℕ, AdcTwoTargetDecoupling (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))))
    (hdiag : InfVol4ThreeVertexDiagramBound L S fun _ => K) :
    InfVol4ReRootedSecondMomentUpper L S K fun _ => 0 :=
  (infVol4ReRootedSecondMomentUpperK_const_iff L S K _).mp
    (reRootedSecondMomentUpperK_of_twoTarget_of_diagram hD hdiag)

end InfiniteVolume

end Triviality
end Ising
end StatMech
