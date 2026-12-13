/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCInfiniteVolumeWickNoChiLower

/-!
# Paley–Zygmund on a single annulus for two independent double currents (P35-B2a)

Let `C₁ = C_{n₁+n₃}(x₁)` and `C₂ = C_{n₂+n₄}(x₃)` be the clusters of the two independent
double currents with sources `({x₁, x₂}, ∅)` and `({x₃, x₄}, ∅)`, and let
`N_A = #(C₁ ∩ C₂ ∩ A)` for a vertex set `A`. This file proves the second-moment method for `N_A`
on every finite ferromagnetic graph, and transfers it to one sup-distance annulus
`A_k(x₁) = {4ᵏ ≤ |u - x₁|_∞ < 4^{k+1}}` of the critical 4D boxes.

## Proved without hypotheses (every finite ferromagnetic graph)

* **Independence.** The four-current sum of an event `P₁(n₁+n₃) ∧ P₂(n₂+n₄)` is the product of
  the two double-current event sums (`fourCurrent_tsum_and_eq_mul`).
* **Moments.** `Z[N_A] = Σ_{u ∈ A} Z₁[x₁ ↔ u] Z₂[x₃ ↔ u]` and
  `Z[N_A²] = Σ_{u, v ∈ A} Z₁[x₁ ↔ u, v] Z₂[x₃ ↔ u, v]`
  (`fourCurrentAnnulusIntersectCardSum_eq_sum`, `fourCurrentAnnulusIntersectCardSqSum_eq_sum`).
* **Exact first moment.** `Z[N_A] / Z∅⁴ = Σ_{u ∈ A} ⟨x₁u⟩⟨ux₂⟩⟨x₃u⟩⟨ux₄⟩`
  (`fourCurrent_annulus_first_moment_eq`).
* **Second moment.** `Z[N_A²] / Z∅⁴ ≤ Σ_{u, v ∈ A} D(x₁, x₂; u, v) D(x₃, x₄; u, v)`, with the
  switching/Lebowitz two-vertex diagram `D` of `sourced_doubleCurrent_twoVertex_hit_le`
  (`fourCurrent_annulus_second_moment_le`).
* **Paley–Zygmund.** `Z[N_A]² ≤ Z[N_A ≥ 1] · Z[N_A²]` (`fourCurrent_annulus_paley_zygmund`).

## Infinite volume (critical 4D boxes)

* `ivAnnulusSet x k` is `A_k(x)` as a finite subset of `ℤ⁴`; for large `n` the box annulus
  `ivAnnulus n x k` is exactly its preimage.
* `ivTwoVertexDiagram x y u v` is `D` with every box two-point function replaced by the
  infinite-volume `G = freePhysTwoPoint 4 β_c(4)`; the box diagram is at most it
  (`box_twoVertexDiagram_le_iv`).
* The normalised box first moment converges to
  `ivAnnulusFirstMoment = Σ_{u ∈ A_k(x₁)} G(u-x₁) G(x₂-u) G(u-x₃) G(x₄-u)`
  (`tendsto_box_annulus_first_moment`).

## Named Prop

`InfVol4AnnulusDiagramBound K` (`K : ℕ → ℝ`): at every regular scale `k` and every quadruple with
pairwise sup-distances `≥ 4^{k+2}`,
`Σ_{u, v ∈ A_k(x₁)} D_G(x₁, x₂; u, v) D_G(x₃, x₄; u, v) ≤ K k · ivAnnulusFirstMoment`.
It is a statement about `G` alone, with no currents in it. It is the infinite-volume form of the
packet's `E[N²] ≤ C · (annulus bubble) · E[N]`; it is **not** proved here (it needs IR upper
bounds together with lower bounds on `G` at the annulus scale).

## Headlines

* `infVol4_annulus_second_moment_of_diagramBound`: from `InfVol4AnnulusDiagramBound K`,
  eventually in `n`, `Z[N_{A_k}²] ≤ 2 K k · Z[N_{A_k}]` in the box `B_n` at `β_c(4)`.
* `infVol4_annulus_card_le_hit_of_diagramBound`: with Paley–Zygmund,
  eventually `Z[N_{A_k}] ≤ 2 K k · Z[N_{A_k} ≥ 1]`.
* `InfVol4SingleAnnulusHit c` (the hitting form of the P35-B1 Prop) implies
  `InfVol4SingleAnnulusIntersection c` (`infVol4SingleAnnulusIntersection_of_hit`), and the
  converse holds with `c / (2 K k)` under `InfVol4AnnulusDiagramBound K`
  (`infVol4SingleAnnulusHit_of_intersection`).

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, §§5–6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Finite graphs: independence, moments, Paley–Zygmund -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- 4-current sum weighted by the squared annulus intersection cardinality
`#(C_{n₁+n₃}(x₁) ∩ C_{n₂+n₄}(x₃) ∩ A)²`. -/
noncomputable def fourCurrentAnnulusIntersectCardSqSum (β : ℝ) (J : Sym2 V → ℝ)
    (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) : ℝ :=
  ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
    fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
      ((A.filter fun u : V =>
        CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
        CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card
          : ℝ) ^ 2

/-- The finite-graph two-vertex diagram
`D(x, y; u, v) = Σ_w ⟨xw⟩⟨wu⟩⟨wv⟩ (⟨uy⟩⟨vw⟩ + ⟨uv⟩⟨yw⟩ + ⟨uw⟩⟨yv⟩)`. -/
noncomputable def twoVertexDiagram (β : ℝ) (J : Sym2 V → ℝ) (x y u v : V) : ℝ :=
  ∑ w : V, twoPt G β J x w * twoPt G β J w u * twoPt G β J w v *
    (twoPt G β J u y * twoPt G β J v w + twoPt G β J u v * twoPt G β J y w +
      twoPt G β J u w * twoPt G β J y v)

lemma fourCurrentWeight_nonneg_pz {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V)
    (q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ))) :
    0 ≤ fourCurrentWeight G β J A₁ B₁ A₂ B₂ q := by
  unfold fourCurrentWeight
  refine mul_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_) <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

lemma doubleCurrentEventSum_nonneg_pz {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (P : Current V → Prop)
    [DecidablePred P] : 0 ≤ doubleCurrentEventSum G β J A B P := by
  unfold doubleCurrentEventSum
  refine tsum_nonneg fun pq => mul_nonneg (mul_nonneg ?_ ?_) (by split_ifs <;> norm_num) <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

lemma twoVertexDiagram_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    0 ≤ twoVertexDiagram G β J x y u v := by
  unfold twoVertexDiagram
  refine Finset.sum_nonneg fun w _ => ?_
  have t := fun a b => twoPt_nonneg_of_ferro G hβ hJ a b
  have := t x w; have := t w u; have := t w v; have := t u y; have := t v w; have := t u v
  have := t y w; have := t u w; have := t y v
  positivity

/-- **Independence of the two double currents.** -/
theorem fourCurrent_tsum_and_eq_mul {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V)
    (P₁ P₂ : Current V → Prop) [DecidablePred P₁] [DecidablePred P₂] :
    ∑' q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
        ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if P₁ (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) ∧
            P₂ (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) then 1 else 0) =
      doubleCurrentEventSum G β J A₁ B₁ P₁ * doubleCurrentEventSum G β J A₂ B₂ P₂ := by
  have hnn : ∀ (A B : Finset V) (P : Current V → Prop) [DecidablePred P]
      (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
      0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = A
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0) := by
    intro A B P _ pq
    refine mul_nonneg (mul_nonneg ?_ ?_) (by split_ifs <;> norm_num) <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  have hsn : ∀ (A B : Finset V) (P : Current V → Prop) [DecidablePred P],
      Summable fun pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) =>
        ‖(if Sharpness.sources G (ofEdgeFun G pq.1) = A
            then weight G β J (ofEdgeFun G pq.1) else 0)
          * (if Sharpness.sources G (ofEdgeFun G pq.2) = B
              then weight G β J (ofEdgeFun G pq.2) else 0)
          * (if P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) then 1 else 0)‖ := by
    intro A B P _
    exact (summable_doubleCurrentEvent G β J A B P).congr fun pq =>
      (Real.norm_of_nonneg (hnn A B P pq)).symm
  unfold doubleCurrentEventSum
  rw [tsum_mul_tsum_of_summable_norm (hsn A₁ B₁ P₁) (hsn A₂ B₂ P₂)]
  refine tsum_congr fun q => ?_
  unfold fourCurrentWeight
  by_cases h₁ : P₁ (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) <;>
    by_cases h₂ : P₂ (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) <;>
    simp [h₁, h₂]

open Classical in
/-- First moment of `N_A` as a sum over `u ∈ A` of products. -/
theorem fourCurrentAnnulusIntersectCardSum_eq_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ =
      ∑ u ∈ A, doubleCurrentEventSum G β J A₁ B₁ (fun m => CurrentConnected G m x₁ u) *
        doubleCurrentEventSum G β J A₂ B₂ (fun m => CurrentConnected G m x₃ u) := by
  classical
  unfold fourCurrentAnnulusIntersectCardSum
  have hterm : ∀ q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        ((A.filter fun u : V =>
          CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card
            : ℝ) =
      ∑ u ∈ A, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
            CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u
          then 1 else 0) := by
    intro q
    rw [← Finset.mul_sum, Finset.card_filter, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun u _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact fourCurrent_tsum_and_eq_mul G hβ hJ A₁ B₁ A₂ B₂
    (fun m => CurrentConnected G m x₁ u) (fun m => CurrentConnected G m x₃ u)

open Classical in
/-- Second moment of `N_A` as a double sum over `u, v ∈ A` of products. -/
theorem fourCurrentAnnulusIntersectCardSqSum_eq_sum {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    fourCurrentAnnulusIntersectCardSqSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ =
      ∑ u ∈ A, ∑ v ∈ A,
        doubleCurrentEventSum G β J A₁ B₁
            (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v) *
          doubleCurrentEventSum G β J A₂ B₂
            (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v) := by
  classical
  unfold fourCurrentAnnulusIntersectCardSqSum
  have hterm : ∀ q : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)),
      fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        ((A.filter fun u : V =>
          CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card
            : ℝ) ^ 2 =
      ∑ u ∈ A, ∑ v ∈ A, fourCurrentWeight G β J A₁ B₁ A₂ B₂ q *
        (if (CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ v) ∧
            (CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u ∧
              CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ v)
          then 1 else 0) := by
    intro q
    set m₁ : Current V := fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e
    set m₂ : Current V := fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e
    have hcard : ((A.filter fun u : V =>
        CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u).card : ℝ) =
        ∑ u ∈ A, (if CurrentConnected G m₁ x₁ u ∧ CurrentConnected G m₂ x₃ u
          then (1 : ℝ) else 0) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hcard, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    by_cases a : CurrentConnected G m₁ x₁ u <;> by_cases b : CurrentConnected G m₂ x₃ u <;>
      by_cases c : CurrentConnected G m₁ x₁ v <;> by_cases d : CurrentConnected G m₂ x₃ v <;>
      simp [a, b, c, d]
  rw [tsum_congr hterm, Summable.tsum_finsetSum (fun u _ => summable_sum fun v _ =>
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Summable.tsum_finsetSum (fun v _ => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ _)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact fourCurrent_tsum_and_eq_mul G hβ hJ A₁ B₁ A₂ B₂
    (fun m => CurrentConnected G m x₁ u ∧ CurrentConnected G m x₁ v)
    (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v)

open Classical in
/-- The sourced single-vertex connection sum: `Z^{xy,∅}[x ↔ u] = Z∅² ⟨xu⟩⟨uy⟩`. -/
lemma doubleCurrentEventSum_pairSrc_conn (β : ℝ) (J : Sym2 V → ℝ) (x y u : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅ (fun m => CurrentConnected G m x u) =
      (currentSum G β J ∅) ^ 2 * (twoPt G β J x u * twoPt G β J u y) := by
  have h : doubleCurrentEventSum G β J (pairSrc x y) ∅ (fun m => CurrentConnected G m x u) =
      sourcePairConnSum G β J (pairSrc x y) ∅ x u := by
    unfold sourcePairConnSum doubleCurrentEventSum
    refine tsum_congr fun pq => by rw [ofEdgeFun_add]
  have hZ : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
  rw [h, sourcePairConnSum_pairSrc_eq_mul_currentSum, pairSrc_symmDiff_pairSrc_left]
  unfold twoPt
  rw [current_representation, current_representation, pairSrc_comm y u]
  field_simp

/-- **Exact first moment:** `Z[N_A] / Z∅⁴ = Σ_{u ∈ A} ⟨x₁u⟩⟨ux₂⟩⟨x₃u⟩⟨ux₄⟩`. -/
theorem fourCurrent_annulus_first_moment_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (x₁ x₂ x₃ x₄ : V) :
    fourCurrentAnnulusIntersectCardSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ A x₁ x₃ /
        (currentSum G β J ∅) ^ 4 =
      ∑ u ∈ A, twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J x₃ u * twoPt G β J u x₄ := by
  have hZ : currentSum G β J ∅ ≠ 0 := (currentSum_empty_pos G β J).ne'
  rw [fourCurrentAnnulusIntersectCardSum_eq_sum G hβ hJ, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [doubleCurrentEventSum_pairSrc_conn, doubleCurrentEventSum_pairSrc_conn]
  field_simp

open Classical in
/-- **Second moment upper bound:**
`Z[N_A²] / Z∅⁴ ≤ Σ_{u, v ∈ A} D(x₁, x₂; u, v) D(x₃, x₄; u, v)`. -/
theorem fourCurrent_annulus_second_moment_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (x₁ x₂ x₃ x₄ : V) :
    fourCurrentAnnulusIntersectCardSqSum G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ A x₁ x₃ /
        (currentSum G β J ∅) ^ 4 ≤
      ∑ u ∈ A, ∑ v ∈ A,
        twoVertexDiagram G β J x₁ x₂ u v * twoVertexDiagram G β J x₃ x₄ u v := by
  have hZ2 : 0 < (currentSum G β J ∅) ^ 2 := pow_pos (currentSum_empty_pos G β J) 2
  rw [fourCurrentAnnulusIntersectCardSqSum_eq_sum G hβ hJ, Finset.sum_div]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := sourced_doubleCurrent_twoVertex_hit_le G hβ hJ x₁ x₂ u v
  have h2 := sourced_doubleCurrent_twoVertex_hit_le G hβ hJ x₃ x₄ u v
  have e : (currentSum G β J ∅) ^ 4 = (currentSum G β J ∅) ^ 2 * (currentSum G β J ∅) ^ 2 := by
    ring
  rw [e, mul_div_mul_comm]
  exact mul_le_mul h1 h2
    (div_nonneg (doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x₃ x₄) ∅
      (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v)) hZ2.le)
    (twoVertexDiagram_nonneg G hβ hJ x₁ x₂ u v)

/-- **Paley–Zygmund for `N_A`:** `Z[N_A]² ≤ Z[N_A ≥ 1] · Z[N_A²]`. -/
theorem fourCurrent_annulus_paley_zygmund {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) :
    (fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃) ^ 2 ≤
      fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ *
        fourCurrentAnnulusIntersectCardSqSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ := by
  classical
  set w := fourCurrentWeight G β J A₁ B₁ A₂ B₂
  let X : ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) ×
      ((↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) → ℝ := fun q =>
    ((A.filter fun u : V =>
      CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
      CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u).card : ℝ)
  have hw : ∀ q, 0 ≤ w q := fourCurrentWeight_nonneg_pz G hβ hJ A₁ B₁ A₂ B₂
  have hX : ∀ q, 0 ≤ X q := fun q => Nat.cast_nonneg _
  have hXle : ∀ q, X q ≤ A.card := fun q => by
    dsimp only [X]
    exact_mod_cast Finset.card_filter_le A _
  have hpos_iff : ∀ q, (0 < X q) ↔ ∃ u ∈ A,
      CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
      CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u := by
    intro q
    dsimp only [X]
    rw [Nat.cast_pos, Finset.card_pos]
    constructor
    · rintro ⟨u, hu⟩; rw [Finset.mem_filter] at hu; exact ⟨u, hu.1, hu.2⟩
    · rintro ⟨u, huA, hcu⟩; exact ⟨u, Finset.mem_filter.mpr ⟨huA, hcu⟩⟩
  have hhit : fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ =
      ∑' q, w q * (if 0 < X q then (1 : ℝ) else 0) := by
    unfold fourCurrentAnnulusIntersectHitSum
    refine tsum_congr fun q => ?_
    by_cases h : 0 < X q
    · simp [w, h, (hpos_iff q).mp h]
    · have hn : ¬ ∃ u ∈ A,
          CurrentConnected G (fun e => ofEdgeFun G q.1.1 e + ofEdgeFun G q.1.2 e) x₁ u ∧
          CurrentConnected G (fun e => ofEdgeFun G q.2.1 e + ofEdgeFun G q.2.2 e) x₃ u :=
        fun hc => h ((hpos_iff q).mpr hc)
      simp only [h, hn, ↓reduceIte, mul_zero]
  have hs0 : Summable fun q => w q * (if 0 < X q then (1 : ℝ) else 0) :=
    summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂ (fun q => 0 < X q)
  have hs1 : Summable fun q => w q * X q := by
    refine Summable.of_norm
      (((summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).mul_right
        (A.card : ℝ)).of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hX q)]
    exact mul_le_mul_of_nonneg_left (hXle q) (norm_nonneg _)
  have hs2 : Summable fun q => w q * (X q) ^ 2 := by
    refine Summable.of_norm
      (((summable_norm_fourCurrentWeight G β J A₁ B₁ A₂ B₂).mul_right
        ((A.card : ℝ) ^ 2)).of_nonneg_of_le (fun _ => norm_nonneg _) fun q => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hX q) (hXle q) 2) (norm_nonneg _)
  rw [hhit]
  exact tsum_paley_zygmund_mul hw hX hs0 hs1 hs2

/-- `Z[N_A] ≤ K · Z[N_A ≥ 1]` as soon as `Z[N_A²] ≤ K · Z[N_A]` (`K ≥ 0`). -/
theorem fourCurrent_annulus_card_le_hit_of_sq_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ A : Finset V) (x₁ x₃ : V) {K : ℝ}
    (hK : 0 ≤ K)
    (hsq : fourCurrentAnnulusIntersectCardSqSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ ≤
      K * fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃) :
    fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ ≤
      K * fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ := by
  have hN0 : 0 ≤ fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ := by
    classical
    rw [fourCurrentAnnulusIntersectCardSum_eq_sum G hβ hJ]
    exact Finset.sum_nonneg fun u _ => mul_nonneg
      (doubleCurrentEventSum_nonneg_pz G hβ hJ A₁ B₁ (fun m => CurrentConnected G m x₁ u))
      (doubleCurrentEventSum_nonneg_pz G hβ hJ A₂ B₂ (fun m => CurrentConnected G m x₃ u))
  set N := fourCurrentAnnulusIntersectCardSum G β J A₁ B₁ A₂ B₂ A x₁ x₃
  set H := fourCurrentAnnulusIntersectHitSum G β J A₁ B₁ A₂ B₂ A x₁ x₃
  have hpz := fourCurrent_annulus_paley_zygmund G hβ hJ A₁ B₁ A₂ B₂ A x₁ x₃
  have hH : 0 ≤ H := by
    unfold H fourCurrentAnnulusIntersectHitSum
    exact tsum_nonneg fun q => mul_nonneg (fourCurrentWeight_nonneg_pz G hβ hJ _ _ _ _ q)
      (by split_ifs <;> norm_num)
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; exact mul_nonneg hK hH
  · have : N * N ≤ (K * H) * N := by
      calc N * N = N ^ 2 := (sq N).symm
        _ ≤ H * fourCurrentAnnulusIntersectCardSqSum G β J A₁ B₁ A₂ B₂ A x₁ x₃ := hpz
        _ ≤ H * (K * N) := mul_le_mul_of_nonneg_left hsq hH
        _ = (K * H) * N := by ring
    exact le_of_mul_le_mul_right this hpos

end FiniteGraph

/-! ## B. The annulus as a subset of `ℤ⁴` -/

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

section AnnulusSet

/-- Radius of a box containing `A_k(x)`. -/
def ivAnnulusRadius (x : Site 4) (k : ℕ) : ℕ :=
  (Finset.univ.sup fun i : Fin 4 => (x i).natAbs) + 4 ^ (k + 1)

/-- The sup-distance annulus `A_k(x) = {u : 4ᵏ ≤ |u - x|_∞ < 4^{k+1}}` as a finite subset of
`ℤ⁴`. -/
noncomputable def ivAnnulusSet (x : Site 4) (k : ℕ) : Finset (Site 4) :=
  (boxFinset 4 (ivAnnulusRadius x k)).filter fun u =>
    4 ^ k ≤ supDist x u ∧ supDist x u < 4 ^ (k + 1)

lemma mem_box_of_supDist_lt {x u : Site 4} {k : ℕ} (h : supDist x u < 4 ^ (k + 1)) :
    u ∈ boxFinset 4 (ivAnnulusRadius x k) := by
  rw [mem_boxFinset]
  intro i
  have hi : (u i - x i).natAbs ≤ supDist x u :=
    Finset.le_sup (f := fun j : Fin 4 => (u j - x j).natAbs) (Finset.mem_univ i)
  have hx : (x i).natAbs ≤ Finset.univ.sup fun j : Fin 4 => (x j).natAbs :=
    Finset.le_sup (f := fun j : Fin 4 => (x j).natAbs) (Finset.mem_univ i)
  have htri : (u i).natAbs ≤ (u i - x i).natAbs + (x i).natAbs := by
    have := Int.natAbs_add_le (u i - x i) (x i)
    simpa using this
  unfold ivAnnulusRadius
  omega

lemma mem_ivAnnulusSet {x u : Site 4} {k : ℕ} :
    u ∈ ivAnnulusSet x k ↔ 4 ^ k ≤ supDist x u ∧ supDist x u < 4 ^ (k + 1) := by
  unfold ivAnnulusSet
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_box_of_supDist_lt h.2, h⟩⟩

/-- Every point of `A_k(x)` lies in all large boxes. -/
lemma eventually_ivAnnulusSet_subset (x : Site 4) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ivAnnulusSet x k ⊆ boxFinset 4 n := by
  filter_upwards [eventually_ge_atTop (ivAnnulusRadius x k)] with n hn u hu
  exact boxFinset_mono hn ((Finset.mem_filter.mp hu).1)

/-- Sums over the box annulus `ivAnnulus n x k` are sums over `A_k(x)` once the box contains
`A_k(x)`. -/
lemma sum_ivAnnulus_eq {n : ℕ} {x : Site 4} {k : ℕ} (hsub : ivAnnulusSet x k ⊆ boxFinset 4 n)
    (f : Site 4 → ℝ) :
    ∑ u ∈ ivAnnulus n x k, f u.1 = ∑ u ∈ ivAnnulusSet x k, f u := by
  refine Finset.sum_bij (fun u _ => u.1) (fun u hu => ?_) (fun a _ b _ h => Subtype.ext h)
    (fun u hu => ⟨⟨u, hsub hu⟩, ?_, rfl⟩) (fun _ _ => rfl)
  · simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    exact mem_ivAnnulusSet.mpr hu
  · simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and]
    exact mem_ivAnnulusSet.mp hu

end AnnulusSet

/-! ## C. Infinite-volume diagrams and the named Prop -/

section InfiniteVolume

lemma Gc_sub_comm (a b : Site 4) : Gc (a - b) = Gc (b - a) := by
  rw [← ivTwo_eq b a, ← ivTwo_eq a b]
  unfold ivTwo
  congr 1
  funext ω
  ring

/-- Infinite-volume two-vertex diagram, written with the `w`-dependent factors as
`ivTree`s: `D_G(x, y; u, v) = G(y-u) T(x,u,v,v) + G(v-u) T(x,u,v,y) + G(v-y) T(x,u,v,u)`,
where `T(x,u,v,z) = Σ_w G(w-x) G(w-u) G(w-v) G(w-z)`. -/
noncomputable def ivTwoVertexDiagram (x y u v : Site 4) : ℝ :=
  Gc (y - u) * ivTree x u v v + Gc (v - u) * ivTree x u v y + Gc (v - y) * ivTree x u v u

lemma ivTwoVertexDiagram_nonneg (x y u v : Site 4) : 0 ≤ ivTwoVertexDiagram x y u v := by
  unfold ivTwoVertexDiagram
  have := Gc_nonneg (y - u); have := Gc_nonneg (v - u); have := Gc_nonneg (v - y)
  have := ivTree_nonneg x u v v; have := ivTree_nonneg x u v y; have := ivTree_nonneg x u v u
  positivity

/-- Infinite-volume first moment `Σ_{u ∈ A_k(x₁)} G(u-x₁) G(x₂-u) G(u-x₃) G(x₄-u)`. -/
noncomputable def ivAnnulusFirstMoment (k : ℕ) (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ∑ u ∈ ivAnnulusSet x₁ k, Gc (u - x₁) * Gc (x₂ - u) * Gc (u - x₃) * Gc (x₄ - u)

/-- Infinite-volume diagrammatic second moment
`Σ_{u, v ∈ A_k(x₁)} D_G(x₁, x₂; u, v) D_G(x₃, x₄; u, v)`. -/
noncomputable def ivAnnulusSecondDiagram (k : ℕ) (x₁ x₂ x₃ x₄ : Site 4) : ℝ :=
  ∑ u ∈ ivAnnulusSet x₁ k, ∑ v ∈ ivAnnulusSet x₁ k,
    ivTwoVertexDiagram x₁ x₂ u v * ivTwoVertexDiagram x₃ x₄ u v

lemma ivAnnulusFirstMoment_nonneg (k : ℕ) (x₁ x₂ x₃ x₄ : Site 4) :
    0 ≤ ivAnnulusFirstMoment k x₁ x₂ x₃ x₄ := by
  unfold ivAnnulusFirstMoment
  refine Finset.sum_nonneg fun u _ => ?_
  have := Gc_nonneg (u - x₁); have := Gc_nonneg (x₂ - u); have := Gc_nonneg (u - x₃)
  have := Gc_nonneg (x₄ - u)
  positivity

/-- **Named Prop (the P35-B2a analytic input).** At every regular scale `k` and every quadruple
with six pairwise sup-distances `≥ 4^{k+2}`, the infinite-volume diagrammatic second moment of
`N_{A_k(x₁)}` is at most `K k` times its first moment. -/
def InfVol4AnnulusDiagramBound (K : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, IvRegularScale k → ∀ x₁ x₂ x₃ x₄ : Site 4, IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄ →
    ivAnnulusSecondDiagram k x₁ x₂ x₃ x₄ ≤ K k * ivAnnulusFirstMoment k x₁ x₂ x₃ x₄

/-- The box two-vertex diagram at `β_c(4)` is at most the infinite-volume one. -/
lemma box_twoVertexDiagram_le_iv {n : ℕ} (x y u v : {w // w ∈ boxFinset 4 n}) :
    twoVertexDiagram (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x y u v ≤
      ivTwoVertexDiagram x.1 y.1 u.1 v.1 := by
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  have t0 : ∀ a b : {w // w ∈ boxFinset 4 n}, 0 ≤ twoPt G (Ising.betaC 4) J a b :=
    fun a b => twoPt_nonneg_of_ferro G betaC_four_pos.le hJ a b
  have t1 : ∀ a b : {w // w ∈ boxFinset 4 n}, twoPt G (Ising.betaC 4) J a b ≤ Gc (b.1 - a.1) := by
    intro a b
    simp only [G, J]
    rw [twoPt_graphS_unitEdge_eq_freeCorr]
    exact freeCorr_le_freePhysTwoPoint_sub betaC_four_pos.le _ _ _
  have t2 : ∀ a b : {w // w ∈ boxFinset 4 n}, twoPt G (Ising.betaC 4) J a b ≤ Gc (a.1 - b.1) :=
    fun a b => (t1 a b).trans_eq (Gc_sub_comm _ _)
  have hsum : ∀ z : Site 4, ∑ w : {w // w ∈ boxFinset 4 n},
      Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1) * Gc (w.1 - z) ≤ ivTree x.1 u.1 v.1 z := by
    intro z
    rw [Finset.sum_coe_sort (boxFinset 4 n)
      (fun w => Gc (w - x.1) * Gc (w - u.1) * Gc (w - v.1) * Gc (w - z))]
    exact (ivTree_summable x.1 u.1 v.1 z).sum_le_tsum _ fun w _ => by
      have := Gc_nonneg (w - x.1); have := Gc_nonneg (w - u.1); have := Gc_nonneg (w - v.1)
      have := Gc_nonneg (w - z); positivity
  unfold twoVertexDiagram ivTwoVertexDiagram
  have hterm : ∀ w : {w // w ∈ boxFinset 4 n},
      twoPt G (Ising.betaC 4) J x w * twoPt G (Ising.betaC 4) J w u *
          twoPt G (Ising.betaC 4) J w v *
        (twoPt G (Ising.betaC 4) J u y * twoPt G (Ising.betaC 4) J v w +
          twoPt G (Ising.betaC 4) J u v * twoPt G (Ising.betaC 4) J y w +
          twoPt G (Ising.betaC 4) J u w * twoPt G (Ising.betaC 4) J y v) ≤
      Gc (y.1 - u.1) * (Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1) * Gc (w.1 - v.1)) +
      Gc (v.1 - u.1) * (Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1) * Gc (w.1 - y.1)) +
      Gc (v.1 - y.1) * (Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1) * Gc (w.1 - u.1)) := by
    intro w
    have a1 := t1 x w; have a2 := t2 w u; have a3 := t2 w v; have a4 := t1 u y
    have a5 := t1 v w; have a6 := t1 u v; have a7 := t1 y w; have a8 := t1 u w
    have a9 := t1 y v
    have b1 := t0 x w; have b2 := t0 w u; have b3 := t0 w v; have b4 := t0 u y
    have b5 := t0 v w; have b6 := t0 u v; have b7 := t0 y w; have b8 := t0 u w
    have b9 := t0 y v
    have hp : twoPt G (Ising.betaC 4) J x w * twoPt G (Ising.betaC 4) J w u *
        twoPt G (Ising.betaC 4) J w v ≤ Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1) :=
      mul_le_mul (mul_le_mul a1 a2 b2 (b1.trans a1)) a3 b3
        (mul_nonneg (b1.trans a1) (b2.trans a2))
    have hs : twoPt G (Ising.betaC 4) J u y * twoPt G (Ising.betaC 4) J v w +
        twoPt G (Ising.betaC 4) J u v * twoPt G (Ising.betaC 4) J y w +
        twoPt G (Ising.betaC 4) J u w * twoPt G (Ising.betaC 4) J y v ≤
        Gc (y.1 - u.1) * Gc (w.1 - v.1) + Gc (v.1 - u.1) * Gc (w.1 - y.1) +
          Gc (w.1 - u.1) * Gc (v.1 - y.1) :=
      add_le_add (add_le_add (mul_le_mul a4 a5 b5 (b4.trans a4))
        (mul_le_mul a6 a7 b7 (b6.trans a6))) (mul_le_mul a8 a9 b9 (b8.trans a8))
    have hpn : 0 ≤ twoPt G (Ising.betaC 4) J x w * twoPt G (Ising.betaC 4) J w u *
        twoPt G (Ising.betaC 4) J w v := by positivity
    have hsn : 0 ≤ Gc (y.1 - u.1) * Gc (w.1 - v.1) + Gc (v.1 - u.1) * Gc (w.1 - y.1) +
        Gc (w.1 - u.1) * Gc (v.1 - y.1) := by
      have := Gc_nonneg (y.1 - u.1); have := Gc_nonneg (w.1 - v.1)
      have := Gc_nonneg (v.1 - u.1); have := Gc_nonneg (w.1 - y.1)
      have := Gc_nonneg (w.1 - u.1); have := Gc_nonneg (v.1 - y.1); positivity
    calc _ ≤ (Gc (w.1 - x.1) * Gc (w.1 - u.1) * Gc (w.1 - v.1)) *
          (Gc (y.1 - u.1) * Gc (w.1 - v.1) + Gc (v.1 - u.1) * Gc (w.1 - y.1) +
            Gc (w.1 - u.1) * Gc (v.1 - y.1)) :=
          mul_le_mul hp hs (by positivity) ((hpn.trans hp))
      _ = _ := by ring
  refine (Finset.sum_le_sum fun w _ => hterm w).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Finset.mul_sum]
  exact add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (hsum v.1) (Gc_nonneg _))
    (mul_le_mul_of_nonneg_left (hsum y.1) (Gc_nonneg _)))
    (mul_le_mul_of_nonneg_left (hsum u.1) (Gc_nonneg _))

/-- Box first-moment summand as box integrals. -/
noncomputable def boxFirstTerm (n : ℕ) (x₁ x₂ x₃ x₄ u : Site 4) : ℝ :=
  (∫ ω, spinProd (pairSrc x₁ u) ω
      ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
    (∫ ω, spinProd (pairSrc u x₂) ω
      ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
    (∫ ω, spinProd (pairSrc x₃ u) ω
      ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4)))) *
    (∫ ω, spinProd (pairSrc u x₄) ω
      ∂(freeMeasure 4 n (Ising.betaC 4) 0 : MeasureTheory.Measure (ConfigSpace (Site 4))))

/-- The box first moment over `A_k(x₁)` converges to `ivAnnulusFirstMoment`. -/
theorem tendsto_box_annulus_first_moment (k : ℕ) (x₁ x₂ x₃ x₄ : Site 4) :
    Tendsto (fun n => ∑ u ∈ ivAnnulusSet x₁ k, boxFirstTerm n x₁ x₂ x₃ x₄ u) atTop
      (nhds (ivAnnulusFirstMoment k x₁ x₂ x₃ x₄)) := by
  unfold ivAnnulusFirstMoment
  refine tendsto_finsetSum _ fun u _ => ?_
  have h := (((tendsto_box_twoPt x₁ u).mul (tendsto_box_twoPt u x₂)).mul
    (tendsto_box_twoPt x₃ u)).mul (tendsto_box_twoPt u x₄)
  rw [ivTwo_eq, ivTwo_eq, ivTwo_eq, ivTwo_eq] at h
  exact h

/-- Box first moment of `N_{A_k(x₁)}`, normalised, as a sum over `A_k(x₁)` of box integrals. -/
lemma box_first_moment_eq {n k : ℕ} {x₁ x₂ x₃ x₄ : Site 4} (h₁ : x₁ ∈ boxFinset 4 n)
    (h₂ : x₂ ∈ boxFinset 4 n) (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n)
    (hsub : ivAnnulusSet x₁ k ⊆ boxFinset 4 n) :
    fourCurrentAnnulusIntersectCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
        (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
        ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ /
      (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 4 =
      ∑ u ∈ ivAnnulusSet x₁ k, boxFirstTerm n x₁ x₂ x₃ x₄ u := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ => unitEdgeCoupling_nonneg G e
  rw [fourCurrent_annulus_first_moment_eq G betaC_four_pos.le hJ]
  rw [← sum_ivAnnulus_eq hsub]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold boxFirstTerm
  rw [integral_freeMeasure_spinProd_pairSrc h₁ u.2, integral_freeMeasure_spinProd_pairSrc u.2 h₂,
    integral_freeMeasure_spinProd_pairSrc h₃ u.2, integral_freeMeasure_spinProd_pairSrc u.2 h₄]

/-- A nonnegative limit `a` of `aₙ` satisfies `a ≤ 2 aₙ` eventually, provided `aₙ ≥ 0`. -/
lemma eventually_le_two_mul_of_tendsto {f : ℕ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hf : Tendsto f atTop (nhds a)) (hf0 : ∀ᶠ n in atTop, 0 ≤ f n) :
    ∀ᶠ n in atTop, a ≤ 2 * f n := by
  rcases ha.eq_or_lt with h0 | hpos
  · filter_upwards [hf0] with n hn
    rw [← h0]; linarith
  · filter_upwards [hf.eventually (lt_mem_nhds (by linarith : a / 2 < a))] with n hn
    linarith

/-- **Second-moment bound in the critical boxes from the diagram Prop:**
eventually in `n`, `Z[N_{A_k}²] ≤ 2 K k · Z[N_{A_k}]`. -/
theorem infVol4_annulus_second_moment_of_diagramBound {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k)
    (h : InfVol4AnnulusDiagramBound K) (k : ℕ) (hk : IvRegularScale k)
    (x₁ x₂ x₃ x₄ : Site 4) (hsep : IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄) :
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      fourCurrentAnnulusIntersectCardSqSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        2 * K k * fourCurrentAnnulusIntersectCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ := by
  have hD := h k hk x₁ x₂ x₃ x₄ hsep
  have hF0 := ivAnnulusFirstMoment_nonneg k x₁ x₂ x₃ x₄
  have hsub := eventually_ivAnnulusSet_subset x₁ k
  have hf0 : ∀ᶠ n in atTop, 0 ≤ ∑ u ∈ ivAnnulusSet x₁ k, boxFirstTerm n x₁ x₂ x₃ x₄ u := by
    filter_upwards [hsub, eventually_mem_boxFinset x₁, eventually_mem_boxFinset x₂,
      eventually_mem_boxFinset x₃, eventually_mem_boxFinset x₄] with n hs h₁ h₂ h₃ h₄
    rw [← box_first_moment_eq h₁ h₂ h₃ h₄ hs]
    have hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
        0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e :=
      fun e _ => unitEdgeCoupling_nonneg _ e
    refine div_nonneg ?_ (pow_nonneg (currentSum_empty_pos _ _ _).le 4)
    classical
    rw [fourCurrentAnnulusIntersectCardSum_eq_sum _ betaC_four_pos.le hJ]
    exact Finset.sum_nonneg fun u _ => mul_nonneg
      (doubleCurrentEventSum_nonneg_pz _ betaC_four_pos.le hJ _ _
        (fun m => CurrentConnected _ m _ u))
      (doubleCurrentEventSum_nonneg_pz _ betaC_four_pos.le hJ _ _
        (fun m => CurrentConnected _ m _ u))
  have hlim := eventually_le_two_mul_of_tendsto hF0
    (tendsto_box_annulus_first_moment k x₁ x₂ x₃ x₄) hf0
  filter_upwards [hsub, hlim] with n hs hl h₁ h₂ h₃ h₄
  set G := graphS 4 (boxFinset 4 n)
  set J := unitEdgeCoupling G
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e := fun e _ => unitEdgeCoupling_nonneg G e
  set Z := currentSum G (Ising.betaC 4) J ∅
  have hZ4 : 0 < Z ^ 4 := pow_pos (currentSum_empty_pos G _ J) 4
  set N := fourCurrentAnnulusIntersectCardSum G (Ising.betaC 4) J
    (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
    ⟨x₁, h₁⟩ ⟨x₃, h₃⟩
  set N2 := fourCurrentAnnulusIntersectCardSqSum G (Ising.betaC 4) J
    (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
    ⟨x₁, h₁⟩ ⟨x₃, h₃⟩
  have hN : N / Z ^ 4 = ∑ u ∈ ivAnnulusSet x₁ k, boxFirstTerm n x₁ x₂ x₃ x₄ u :=
    box_first_moment_eq h₁ h₂ h₃ h₄ hs
  have hN2 : N2 / Z ^ 4 ≤ ivAnnulusSecondDiagram k x₁ x₂ x₃ x₄ := by
    refine (fourCurrent_annulus_second_moment_le G betaC_four_pos.le hJ _ _ _ _ _).trans ?_
    have hstep : ∀ u v : {w // w ∈ boxFinset 4 n},
        twoVertexDiagram G (Ising.betaC 4) J ⟨x₁, h₁⟩ ⟨x₂, h₂⟩ u v *
            twoVertexDiagram G (Ising.betaC 4) J ⟨x₃, h₃⟩ ⟨x₄, h₄⟩ u v ≤
          ivTwoVertexDiagram x₁ x₂ u.1 v.1 * ivTwoVertexDiagram x₃ x₄ u.1 v.1 :=
      fun u v => mul_le_mul (box_twoVertexDiagram_le_iv _ _ u v)
        (box_twoVertexDiagram_le_iv _ _ u v)
        (twoVertexDiagram_nonneg G betaC_four_pos.le hJ _ _ _ _)
        (ivTwoVertexDiagram_nonneg _ _ _ _)
    refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hstep u v).trans
      (le_of_eq ?_)
    unfold ivAnnulusSecondDiagram
    rw [sum_ivAnnulus_eq hs (fun a => ∑ v ∈ ivAnnulus n x₁ k,
      ivTwoVertexDiagram x₁ x₂ a v.1 * ivTwoVertexDiagram x₃ x₄ a v.1)]
    refine Finset.sum_congr rfl fun u _ => ?_
    exact sum_ivAnnulus_eq hs (fun b => ivTwoVertexDiagram x₁ x₂ u b * ivTwoVertexDiagram x₃ x₄ u b)
  have key : N2 / Z ^ 4 ≤ 2 * K k * (N / Z ^ 4) := by
    rw [hN]
    calc N2 / Z ^ 4 ≤ ivAnnulusSecondDiagram k x₁ x₂ x₃ x₄ := hN2
      _ ≤ K k * ivAnnulusFirstMoment k x₁ x₂ x₃ x₄ := hD
      _ ≤ K k * (2 * ∑ u ∈ ivAnnulusSet x₁ k, boxFirstTerm n x₁ x₂ x₃ x₄ u) :=
          mul_le_mul_of_nonneg_left hl (hK k)
      _ = _ := by ring
  rw [mul_div_assoc', div_le_div_iff_of_pos_right hZ4] at key
  exact key

/-- **Paley–Zygmund on one regular annulus from the diagram Prop:**
eventually in `n`, `Z[N_{A_k}] ≤ 2 K k · Z[N_{A_k} ≥ 1]`. -/
theorem infVol4_annulus_card_le_hit_of_diagramBound {K : ℕ → ℝ} (hK : ∀ k, 0 ≤ K k)
    (h : InfVol4AnnulusDiagramBound K) (k : ℕ) (hk : IvRegularScale k)
    (x₁ x₂ x₃ x₄ : Site 4) (hsep : IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄) :
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      fourCurrentAnnulusIntersectCardSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        2 * K k * fourCurrentAnnulusIntersectHitSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ := by
  filter_upwards [infVol4_annulus_second_moment_of_diagramBound hK h k hk x₁ x₂ x₃ x₄ hsep]
    with n hn h₁ h₂ h₃ h₄
  exact fourCurrent_annulus_card_le_hit_of_sq_le _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _
    (mul_nonneg (by norm_num) (hK k)) (hn h₁ h₂ h₃ h₄)

/-- **Hitting form of the single-annulus Prop.** As `InfVol4SingleAnnulusIntersection c`, with
`Z[N_{A_k} ≥ 1]` in place of `Z[N_{A_k}]`. -/
def InfVol4SingleAnnulusHit (c : ℝ) : Prop :=
  ∀ k : ℕ, IvRegularScale k → ∀ x₁ x₂ x₃ x₄ : Site 4, IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄ →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      c * fourCurrentClusterIntersectSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        fourCurrentAnnulusIntersectHitSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩

/-- The hitting form implies the P35-B1 cardinality form. -/
theorem infVol4SingleAnnulusIntersection_of_hit {c : ℝ} (h : InfVol4SingleAnnulusHit c) :
    InfVol4SingleAnnulusIntersection c := by
  intro k hk x₁ x₂ x₃ x₄ hsep
  filter_upwards [h k hk x₁ x₂ x₃ x₄ hsep] with n hn h₁ h₂ h₃ h₄
  exact (hn h₁ h₂ h₃ h₄).trans (fourCurrentAnnulusIntersectHitSum_le_cardSum _
    betaC_four_pos.le (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ _)

/-- Conversely, under the diagram Prop the cardinality form gives the hitting form, with the
constant `c / (2 K k)` at scale `k`. -/
theorem infVol4SingleAnnulusHit_of_intersection {c : ℝ} {K : ℕ → ℝ} (hK : ∀ k, 0 < K k)
    (hD : InfVol4AnnulusDiagramBound K) (h : InfVol4SingleAnnulusIntersection c) (k : ℕ)
    (hk : IvRegularScale k) (x₁ x₂ x₃ x₄ : Site 4)
    (hsep : IvSeparated4 (4 ^ (k + 2)) x₁ x₂ x₃ x₄) :
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁ ∈ boxFinset 4 n) (h₂ : x₂ ∈ boxFinset 4 n)
      (h₃ : x₃ ∈ boxFinset 4 n) (h₄ : x₄ ∈ boxFinset 4 n),
      c / (2 * K k) * fourCurrentClusterIntersectSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ ≤
        fourCurrentAnnulusIntersectHitSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
          (pairSrc ⟨x₁, h₁⟩ ⟨x₂, h₂⟩) ∅ (pairSrc ⟨x₃, h₃⟩ ⟨x₄, h₄⟩) ∅ (ivAnnulus n x₁ k)
          ⟨x₁, h₁⟩ ⟨x₃, h₃⟩ := by
  filter_upwards [h k hk x₁ x₂ x₃ x₄ hsep, infVol4_annulus_card_le_hit_of_diagramBound
    (fun k => (hK k).le) hD k hk x₁ x₂ x₃ x₄ hsep] with n hn hp h₁ h₂ h₃ h₄
  have h2K : 0 < 2 * K k := by have := hK k; positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ h2K]
  calc c * _ ≤ _ := hn h₁ h₂ h₃ h₄
    _ ≤ 2 * K k * _ := hp h₁ h₂ h₃ h₄
    _ = _ := by ring

end InfiniteVolume

end Triviality
end Ising
end StatMech
