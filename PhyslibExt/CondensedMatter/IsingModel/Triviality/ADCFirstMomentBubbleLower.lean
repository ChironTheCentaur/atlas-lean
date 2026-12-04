/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.IsingTorusLimitSubcritical

/-!
# Sharp first-moment lower bound and the wide bubble lower bound (P35-C12c)

## Part 1. One connection, from below (finite graphs, proved)

On every finite ferromagnetic graph (`β ≥ 0`, `J ≥ 0`), with `Z₀ = Z(∅)` and `G = ⟨σσ⟩`,
`dce_firstMoment_conn_ge` proves

  `Z^{x₁u, ux₂}[u ↔ v] ≥ Z₀² G(x₁,v) G(u,v) G(u,x₂)`.

Proof (the planner's route, checked): on `{u ↮ v}` the cluster of `v` avoids `x₁, u, x₂` (both
source pairs are connected), so conditioning on it factorizes the right current and Griffiths II
gives `Z^{x₁u, ux₂}[u ↮ v] ≤ G(u,x₂) Z^{x₁u, ∅}[u ↮ v]` (`dce_pairPair_notConn_le`, from the
general `dce_le_of_cluster_right`). By `{u, v}` switching, `Z^{x₁u, ∅}[u ↔ v] = Z(x₁v) Z(uv)`;
subtracting from `Z(x₁u) Z(ux₂)` gives the bound. Two consequences:

* `dce_firstMoment_conn_ge_symm`: `≥ Z₀² G(x₁,u) G(u,v) G(v,x₂)` (exchange the pairs);
* `dce_firstMoment_conn_ge_sq`: `≥ Z₀² G(x₁,u) G(u,x₂) G(u,v)²`, via the switching form of
  Griffiths II `G(x,u) G(u,v) ≤ G(x,v)` (`twoPt_mul_twoPt_le`).

## Part 2. The global wide count (finite graphs, proved)

For a vertex set `W` (the wide annulus `A_wide(u, j)`), `pairConnCount W u` counts the `v ∈ W`
connected to `u` in both summed currents. For the re-rooted weight of #111 / #132 (sources
`x₁x₂, ∅, x₃x₄, ∅`, weighted by `u ∈ C₁ ∩ C₂`):

* `wInt_reRooted_pairConnCount_ge`:
  `Z_u[N] ≥ Z₀⁴ Σ_{v ∈ W} G(x₁,v) G(u,v) G(u,x₂) · G(x₃,v) G(u,v) G(u,x₄)`,
  so the bubble enters as `G(u,v)²`, not `G(u,v)⁴`;
* `wInt_reRooted_one_eq`: `Z_u[1] = Z₀⁴ G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`;
* `reRooted_pairConnCount_ratio_ge` (no `Z₀`):
  `Z_u[1] · Σ_{v ∈ W} G(x₁,v) G(x₃,v) G(u,v)² ≤ G(x₁,u) G(x₃,u) · Z_u[N]`.

## Part 3. Interior lower bound and the box form

The planner asked for `G_{Λ_n}(x,y) ≥ (1/2) freePhysTwoPoint (y - x)` on a fixed box; it was checked
before use. It holds, for every `c < 1` in place of `1/2` and every `β ≥ 0`, eventually in `n`,
uniformly over `x, y ∈ B_M` (`freeCorr_box_ge_uniform`): a translate of `B_{n-M}` around `x` sits
inside `B_n` (`freeCorr_mono_subset`, `freeCorr_translate`), and the box two-point function of
`B_{n-M}` tends to the infinite-volume one. It is not uniform in `M`.

`ivRW_pairConnCount_ge_freePhys` puts Parts 2 and 3 together at `β_c(4)` for #132's measure
`ivRW`: eventually in `n`, for all sources, roots and `W` inside `B_M`,
`Z_u[N] ≥ (1/2)⁶ Z₀⁴ Σ_{v ∈ W} Φ(v-x₁) Φ(v-u) Φ(x₂-u) Φ(v-x₃) Φ(v-u) Φ(x₄-u)`, with
`Φ = freePhysTwoPoint 4 (β_c 4)`.

## Not done here

* The block scale weight `β R j` and the first-moment Prop `InfVol4WideFirstMomentLowerOn` itself:
  that needs a lower bound on `Σ_{v ∈ A_wide} Φ(v-x₁) Φ(v-x₃) Φ(v-u)² / (Φ(u-x₁) Φ(u-x₃))`
  uniformly over good `u`, i.e. a Harnack-type comparison `Φ(v-xᵢ) ≳ Φ(u-xᵢ)` on the wide annulus.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, Lemma 6.2.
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

/-! ## Part 1: one connection from below -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma expectationJ_nonneg_fm {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

private lemma couplingIn_univ_fm (J : Sym2 V → ℝ) : couplingIn J (univ : Finset V) = J := by
  funext e
  unfold couplingIn
  simp [edgeInside]

private lemma couplingIn_nonneg_fm {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := fun e he => by
  unfold couplingIn
  split_ifs
  · exact hJ e he
  · exact le_rfl

private lemma expectationJ_couplingIn_le_fm {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) :
    expectationJ G β (couplingIn J S) A ≤ expectationJ G β J A := by
  have h := expectationJ_couplingIn_mono G hβ hJ (Finset.subset_univ S) A
  rwa [couplingIn_univ_fm] at h

private lemma ite_one_nonneg_fm (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by
  split_ifs <;> norm_num

private lemma doubleCurrentSummand_nonneg_fm {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V)
    (pq : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)) :
    0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = A then weight G β J (ofEdgeFun G pq.1)
        else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B then weight G β J (ofEdgeFun G pq.2)
        else 0) := by
  refine mul_nonneg ?_ ?_ <;>
    (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)

omit [Fintype V] [DecidableEq V] in
private lemma sy {G : SimpleGraph V} {m : Current V} {x y : V} (h : CurrentConnected G m x y) :
    CurrentConnected G m y x := CurrentConnected.symm G h

omit [Fintype V] [DecidableEq V] in
private lemma tr {G : SimpleGraph V} {m : Current V} {x y z : V} (h : CurrentConnected G m x y)
    (h' : CurrentConnected G m y z) : CurrentConnected G m x z := CurrentConnected.trans G h h'

/-- `G(x,y) ≥ 0` on a ferromagnetic graph. -/
lemma twoPt_nonneg_fm {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y : V) : 0 ≤ twoPt G β J x y :=
  expectationJ_nonneg_fm G hβ hJ _

/-- `G(x,y) = G(y,x)`. -/
lemma twoPt_comm_fm (β : ℝ) (J : Sym2 V → ℝ) (x y : V) : twoPt G β J x y = twoPt G β J y x := by
  unfold twoPt
  rw [pairSrc_comm]

/-- `Z(xy) = G(x,y) Z(∅)`. -/
lemma currentSum_pairSrc_eq (β : ℝ) (J : Sym2 V → ℝ) (x y : V) :
    currentSum G β J (pairSrc x y) = twoPt G β J x y * currentSum G β J ∅ :=
  currentSum_eq_expectationJ_mul_ws G β J _

/-- **Cluster bound, right current only:** under the hypotheses of `dce_le_of_cluster`,
`Z^{A,B}[P] ≤ ⟨σ_B⟩ Z^{A,∅}[Q]`: only the right current is factorized away. -/
theorem dce_le_of_cluster_right {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (g : V) (F : Finset (Finset V))
    (hF : ∀ S ∈ F, g ∉ S ∧ A ⊆ S ∧ B ⊆ S) {P Q : Current V → Prop} [DecidablePred P]
    [DecidablePred Q] (hP : ∀ m, P m → notConnComp G m g ∈ F)
    (hQ : ∀ m, notConnComp G m g ∈ F → Q m) :
    doubleCurrentEventSum G β J A B P ≤
      expectationJ G β J B * doubleCurrentEventSum G β J A ∅ Q := by
  refine (dce_le_sum_cluster_ws G hβ hJ A B g F hP).trans ?_
  have hJS := couplingIn_nonneg_fm G hJ
  have hstep : ∀ S ∈ F, doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) ≤
      expectationJ G β J B *
        doubleCurrentEventSum G β J A ∅ (fun m => notConnComp G m g = S) := by
    intro S hS
    obtain ⟨hg, hA, hB⟩ := hF S hS
    rw [dce_cluster_factor_ws G β J S A B g hg hA hB,
      dce_cluster_factor_ws G β J S A ∅ g hg hA (Finset.empty_subset S), expectationJ_empty,
      mul_one]
    have hZ := doubleCurrentEventSum_nonneg_pz G hβ hJ (∅ : Finset V) (∅ : Finset V)
      (fun m => notConnComp G m g = S)
    have hAS := expectationJ_nonneg_fm G hβ (hJS S) A
    have hle := expectationJ_couplingIn_le_fm G hβ hJ S B
    calc expectationJ G β (couplingIn J S) A * expectationJ G β (couplingIn J S) B *
          doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m g = S)
        = expectationJ G β (couplingIn J S) B *
            (expectationJ G β (couplingIn J S) A *
              doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m g = S)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hle (mul_nonneg hAS hZ)
  refine (Finset.sum_le_sum hstep).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (expectationJ_nonneg_fm G hβ hJ B)
  have h := Summable.tsum_finsetSum (s := F) fun S _ =>
    summable_doubleCurrentEvent G β J A ∅ (fun m => notConnComp G m g = S)
  unfold doubleCurrentEventSum
  rw [← h]
  refine (summable_sum fun S _ =>
      summable_doubleCurrentEvent G β J A ∅ (fun m => notConnComp G m g = S)).tsum_le_tsum
    (fun pq => ?_) (summable_doubleCurrentEvent G β J A ∅ Q)
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (doubleCurrentSummand_nonneg_fm G hβ hJ A ∅ pq)
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hm : notConnComp G m g ∈ F
  · rw [Finset.sum_eq_single (notConnComp G m g), ite_eq_left rfl, ite_eq_left (hQ m hm)]
    · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero fun S hS => ite_eq_right fun (h : notConnComp G m g = S) => hm (h ▸ hS)]
    exact ite_one_nonneg_fm _

open Classical in
/-- **No connection, right pair factorized:**
`Z^{x₁u, ux₂}[u ↮ v] ≤ G(u,x₂) · Z^{x₁u, ∅}[u ↮ v]` (condition on the cluster of `v`, which
avoids `x₁, u, x₂`, then Griffiths II). -/
theorem dce_pairPair_notConn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u x₂ v : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ¬ CurrentConnected G m u v) ≤
      twoPt G β J u x₂ * doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
        (fun m => ¬ CurrentConnected G m u v) := by
  have h1 : doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ¬ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => (¬ CurrentConnected G m u v ∧ CurrentConnected G m x₁ u) ∧
          CurrentConnected G m u x₂) := by
    rw [dce_add_sourceConn_ws G β J (pairSrc u x₂) x₁ u,
      doubleCurrentEventSum_swap G β J (pairSrc x₁ u) (pairSrc u x₂),
      dce_add_sourceConn_ws G β J (pairSrc x₁ u) u x₂,
      doubleCurrentEventSum_swap G β J (pairSrc u x₂) (pairSrc x₁ u)]
  rw [h1]
  set F : Finset (Finset V) := univ.filter fun S => v ∉ S ∧ x₁ ∈ S ∧ u ∈ S ∧ x₂ ∈ S
  have hF : ∀ S ∈ F, v ∉ S ∧ pairSrc x₁ u ⊆ S ∧ pairSrc u x₂ ⊆ S := by
    intro S hS
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    obtain ⟨hv, hx₁, hu, hx₂⟩ := hS
    exact ⟨hv, pairSrc_subset_ws hx₁ hu, pairSrc_subset_ws hu hx₂⟩
  have hP : ∀ m, ((¬ CurrentConnected G m u v ∧ CurrentConnected G m x₁ u) ∧
      CurrentConnected G m u x₂) → notConnComp G m v ∈ F := by
    rintro m ⟨⟨huv, hx₁u⟩, hux₂⟩
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp, not_not]
    exact ⟨SimpleGraph.Reachable.refl v, fun h => huv (tr (sy hx₁u) (sy h)),
      fun h => huv (sy h), fun h => huv (tr hux₂ (sy h))⟩
  have hQ : ∀ m, notConnComp G m v ∈ F → ¬ CurrentConnected G m u v := by
    intro m hm
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp,
      not_not] at hm
    exact fun h => hm.2.2.1 (sy h)
  exact dce_le_of_cluster_right G hβ hJ _ _ v F hF hP hQ

open Classical in
/-- **Sharp first-moment lower bound (P35-C12c):** on every finite ferromagnetic graph,
`Z^{x₁u, ux₂}[u ↔ v] ≥ Z₀² G(x₁,v) G(u,v) G(u,x₂)`. -/
theorem dce_firstMoment_conn_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) := by
  have hs1 := dce_split_ws G β J (pairSrc x₁ u) (pairSrc u x₂) (fun _ => True)
    (fun m => CurrentConnected G m u v)
  have hs2 := dce_split_ws G β J (pairSrc x₁ u) ∅ (fun _ => True)
    (fun m => CurrentConnected G m u v)
  rw [dce_true_ws] at hs1 hs2
  rw [dce_congr_ws G β J _ _ (P := fun m => True ∧ CurrentConnected G m u v)
      (Q := fun m => CurrentConnected G m u v) fun m => by simp,
    dce_congr_ws G β J _ _ (P := fun m => True ∧ ¬ CurrentConnected G m u v)
      (Q := fun m => ¬ CurrentConnected G m u v) fun m => by simp] at hs1 hs2
  have hconn : doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
      (fun m => CurrentConnected G m u v) =
      currentSum G β J (pairSrc x₁ v) * currentSum G β J (pairSrc u v) := by
    rw [dce_conn_eq_ws, pairSrc_comm x₁ u, pairSrc_symmDiff_pairSrc]
  have hbad := dce_pairPair_notConn_le G hβ hJ x₁ u x₂ v
  have hb := twoPt_nonneg_fm G hβ hJ u x₂
  rw [currentSum_pairSrc_eq, currentSum_pairSrc_eq] at hs1
  rw [currentSum_pairSrc_eq, hconn, currentSum_pairSrc_eq, currentSum_pairSrc_eq] at hs2
  set z := currentSum G β J ∅
  set Yn := doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
    (fun m => ¬ CurrentConnected G m u v)
  set Y2n := doubleCurrentEventSum G β J (pairSrc x₁ u) ∅ (fun m => ¬ CurrentConnected G m u v)
  have hY2n : Y2n = twoPt G β J x₁ u * z * z -
      twoPt G β J x₁ v * z * (twoPt G β J u v * z) := by linarith
  rw [hY2n] at hbad
  nlinarith [hbad, hs1]

open Classical in
/-- **Exchanged form:** `Z^{x₁u, ux₂}[u ↔ v] ≥ Z₀² G(x₁,u) G(u,v) G(v,x₂)`. -/
theorem dce_firstMoment_conn_ge_symm {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u v * twoPt G β J v x₂) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) := by
  have h := dce_firstMoment_conn_ge G hβ hJ x₂ u x₁ v
  rw [doubleCurrentEventSum_swap, pairSrc_comm u x₁, pairSrc_comm x₂ u,
    twoPt_comm_fm G β J x₂ v, twoPt_comm_fm G β J u x₁] at h
  calc _ = (currentSum G β J ∅) ^ 2 *
        (twoPt G β J v x₂ * twoPt G β J u v * twoPt G β J x₁ u) := by ring
    _ ≤ _ := h

open Classical in
/-- **Griffiths II by switching:** `G(x,u) G(u,v) ≤ G(x,v)`. -/
theorem twoPt_mul_twoPt_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u v : V) :
    twoPt G β J x u * twoPt G β J u v ≤ twoPt G β J x v := by
  have h := dce_mono_ws G hβ hJ (pairSrc x v) ∅ (P := fun m => CurrentConnected G m x u)
    (Q := fun _ => True) fun _ _ => trivial
  rw [dce_conn_eq_ws, dce_true_ws, pairSrc_symmDiff_pairSrc, currentSum_pairSrc_eq,
    currentSum_pairSrc_eq, currentSum_pairSrc_eq, twoPt_comm_fm G β J v u] at h
  have hz := currentSum_empty_pos G β J
  have h2 : (twoPt G β J x u * twoPt G β J u v) * (currentSum G β J ∅) ^ 2 ≤
      twoPt G β J x v * (currentSum G β J ∅) ^ 2 := by nlinarith [h]
  exact le_of_mul_le_mul_right h2 (by positivity)

open Classical in
/-- **Squared-bubble form:** `Z^{x₁u, ux₂}[u ↔ v] ≥ Z₀² G(x₁,u) G(u,x₂) G(u,v)²`. -/
theorem dce_firstMoment_conn_ge_sq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ u x₂ v : V) :
    (currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J u v ^ 2) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v) := by
  refine le_trans ?_ (dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ v)
  have hg := twoPt_mul_twoPt_le G hβ hJ x₁ u v
  have huv := twoPt_nonneg_fm G hβ hJ u v
  have hux := twoPt_nonneg_fm G hβ hJ u x₂
  have hz : 0 ≤ (currentSum G β J ∅) ^ 2 := sq_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ hz
  have h3 : twoPt G β J x₁ u * twoPt G β J u v * (twoPt G β J u v * twoPt G β J u x₂) ≤
      twoPt G β J x₁ v * (twoPt G β J u v * twoPt G β J u x₂) :=
    mul_le_mul_of_nonneg_right hg (mul_nonneg huv hux)
  calc _ = twoPt G β J x₁ u * twoPt G β J u v * (twoPt G β J u v * twoPt G β J u x₂) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

/-! ## Part 2: the global wide count -/

open Classical in
/-- **Global pair-connection count:** the number of `v ∈ W` connected to `u` in both summed
currents `m₁, m₂`. -/
noncomputable def pairConnCount (W : Finset V) (u : V) (m₁ m₂ : Current V) : ℝ :=
  ((W.filter fun v => CurrentConnected G m₁ u v ∧ CurrentConnected G m₂ u v).card : ℝ)

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma pairConnCount_nonneg (W : Finset V) (u : V) (m₁ m₂ : Current V) :
    0 ≤ pairConnCount G W u m₁ m₂ :=
  Nat.cast_nonneg _

open Classical in
/-- A sum event of one pair, integrated against `pairW`, is `doubleCurrentEventSum`. -/
lemma wInt_pairW_ind_eq (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (P : Current V → Prop) :
    wInt (pairW G β J A B) (fun p => if P (pairSum G p) then 1 else 0) =
      doubleCurrentEventSum G β J A B P := by
  unfold wInt pairW pairSum doubleCurrentEventSum
  rfl

open Classical in
/-- **Product rule:** the four-current integral of `{u ↔ v in m₁} ∩ {u ↔ v in m₂}` is
`Z^{A₁,B₁}[u ↔ v] · Z^{A₂,B₂}[u ↔ v]`. -/
lemma wInt_fourCurrent_conn_conn {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (u v : V) :
    wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂) (fun q =>
        if CurrentConnected G (pairSum G q.1) u v ∧ CurrentConnected G (pairSum G q.2) u v
          then 1 else 0) =
      doubleCurrentEventSum G β J A₁ B₁ (fun m => CurrentConnected G m u v) *
        doubleCurrentEventSum G β J A₂ B₂ (fun m => CurrentConnected G m u v) := by
  rw [fourCurrentWeight_eq_prodW]
  simp_rw [ite_and_eq_mul]
  rw [wInt_prodW_mul (summable_pairW G β J A₁ B₁) (summable_pairW G β J A₂ B₂)
    (pairW_nonneg G hβ hJ A₁ B₁) (pairW_nonneg G hβ hJ A₂ B₂)
    (f := fun p => if CurrentConnected G (pairSum G p) u v then (1 : ℝ) else 0)
    (g := fun p => if CurrentConnected G (pairSum G p) u v then (1 : ℝ) else 0)
    (C := 1) (D := 1) (fun _ => abs_ite_one_zero_le _) (fun _ => abs_ite_one_zero_le _)]
  exact congrArg₂ (· * ·) (wInt_pairW_ind_eq G β J A₁ B₁ (fun m => CurrentConnected G m u v))
    (wInt_pairW_ind_eq G β J A₂ B₂ (fun m => CurrentConnected G m u v))

open Classical in
/-- **The count, integrated:** `Z^{A₁B₁A₂B₂}[N_W] = Σ_{v ∈ W} Z^{A₁,B₁}[u ↔ v] Z^{A₂,B₂}[u ↔ v]`. -/
lemma wInt_fourCurrent_pairConnCount {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (W : Finset V) (u : V) :
    wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) =
      ∑ v ∈ W, doubleCurrentEventSum G β J A₁ B₁ (fun m => CurrentConnected G m u v) *
        doubleCurrentEventSum G β J A₂ B₂ (fun m => CurrentConnected G m u v) := by
  unfold pairConnCount
  simp_rw [Finset.natCast_card_filter]
  unfold wInt
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => summable_fourCurrent_mul_ind G β J A₁ B₁ A₂ B₂
    (fun q => CurrentConnected G (pairSum G q.1) u v ∧ CurrentConnected G (pairSum G q.2) u v)]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact wInt_fourCurrent_conn_conn G hβ hJ A₁ B₁ A₂ B₂ u v

open Classical in
/-- **Wide bubble lower bound, rooted form (P35-C12c):**
`Z^{x₁u,ux₂,x₃u,ux₄}[N_W] ≥ Z₀⁴ Σ_{v ∈ W} G(x₁,v) G(u,v) G(u,x₂) · G(x₃,v) G(u,v) G(u,x₄)`. -/
theorem wInt_fourCurrent_pairConnCount_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    (currentSum G β J ∅) ^ 4 * ∑ v ∈ W,
        (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) *
          (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄) ≤
      wInt (fourCurrentWeight G β J (pairSrc x₁ u) (pairSrc u x₂) (pairSrc x₃ u) (pairSrc u x₄))
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) := by
  rw [wInt_fourCurrent_pairConnCount G hβ hJ, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := dce_firstMoment_conn_ge G hβ hJ x₁ u x₂ v
  have h2 := dce_firstMoment_conn_ge G hβ hJ x₃ u x₄ v
  have hn := twoPt_nonneg_fm G hβ hJ
  have hp2 : 0 ≤ (currentSum G β J ∅) ^ 2 *
      (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄) := by
    have := hn x₃ v; have := hn u v; have := hn u x₄; positivity
  have hd1 : 0 ≤ doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
      (fun m => CurrentConnected G m u v) :=
    doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _
  calc _ = ((currentSum G β J ∅) ^ 2 *
          (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂)) *
        ((currentSum G β J ∅) ^ 2 *
          (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄)) := by ring
    _ ≤ _ := mul_le_mul h1 h2 hp2 hd1

/-- A pair `(pairSrc x₂ u, pairSrc x₁ u)` is the pair `(pairSrc x₁ u, pairSrc u x₂)`. -/
lemma dce_reRooted_sources (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ u : V) (P : Current V → Prop)
    [DecidablePred P] :
    doubleCurrentEventSum G β J (pairSrc x₁ x₂ ∆ pairSrc x₁ u) (pairSrc x₁ u) P =
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂) P := by
  rw [pairSrc_symmDiff_pairSrc, doubleCurrentEventSum_swap, pairSrc_comm x₂ u]

/-- Changing the decidability instance (or the event, up to `↔`) of an indicator under `tsum`. -/
lemma tsum_mul_ite_congr {Ω : Type*} (w : Ω → ℝ) (p q : Ω → Prop) {_ : DecidablePred p}
    {_ : DecidablePred q} (h : ∀ ω, p ω ↔ q ω) :
    ∑' ω, w ω * (if p ω then (1 : ℝ) else 0) = ∑' ω, w ω * (if q ω then (1 : ℝ) else 0) :=
  tsum_congr fun ω => by rw [if_congr (h ω) rfl rfl]

open Classical in
/-- **Re-rooting the count:** for the re-rooted weight of #111 (sources `x₁x₂, ∅, x₃x₄, ∅`,
weighted by `u ∈ C₁ ∩ C₂`), the count integrates as for the rooted sources
`x₁u, ux₂, x₃u, ux₄`. -/
lemma wInt_reRooted_pairConnCount_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) =
      wInt (fourCurrentWeight G β J (pairSrc x₁ u) (pairSrc u x₂) (pairSrc x₃ u) (pairSrc u x₄))
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) := by
  rw [wInt_fourCurrent_pairConnCount G hβ hJ]
  have hsum : ∀ v, Summable fun q => reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅
      x₁ x₃ u q * (if CurrentConnected G (pairSum G q.1) u v ∧
        CurrentConnected G (pairSum G q.2) u v then 1 else 0) := fun v =>
    (summable_reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u).of_nonneg_of_le
      (fun q => mul_nonneg
        (reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q)
        (ite_one_nonneg_fm _))
      fun q => by
        have := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q
        split_ifs <;> simp [this]
  unfold pairConnCount
  simp_rw [Finset.natCast_card_filter]
  unfold wInt
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => hsum v]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun d => CurrentConnected G d.1 u v ∧ CurrentConnected G d.2 u v)
  unfold wInt at h
  simp only [sumData] at h
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h.trans ?_)
  have h2 := wInt_fourCurrent_conn_conn G hβ hJ (pairSrc x₁ x₂ ∆ pairSrc x₁ u) (pairSrc x₁ u)
    (pairSrc x₃ x₄ ∆ pairSrc x₃ u) (pairSrc x₃ u) u v
  unfold wInt at h2
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h2.trans ?_)
  rw [dce_reRooted_sources, dce_reRooted_sources]

open Classical in
/-- **Wide bubble lower bound, re-rooted form (P35-C12c):** for #111's re-rooted weight,
`Z_u[N_W] ≥ Z₀⁴ Σ_{v ∈ W} G(x₁,v) G(u,v) G(u,x₂) · G(x₃,v) G(u,v) G(u,x₄)`. -/
theorem wInt_reRooted_pairConnCount_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    (currentSum G β J ∅) ^ 4 * ∑ v ∈ W,
        (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) *
          (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄) ≤
      wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) := by
  rw [wInt_reRooted_pairConnCount_eq G hβ hJ]
  exact wInt_fourCurrent_pairConnCount_ge G hβ hJ x₁ x₂ x₃ x₄ u W

open Classical in
/-- **The normalization:** `Z_u[1] = Z₀⁴ G(x₁,u) G(u,x₂) G(x₃,u) G(u,x₄)`. -/
theorem wInt_reRooted_one_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) =
      (currentSum G β J ∅) ^ 4 *
        (twoPt G β J x₁ u * twoPt G β J u x₂ * (twoPt G β J x₃ u * twoPt G β J u x₄)) := by
  have h := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun _ => True)
  simp only [ite_true] at h
  rw [h, fourCurrentWeight_eq_prodW, wInt_one_prodW (summable_pairW G β J _ _)
    (summable_pairW G β J _ _) (pairW_nonneg G hβ hJ _ _) (pairW_nonneg G hβ hJ _ _)]
  have e : ∀ A B : Finset V, wInt (pairW G β J A B) (fun _ => 1) =
      currentSum G β J A * currentSum G β J B := fun A B => by
    have h' := wInt_pairW_ind_eq G β J A B (fun _ => True)
    simp only [ite_true] at h'
    rw [h']
    convert dce_true_ws G β J A B
  rw [e, e, pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc, currentSum_pairSrc_eq,
    currentSum_pairSrc_eq, currentSum_pairSrc_eq, currentSum_pairSrc_eq,
    twoPt_comm_fm G β J x₂ u, twoPt_comm_fm G β J x₄ u]
  ring

open Classical in
/-- **Normalized wide bubble lower bound (no `Z₀`):**
`Z_u[1] · Σ_{v ∈ W} G(x₁,v) G(x₃,v) G(u,v)² ≤ G(x₁,u) G(x₃,u) · Z_u[N_W]`. -/
theorem reRooted_pairConnCount_ratio_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u) (fun _ => 1) *
        ∑ v ∈ W, twoPt G β J x₁ v * twoPt G β J x₃ v * twoPt G β J u v ^ 2 ≤
      twoPt G β J x₁ u * twoPt G β J x₃ u *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) := by
  rw [wInt_reRooted_one_eq G hβ hJ]
  have h := wInt_reRooted_pairConnCount_ge G hβ hJ x₁ x₂ x₃ x₄ u W
  have ha : 0 ≤ twoPt G β J x₁ u * twoPt G β J x₃ u :=
    mul_nonneg (twoPt_nonneg_fm G hβ hJ _ _) (twoPt_nonneg_fm G hβ hJ _ _)
  calc _ = twoPt G β J x₁ u * twoPt G β J x₃ u * ((currentSum G β J ∅) ^ 4 * ∑ v ∈ W,
        (twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂) *
          (twoPt G β J x₃ v * twoPt G β J u v * twoPt G β J u x₄)) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h ha

end FiniteGraph

/-! ## Part 3: the interior lower bound and the box form -/

section Interior

variable {d : ℕ}

lemma freePhysTwoPoint_nonneg_fm {β : ℝ} (hβ : 0 ≤ β) (z : Site d) :
    0 ≤ freePhysTwoPoint d β z := by
  classical
  let n : ℕ := Finset.univ.sup fun i : Fin d => (z i).natAbs
  have hzn : z ∈ boxFinset d n := by
    rw [Ising.mem_boxFinset]
    intro i
    exact Finset.le_sup (f := fun j : Fin d => (z j).natAbs) (Finset.mem_univ i)
  have hle := freeCorr_le_freePhysTwoPoint_sub hβ (boxFinset d n)
    ⟨Percolation.origin d, origin_mem_boxFinset d n⟩ ⟨z, hzn⟩
  have hzsub : z - Percolation.origin d = z := by
    funext i; change z i - 0 = z i; ring
  rw [hzsub] at hle
  exact (freeCorr_nonneg d hβ (boxFinset d n) _ _).trans hle

lemma freeCorr_congr_val {β : ℝ} {S : Finset (Site d)} {a a' b b' : {v // v ∈ S}}
    (ha : a.1 = a'.1) (hb : b.1 = b'.1) : freeCorr d β S a b = freeCorr d β S a' b' := by
  rw [Subtype.ext ha, Subtype.ext hb]

/-- A translate of `B_m` around a point of `B_M` sits in `B_{m+M}`, so its box two-point function
bounds the big box's correlation from below. -/
lemma freeBoxTwoPoint_le_freeCorr_box {β : ℝ} (hβ : 0 ≤ β) {M m n : ℕ} (hmn : m + M ≤ n)
    {a b : Site d} (haM : a ∈ box d M) (hba : b - a ∈ box d m) (hab : a ≠ b)
    (ha : a ∈ boxFinset d n) (hb : b ∈ boxFinset d n) :
    freeBoxTwoPoint d m β (Percolation.origin d) (b - a) ≤
      freeCorr d β (boxFinset d n) ⟨a, ha⟩ ⟨b, hb⟩ := by
  have h0 : Percolation.origin d ∈ box d m := origin_mem_box' m
  have hne : Percolation.origin d ≠ b - a := by
    intro h
    apply hab
    funext i
    have hi := congrFun h i
    change (0 : ℤ) = b i - a i at hi
    omega
  rw [freeBoxTwoPoint_eq_freeCorr_sub β m _ _ h0 hba hne]
  set S : Finset (Site d) := (boxFinset d m).image (fun z => z + a)
  have hS : S ⊆ boxFinset d n := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rw [Ising.mem_boxFinset] at hz ⊢
    intro i
    have h1 := hz i
    have h2 := haM i
    change (z i + a i).natAbs ≤ n
    exact (Int.natAbs_add_le _ _).trans (by omega)
  have htr := freeCorr_translate β (boxFinset d m) a
    ⟨Percolation.origin d, Ising.mem_boxFinset.mpr h0⟩ ⟨b - a, Ising.mem_boxFinset.mpr hba⟩
  have hmono := freeCorr_mono_subset hβ hS
    ⟨Percolation.origin d + a, Finset.mem_image_of_mem _ (Ising.mem_boxFinset.mpr h0)⟩
    ⟨b - a + a, Finset.mem_image_of_mem _ (Ising.mem_boxFinset.mpr hba)⟩
  rw [htr] at hmono
  refine hmono.trans (le_of_eq (freeCorr_congr_val ?_ ?_))
  · funext i; change 0 + a i = a i; ring
  · exact sub_add_cancel b a

/-- **Interior lower bound, one pair (checked before use):** for `x, y ∈ B_M`, `β ≥ 0` and
`c < 1`, eventually `freeCorr_{B_n}(x,y) ≥ c · freePhysTwoPoint (y - x)`. -/
theorem freeCorr_box_ge_of_mem {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (hc1 : c < 1)
    (M : ℕ) {a b : Site d} (ha : a ∈ boxFinset d M) (hb : b ∈ boxFinset d M) :
    ∀ᶠ n in atTop, ∀ (ha' : a ∈ boxFinset d n) (hb' : b ∈ boxFinset d n),
      c * freePhysTwoPoint d β (b - a) ≤ freeCorr d β (boxFinset d n) ⟨a, ha'⟩ ⟨b, hb'⟩ := by
  classical
  by_cases hab : a = b
  · subst hab
    refine Eventually.of_forall fun n ha' hb' => ?_
    have hsub : a - a = Percolation.origin d := by funext i; change a i - a i = 0; ring
    rw [hsub, freeCorr_self]
    simp only [freePhysTwoPoint, ite_true, mul_one]
    exact hc1.le
  have haM : a ∈ box d M := Ising.mem_boxFinset.mp ha
  have hbM : b ∈ box d M := Ising.mem_boxFinset.mp hb
  have hne : b - a ≠ Percolation.origin d := by
    intro h
    apply hab
    funext i
    have hi := congrFun h i
    change b i - a i = 0 at hi
    omega
  have hphys : freePhysTwoPoint d β (b - a) =
      freeTwoPoint d β (Percolation.origin d) (b - a) := by
    simp [freePhysTwoPoint, hne]
  have hlim0 : Tendsto (fun m => freeBoxTwoPoint d m β (Percolation.origin d) (b - a))
      atTop (nhds (freePhysTwoPoint d β (b - a))) := by
    rw [hphys]
    simpa [freeBoxTwoPoint, freeTwoPoint] using
      integral_freeMeasure_spinProd_tendsto_freeState d β hβ {Percolation.origin d, b - a}
  have hlim := hlim0.comp (tendsto_sub_atTop_nat M)
  have hΦ := freePhysTwoPoint_nonneg_fm hβ (b - a)
  have hev : ∀ᶠ n in atTop,
      c * freePhysTwoPoint d β (b - a) ≤ freeBoxTwoPoint d (n - M) β (Percolation.origin d)
        (b - a) := by
    rcases hΦ.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      filter_upwards [eventually_ge_atTop (3 * M)] with n hn
      have hba : b - a ∈ box d (n - M) := by
        intro i
        change (b i - a i).natAbs ≤ n - M
        have h1 := haM i
        have h2 := hbM i
        have := Int.natAbs_sub_le (b i) (a i)
        omega
      have := freeBoxTwoPoint_le_freeCorr_box hβ (show n - M + M ≤ n by omega) haM hba hab
        (Ising.mem_boxFinset.mpr (box_mono d (show M ≤ n by omega) haM))
        (Ising.mem_boxFinset.mpr (box_mono d (show M ≤ n by omega) hbM))
      rw [freeBoxTwoPoint_eq_freeCorr_sub β (n - M) _ _ (origin_mem_box' _) hba hne.symm]
      exact freeCorr_nonneg d hβ _ _ _
    · exact (hlim.eventually (lt_mem_nhds (by nlinarith : c * freePhysTwoPoint d β (b - a) <
        freePhysTwoPoint d β (b - a)))).mono fun n hn => hn.le
  filter_upwards [hev, eventually_ge_atTop (3 * M)] with n hn hn3 ha' hb'
  have hba : b - a ∈ box d (n - M) := by
    intro i
    change (b i - a i).natAbs ≤ n - M
    have h1 := haM i
    have h2 := hbM i
    have := Int.natAbs_sub_le (b i) (a i)
    omega
  exact hn.trans (freeBoxTwoPoint_le_freeCorr_box hβ (show n - M + M ≤ n by omega) haM hba hab
    ha' hb')

/-- **Interior lower bound, uniform on a fixed box:** for `β ≥ 0`, `c < 1` and `M`,
eventually in `n`, `freeCorr_{B_n}(x,y) ≥ c · freePhysTwoPoint (y - x)` for all `x, y ∈ B_M`. -/
theorem freeCorr_box_ge_uniform {β : ℝ} (hβ : 0 ≤ β) {c : ℝ} (hc1 : c < 1)
    (M : ℕ) :
    ∀ᶠ n in atTop, ∀ a b : {v // v ∈ boxFinset d n}, a.1 ∈ boxFinset d M →
      b.1 ∈ boxFinset d M →
        c * freePhysTwoPoint d β (b.1 - a.1) ≤ freeCorr d β (boxFinset d n) a b := by
  classical
  have h := (Filter.eventually_all_finset (boxFinset d M ×ˢ boxFinset d M)).2
    fun p hp => freeCorr_box_ge_of_mem hβ hc1 M (Finset.mem_product.1 hp).1
      (Finset.mem_product.1 hp).2
  filter_upwards [h] with n hn a b ha hb
  exact hn (a.1, b.1) (Finset.mem_product.2 ⟨ha, hb⟩) a.2 b.2

end Interior

section Box

/-- Six nonnegative factors, each bounded: the product is bounded. -/
lemma prod_six_le {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : ℝ} (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (h₃ : 0 ≤ a₃) (h₄ : 0 ≤ a₄) (h₅ : 0 ≤ a₅) (h₆ : 0 ≤ a₆) (e₁ : a₁ ≤ b₁) (e₂ : a₂ ≤ b₂)
    (e₃ : a₃ ≤ b₃) (e₄ : a₄ ≤ b₄) (e₅ : a₅ ≤ b₅) (e₆ : a₆ ≤ b₆) :
    a₁ * a₂ * a₃ * (a₄ * a₅ * a₆) ≤ b₁ * b₂ * b₃ * (b₄ * b₅ * b₆) := by
  have g₁ := h₁.trans e₁
  have g₂ := h₂.trans e₂
  have g₃ := h₃.trans e₃
  have g₄ := h₄.trans e₄
  have g₅ := h₅.trans e₅
  exact mul_le_mul (mul_le_mul (mul_le_mul e₁ e₂ h₂ g₁) e₃ h₃ (mul_nonneg g₁ g₂))
    (mul_le_mul (mul_le_mul e₄ e₅ h₅ g₄) e₆ h₆ (mul_nonneg g₄ g₅))
    (mul_nonneg (mul_nonneg h₄ h₅) h₆) (mul_nonneg (mul_nonneg g₁ g₂) g₃)

open Classical in
/-- **Box form at `β_c(4)` (P35-C12c):** for #132's re-rooted weight `ivRW` on `B_n`, eventually
in `n`, for all sources, roots and finite sets `W` inside `B_M`,
`Z_u[N_W] ≥ (1/2)⁶ Z₀⁴ Σ_{v ∈ W} Φ(v-x₁) Φ(v-u) Φ(x₂-u) · Φ(v-x₃) Φ(v-u) Φ(x₄-u)`,
`Φ = freePhysTwoPoint 4 (β_c 4)`. -/
theorem ivRW_pairConnCount_ge_freePhys (M : ℕ) :
    ∀ᶠ n in atTop, ∀ x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n},
      x₁.1 ∈ boxFinset 4 M → x₂.1 ∈ boxFinset 4 M → x₃.1 ∈ boxFinset 4 M →
      x₄.1 ∈ boxFinset 4 M → u.1 ∈ boxFinset 4 M →
      ∀ W : Finset {v // v ∈ boxFinset 4 n}, (∀ v ∈ W, v.1 ∈ boxFinset 4 M) →
        (1 / 2 : ℝ) ^ 6 * (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 4 *
          ∑ v ∈ W, (freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₁.1) *
              freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - u.1) *
              freePhysTwoPoint 4 (Ising.betaC 4) (x₂.1 - u.1)) *
            (freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - x₃.1) *
              freePhysTwoPoint 4 (Ising.betaC 4) (v.1 - u.1) *
              freePhysTwoPoint 4 (Ising.betaC 4) (x₄.1 - u.1)) ≤
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
            (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  have hβ := betaC_four_pos.le
  filter_upwards [freeCorr_box_ge_uniform (d := 4) hβ (c := 1 / 2) (by norm_num) M]
    with n hn x₁ x₂ x₃ x₄ u h₁ h₂ h₃ h₄ hu W hW
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine le_trans ?_ (wInt_reRooted_pairConnCount_ge G hβ hJ x₁ x₂ x₃ x₄ u W)
  set Φ := freePhysTwoPoint 4 (Ising.betaC 4)
  have hΦ : ∀ z, 0 ≤ Φ z := freePhysTwoPoint_nonneg_fm hβ
  have hG : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ boxFinset 4 M → b.1 ∈ boxFinset 4 M →
      (1 / 2 : ℝ) * Φ (b.1 - a.1) ≤ twoPt G (Ising.betaC 4) (unitEdgeCoupling G) a b :=
    fun a b ha hb => by
      rw [twoPt_graphS_unitEdge_eq_freeCorr]
      exact hn a b ha hb
  have hz : 0 ≤ (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅) ^ 4 := by positivity
  rw [mul_assoc]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_le_sum ?_
  intro v hv
  have hvM := hW v hv
  have e : (1 / 2 : ℝ) ^ 6 * (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅ ^ 4 *
      (Φ (v.1 - x₁.1) * Φ (v.1 - u.1) * Φ (x₂.1 - u.1) *
        (Φ (v.1 - x₃.1) * Φ (v.1 - u.1) * Φ (x₄.1 - u.1)))) =
      currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅ ^ 4 *
        ((1 / 2 * Φ (v.1 - x₁.1)) * (1 / 2 * Φ (v.1 - u.1)) * (1 / 2 * Φ (x₂.1 - u.1)) *
          ((1 / 2 * Φ (v.1 - x₃.1)) * (1 / 2 * Φ (v.1 - u.1)) * (1 / 2 * Φ (x₄.1 - u.1)))) := by
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_left ?_ hz
  have k : ∀ z, 0 ≤ 1 / 2 * Φ z := fun z => by have := hΦ z; positivity
  exact prod_six_le (k _) (k _) (k _) (k _) (k _) (k _) (hG x₁ v h₁ hvM) (hG u v hu hvM)
    (hG u x₂ hu h₂) (hG x₃ v h₃ hvM) (hG u v hu hvM) (hG u x₄ hu h₄)

end Box

end Triviality
end Ising
end StatMech
