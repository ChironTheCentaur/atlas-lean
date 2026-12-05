/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCShellFirstMomentBridge

/-!
# The log-free `k = 2` connection bound and its corollaries (P35-C16b)

## Part A. Two connections from one source pair (finite graphs, proved)

On every finite ferromagnetic graph (`β ≥ 0`, `J ≥ 0`), for all vertices `x, y, u, v`
(diagonals included), with `Z₀ = Z(∅)` and `G = ⟨σσ⟩`, `dce_k2_le` proves

  `Z^{xy, ∅}[x ↔ u ∧ x ↔ v] = Z^{xu, uy}[u ↔ v]
    ≤ Z₀² (G(x,u) G(u,v) G(v,y) + G(x,v) G(v,u) G(u,y) - G(x,u) G(u,y) G(u,v)²)`.

There is no logarithm and no sum over an intermediate vertex: this is the `k = 2` case of the
tree bound of Aizenman–Duminil-Copin (Appendix A), with constant `1`.

Proof. Condition on `S`, the set of vertices *not* connected to `v`. On `{u ↮ v}` the set `S`
contains `u`. Write `w(S) = Z^{∅,∅}[S]` and `a_p(S) = ⟨σ_pσ_u⟩_{J|S}` if `p ∈ S`, else `0`.
The cluster factorization (`dce_cluster_factor_ws`) gives, for every `S ∋ u` avoiding `v`,

  `Z^{xu, uy}[S] = a_x a_y w`, `Z^{xu, ∅}[S] = a_x w`, `Z^{uy, ∅}[S] = a_y w`

(`dce_pairCluster_eq`; when `p ∉ S` both sides vanish, since `p ↔ u` and `u ↮ v` force `p ∈ S`).
Griffiths II gives `0 ≤ a_p ≤ G(p,u)`, so `(G(x,u) - a_x)(G(y,u) - a_y) w ≥ 0`, i.e.

  `a_x a_y w ≥ G(x,u) a_y w + G(y,u) a_x w - G(x,u) G(y,u) w`.

Summing over `S` (`dce_eq_sum_cluster`) bounds `Z^{xu,uy}[u ↮ v]` from below by
`G(x,u) Z^{uy,∅}[u ↮ v] + G(u,y) Z^{xu,∅}[u ↮ v] - G(x,u)G(u,y) Z^{∅,∅}[u ↮ v]`
(`dce_k2_notConn_ge`); `{u,v}` switching evaluates the three `u ↔ v` terms.

An exact brute-force check (34 small graphs, all `x, y, u, v`, double currents summed in
closed form per edge) found no violation of the sharp form (max excess `9e-16` in units of
`Z₀²`), and the check FAILs when the second ordering is dropped.

## Part B. Corollaries (proved)

* `dce_partner_le_k2`: the partner factor of #144 without its intermediate sum,
  `Z^{x₃u, ux₄}[u ↔ v] / Z₀² ≤ G(x₃,u) G(u,v) G(v,x₄) + G(x₃,v) G(v,u) G(u,x₄)`.
* `wInt_reRooted_pairConnCount_le_k2`: the first moment from above,
  `Z_u[N_W] ≤ Z₀⁴ Σ_{v ∈ W} (two orderings)(two orderings)`.
* `wInt_reRooted_pairConnCount_le_harnack`: under the Harnack comparison
  `G(xᵢ, v) ≤ Mᵢ G(xᵢ, u)` on `W`,
  `Z_u[N_W] ≤ (M₁ + M₂)(M₃ + M₄) (Σ_{v ∈ W} G(u,v)²) Z_u[1]`.
  Together with #141's lower bound `c₁c₃ (Σ G(u,v)²) Z_u[1] ≤ Z_u[N_W]` the first moment is
  pinned to the bubble up to Harnack constants.

## Part C. Quantitative subgraph differences at `β_c(4)` (proved, uniform in `n`)

From #144's Simon–Lieb forms, keeping only nearest-neighbour boundary pairs (`tanh(β_c) ≤ 1`),
#25's IR bound `G(a,b) ≤ C / ‖a - b‖_∞²`, #128's sphere count `8(2ρ+1)³` and the ball count
`#{y : ‖y - x‖_∞ < 2} ≤ 5⁴` (`box_boundary_sum_le`):

* `box4G_sub_ball_le_inv`: for `r₂ ≥ 2`, `‖v - u‖_∞ ≤ r₂ / 2`,
  `0 ≤ G_{B_n}(u,v) - G_{B_n ∩ B(u,r₂)}(u,v) ≤ C₁ / r₂`, `C₁ = 640000 C²`;
* `box4G_sub_outside_le_harnack`: for `r₁ ≥ 2`, `‖v - u‖_∞ ≥ r₁²`, `‖x₁ - u‖_∞ ≥ r₁` and Harnack
  `G(y,x₁) ≤ M G(u,x₁)` on `‖y - u‖_∞ < r₁`,
  `0 ≤ G_{B_n}(v,x₁) - G_{B_n ∖ B(u,r₁)}(v,x₁) ≤ C₂ M G_{B_n}(u,x₁) / r₁`, `C₂ = 540000 C`.

## Not done here: the one-sided shell-error bridge

Exact brute force on small graphs (34 graphs, all distinct `x, y, u, v`, all vertex sets;
106,704 cases) before any Lean:

* **Ball side holds numerically:** for `u, v ∈ S`,
  `Z^{xu,uy}[u ↔ v ∧ u ↮_S v] ≤ Z₀² (G - G_S)(u,v) (G(x,u)G(v,y) + G(u,y)G(x,v))`
  (max excess `4e-16`; dropping the second ordering fails by `0.30`). This is the `k = 2` bound
  with `G(u,v)` replaced by `G(u,v) - G_S(u,v)`. No proof here: the cluster factorization used in
  Part A does not hold for the cluster *inside `S`*, because edges leaving `S` stay free.
* **Exterior side, naive forms fail:** replacing `G(v,y)` by `(G - G_T)(v,y)` in the
  `x–u–v–y` ordering is violated by `0.30` (`cycle5`, random `J`), and scaling that ordering by
  `(G - G_T)(x,v) / G(x,v)` by `8e-3` (`grid2x3`, `β = 0.3`). The `x–u–v–y` tree is not suppressed
  by `v ↮_{ext} x`, so an `O(M/r₁)` exterior bound needs more than Parts A and C.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, Appendix A.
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

/-! ## Part A: the `k = 2` bound -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma couplingIn_univ_k2 (J : Sym2 V → ℝ) : couplingIn J (univ : Finset V) = J := by
  funext e
  unfold couplingIn
  simp [edgeInside]

private lemma couplingIn_nonneg_k2 {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := fun e he => by
  unfold couplingIn
  split_ifs
  · exact hJ e he
  · exact le_rfl

private lemma expectationJ_nonneg_k2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) : 0 ≤ expectationJ G β J A := by
  rw [current_representation]
  exact div_nonneg (currentSum_nonneg_of_ferro G hβ hJ A) (currentSum_empty_pos G β J).le

private lemma expectationJ_couplingIn_le_k2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) :
    expectationJ G β (couplingIn J S) A ≤ expectationJ G β J A := by
  have h := expectationJ_couplingIn_mono G hβ hJ (Finset.subset_univ S) A
  rwa [couplingIn_univ_k2] at h

/-- **Exact cluster decomposition:** if `P` holds exactly when the set of vertices off the
cluster of `g` lies in `F`, then `Z^{A,B}[P] = Σ_{S ∈ F} Z^{A,B}[notConnComp g = S]`. -/
lemma dce_eq_sum_cluster (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) (g : V)
    (F : Finset (Finset V)) {P : Current V → Prop} [DecidablePred P]
    (hP : ∀ m, P m ↔ notConnComp G m g ∈ F) :
    doubleCurrentEventSum G β J A B P =
      ∑ S ∈ F, doubleCurrentEventSum G β J A B (fun m => notConnComp G m g = S) := by
  have h := Summable.tsum_finsetSum (s := F) fun S _ =>
    summable_doubleCurrentEvent G β J A B (fun m => notConnComp G m g = S)
  unfold doubleCurrentEventSum
  rw [← h]
  refine tsum_congr fun pq => ?_
  rw [← Finset.mul_sum]
  congr 1
  set m : Current V := fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e
  by_cases hm : notConnComp G m g ∈ F
  · rw [ite_eq_left ((hP m).mpr hm), Finset.sum_eq_single (notConnComp G m g)]
    · simp
    · intro S _ hne; rw [ite_eq_right (Ne.symm hne)]
    · intro h; exact absurd hm h
  · rw [ite_eq_right (mt (hP m).mp hm),
      Finset.sum_eq_zero fun S hS => ite_eq_right fun (h : notConnComp G m g = S) => hm (h ▸ hS)]

/-- An impossible event has weight `0`. -/
lemma dce_false (β : ℝ) (J : Sym2 V → ℝ) (A B : Finset V) :
    doubleCurrentEventSum G β J A B (fun _ => False) = 0 := by
  unfold doubleCurrentEventSum
  simp

open Classical in
/-- **A source off the set kills the term:** if `u ∈ S`, `p ∉ S`, then
`Z^{pu, B}[notConnComp v = S] = 0` (`p ↔ u` by the sources, `p ↔ v` since `p ∉ S`, but
`u ↮ v` since `u ∈ S`). -/
lemma dce_pairCluster_zero (β : ℝ) (J : Sym2 V → ℝ) (B S : Finset V) (p u v : V)
    (hu : u ∈ S) (hp : p ∉ S) :
    doubleCurrentEventSum G β J (pairSrc p u) B (fun m => notConnComp G m v = S) = 0 := by
  rw [dce_add_sourceConn_ws G β J B p u]
  rw [dce_congr_ws G β J _ _ (Q := fun _ => False) fun m => ?_, dce_false]
  simp only [iff_false, not_and]
  intro hS hpu
  have hp' : CurrentConnected G m v p := by
    by_contra h
    exact hp (hS ▸ (mem_notConnComp G).2 h)
  have hu' := hS ▸ hu
  rw [mem_notConnComp] at hu'
  exact hu' (CurrentConnected.trans G hp' hpu)

open Classical in
/-- The weight `a_p(S) = ⟨σ_pσ_u⟩_{J|S}` if `p ∈ S`, else `0`. -/
noncomputable def clusterPairWeight (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (p u : V) : ℝ :=
  if p ∈ S then expectationJ G β (couplingIn J S) (pairSrc p u) else 0

lemma clusterPairWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (p u : V) :
    0 ≤ clusterPairWeight G β J S p u := by
  unfold clusterPairWeight
  split_ifs
  · exact expectationJ_nonneg_k2 G hβ (couplingIn_nonneg_k2 G hJ S) _
  · exact le_rfl

lemma clusterPairWeight_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (p u : V) :
    clusterPairWeight G β J S p u ≤ twoPt G β J p u := by
  unfold clusterPairWeight twoPt
  split_ifs
  · exact expectationJ_couplingIn_le_k2 G hβ hJ S _
  · exact expectationJ_nonneg_k2 G hβ hJ _

open Classical in
/-- **One pair on the cluster complement:** for `u ∈ S`, `v ∉ S`, `B ⊆ S`,
`Z^{pu, B}[notConnComp v = S] = a_p(S) ⟨σ_B⟩_{J|S} Z^{∅,∅}[notConnComp v = S]`. -/
lemma dce_pairCluster_eq (β : ℝ) (J : Sym2 V → ℝ) (B S : Finset V) (p u v : V)
    (hu : u ∈ S) (hv : v ∉ S) (hB : B ⊆ S) :
    doubleCurrentEventSum G β J (pairSrc p u) B (fun m => notConnComp G m v = S) =
      clusterPairWeight G β J S p u * expectationJ G β (couplingIn J S) B *
        doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m v = S) := by
  unfold clusterPairWeight
  by_cases hp : p ∈ S
  · simp only [hp, ↓reduceIte]
    exact dce_cluster_factor_ws G β J S _ B v hv (pairSrc_subset_ws hp hu) hB
  · simp only [hp, ↓reduceIte]
    rw [dce_pairCluster_zero G β J B S p u v hu hp]
    ring

open Classical in
/-- **Both pairs on the cluster complement:** for `u ∈ S`, `v ∉ S`,
`Z^{xu, uy}[notConnComp v = S] = a_x(S) a_y(S) Z^{∅,∅}[notConnComp v = S]`. -/
lemma dce_twoPairCluster_eq (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x u y v : V)
    (hu : u ∈ S) (hv : v ∉ S) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y) (fun m => notConnComp G m v = S) =
      clusterPairWeight G β J S x u * clusterPairWeight G β J S y u *
        doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m v = S) := by
  by_cases hy : y ∈ S
  · rw [dce_pairCluster_eq G β J (pairSrc u y) S x u v hu hv (pairSrc_subset_ws hu hy)]
    unfold clusterPairWeight
    simp only [hy, ↓reduceIte]
    rw [pairSrc_comm u y]
  · rw [doubleCurrentEventSum_swap, pairSrc_comm u y,
      dce_pairCluster_zero G β J _ S y u v hu hy]
    unfold clusterPairWeight
    simp only [hy, ↓reduceIte]
    ring

open Classical in
/-- **Pointwise `k = 2` inequality on one cluster complement:**
`Z^{xu,uy}[S] ≥ G(x,u) Z^{uy,∅}[S] + G(y,u) Z^{xu,∅}[S] - G(x,u) G(y,u) Z^{∅,∅}[S]`. -/
lemma dce_k2_cluster_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S : Finset V) (x u y v : V) (hu : u ∈ S) (hv : v ∉ S) :
    twoPt G β J x u *
          doubleCurrentEventSum G β J (pairSrc y u) ∅ (fun m => notConnComp G m v = S) +
        twoPt G β J y u *
          doubleCurrentEventSum G β J (pairSrc x u) ∅ (fun m => notConnComp G m v = S) -
        twoPt G β J x u * twoPt G β J y u *
          doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m v = S) ≤
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => notConnComp G m v = S) := by
  rw [dce_twoPairCluster_eq G β J S x u y v hu hv,
    dce_pairCluster_eq G β J ∅ S x u v hu hv (Finset.empty_subset S),
    dce_pairCluster_eq G β J ∅ S y u v hu hv (Finset.empty_subset S), expectationJ_empty]
  have hw := doubleCurrentEventSum_nonneg_pz G hβ hJ (∅ : Finset V) (∅ : Finset V)
    (fun m => notConnComp G m v = S)
  have hx := clusterPairWeight_le G hβ hJ S x u
  have hy := clusterPairWeight_le G hβ hJ S y u
  have hprod : 0 ≤ (twoPt G β J x u - clusterPairWeight G β J S x u) *
      (twoPt G β J y u - clusterPairWeight G β J S y u) *
      doubleCurrentEventSum G β J ∅ ∅ (fun m => notConnComp G m v = S) :=
    mul_nonneg (mul_nonneg (sub_nonneg.2 hx) (sub_nonneg.2 hy)) hw
  nlinarith [hprod]

open Classical in
omit [DecidableRel G.Adj] in
/-- The cluster-complement family of `{u ↮ v}`: sets avoiding `v` and containing `u`. -/
lemma notConn_iff_cluster (m : Current V) (u v : V) :
    ¬ CurrentConnected G m u v ↔
      notConnComp G m v ∈ (univ.filter fun S : Finset V => v ∉ S ∧ u ∈ S) := by
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_notConnComp, not_not]
  refine ⟨fun h => ⟨CurrentConnected.refl G m v, fun h' => h (CurrentConnected.symm G h')⟩,
    fun h h' => h.2 (CurrentConnected.symm G h')⟩

open Classical in
/-- **The `k = 2` bound from below on the complement (finite graphs):**
`Z^{xu,uy}[u ↮ v] ≥ G(x,u) Z^{yu,∅}[u ↮ v] + G(y,u) Z^{xu,∅}[u ↮ v]
  - G(x,u) G(y,u) Z^{∅,∅}[u ↮ v]`. -/
theorem dce_k2_notConn_ge {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x u y v : V) :
    twoPt G β J x u *
          doubleCurrentEventSum G β J (pairSrc y u) ∅ (fun m => ¬ CurrentConnected G m u v) +
        twoPt G β J y u *
          doubleCurrentEventSum G β J (pairSrc x u) ∅ (fun m => ¬ CurrentConnected G m u v) -
        twoPt G β J x u * twoPt G β J y u *
          doubleCurrentEventSum G β J ∅ ∅ (fun m => ¬ CurrentConnected G m u v) ≤
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => ¬ CurrentConnected G m u v) := by
  set F : Finset (Finset V) := univ.filter fun S : Finset V => v ∉ S ∧ u ∈ S
  have hP := notConn_iff_cluster G (u := u) (v := v)
  rw [dce_eq_sum_cluster G β J _ _ v F hP, dce_eq_sum_cluster G β J _ _ v F hP,
    dce_eq_sum_cluster G β J _ _ v F hP, dce_eq_sum_cluster G β J _ _ v F hP,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun S hS => ?_
  simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hS
  exact dce_k2_cluster_ge G hβ hJ S x u y v hS.2 hS.1

open Classical in
/-- **Exact switching form:** `Z^{xy,∅}[x ↔ u ∧ x ↔ v] = Z^{xu,uy}[u ↔ v]`. -/
theorem dce_k2_switch (β : ℝ) (J : Sym2 V → ℝ) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v) := by
  symm
  rw [← dce_reRooted_sources, doubleCurrentEventSum_switch_pairSrc]
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  congr 1
  refine if_congr ⟨fun h => ⟨h.2, CurrentConnected.trans G h.2 h.1⟩, fun h => ⟨?_, h.1⟩⟩
    rfl rfl
  exact CurrentConnected.trans G (CurrentConnected.symm G h.1) h.2

open Classical in
/-- **The log-free `k = 2` bound, sharp form (P35-C16b, any finite ferromagnetic graph, all
`x, y, u, v`):**
`Z^{xu,uy}[u ↔ v] ≤ Z₀² (G(x,u)G(u,v)G(v,y) + G(x,v)G(v,u)G(u,y) - G(x,u)G(u,y)G(u,v)²)`. -/
theorem dce_k2_le_sharp {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
          twoPt G β J x v * twoPt G β J v u * twoPt G β J u y -
          twoPt G β J x u * twoPt G β J u y * twoPt G β J u v ^ 2) := by
  have hlow := dce_k2_notConn_ge G hβ hJ x u y v
  -- split each `Z^{A,B}[1]` into `u ↔ v` and `u ↮ v`
  have split : ∀ A B : Finset V, doubleCurrentEventSum G β J A B
      (fun m => ¬ CurrentConnected G m u v) =
      currentSum G β J A * currentSum G β J B -
        doubleCurrentEventSum G β J A B (fun m => CurrentConnected G m u v) := by
    intro A B
    have hs := dce_split_ws G β J A B (fun _ => True) (fun m => CurrentConnected G m u v)
    rw [dce_true_ws] at hs
    rw [dce_congr_ws G β J _ _ (P := fun m => True ∧ CurrentConnected G m u v)
        (Q := fun m => CurrentConnected G m u v) fun m => by simp,
      dce_congr_ws G β J _ _ (P := fun m => True ∧ ¬ CurrentConnected G m u v)
        (Q := fun m => ¬ CurrentConnected G m u v) fun m => by simp] at hs
    linarith
  have e1 : doubleCurrentEventSum G β J (pairSrc y u) ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J (pairSrc y v) * currentSum G β J (pairSrc u v) := by
    rw [dce_conn_eq_ws, pairSrc_comm y u, pairSrc_symmDiff_pairSrc]
  have e2 : doubleCurrentEventSum G β J (pairSrc x u) ∅ (fun m => CurrentConnected G m u v) =
      currentSum G β J (pairSrc x v) * currentSum G β J (pairSrc u v) := by
    rw [dce_conn_eq_ws, pairSrc_comm x u, pairSrc_symmDiff_pairSrc]
  have e3 := dce_empty_conn_ws G β J u v
  rw [split, split, split, split, e1, e2, e3] at hlow
  simp only [currentSum_pairSrc_eq] at hlow
  rw [twoPt_comm_fm G β J y u, twoPt_comm_fm G β J y v] at hlow
  rw [twoPt_comm_fm G β J v u]
  have hz : currentSum G β J (∅ : Finset V) = currentSum G β J ∅ := rfl
  nlinarith [hlow]

open Classical in
/-- **The log-free `k = 2` bound (P35-C16b):** on every finite ferromagnetic graph, for all
`x, y, u, v`,
`Z^{xy,∅}[x ↔ u ∧ x ↔ v] = Z^{xu,uy}[u ↔ v] ≤ Z₀² (G(x,u)G(u,v)G(v,y) + G(x,v)G(v,u)G(u,y))`. -/
theorem dce_k2_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v : V) :
    doubleCurrentEventSum G β J (pairSrc x y) ∅
        (fun m => CurrentConnected G m x u ∧ CurrentConnected G m x v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
          twoPt G β J x v * twoPt G β J v u * twoPt G β J u y) := by
  rw [dce_k2_switch]
  refine (dce_k2_le_sharp G hβ hJ x y u v).trans ?_
  have hn := twoPt_nonneg_fm G hβ hJ
  have : 0 ≤ twoPt G β J x u * twoPt G β J u y * twoPt G β J u v ^ 2 := by
    have := hn x u; have := hn u y; positivity
  have hz : 0 ≤ (currentSum G β J ∅) ^ 2 := sq_nonneg _
  nlinarith

/-! ## Part B: corollaries -/

open Classical in
/-- **Log-free partner factor (upgrades #144's `dce_partner_le`):**
`Z^{x₃u, ux₄}[u ↔ v] ≤ Z₀² (G(x₃,u) G(u,v) G(v,x₄) + G(x₃,v) G(v,u) G(u,x₄))`. -/
theorem dce_partner_le_k2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₃ x₄ u v : V) :
    doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v) ≤
      (currentSum G β J ∅) ^ 2 *
        (twoPt G β J x₃ u * twoPt G β J u v * twoPt G β J v x₄ +
          twoPt G β J x₃ v * twoPt G β J v u * twoPt G β J u x₄) := by
  rw [← dce_k2_switch]
  exact dce_k2_le G hβ hJ x₃ x₄ u v

/-- The two tree orderings of the `k = 2` bound. -/
noncomputable def k2Tree (β : ℝ) (J : Sym2 V → ℝ) (x y u v : V) : ℝ :=
  twoPt G β J x u * twoPt G β J u v * twoPt G β J v y +
    twoPt G β J x v * twoPt G β J v u * twoPt G β J u y

open Classical in
/-- **First moment from above (finite graphs):**
`Z_u[N_W] ≤ Z₀⁴ Σ_{v ∈ W} T(x₁,x₂,u,v) T(x₃,x₄,u,v)`, `T` the two tree orderings. -/
theorem wInt_reRooted_pairConnCount_le_k2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) ≤
      (currentSum G β J ∅) ^ 4 *
        ∑ v ∈ W, k2Tree G β J x₁ x₂ u v * k2Tree G β J x₃ x₄ u v := by
  rw [wInt_reRooted_pairConnCount_eq G hβ hJ, wInt_fourCurrent_pairConnCount G hβ hJ,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have h1 := dce_partner_le_k2 G hβ hJ x₁ x₂ u v
  have h2 := dce_partner_le_k2 G hβ hJ x₃ x₄ u v
  have hd1 := doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x₃ u) (pairSrc u x₄)
    (fun m => CurrentConnected G m u v)
  have hn := twoPt_nonneg_fm G hβ hJ
  have hT : 0 ≤ (currentSum G β J ∅) ^ 2 * k2Tree G β J x₁ x₂ u v := by
    unfold k2Tree
    have := hn x₁ u; have := hn u v; have := hn v x₂; have := hn x₁ v; have := hn v u
    have := hn u x₂
    positivity
  unfold k2Tree at hT ⊢
  calc _ ≤ ((currentSum G β J ∅) ^ 2 * (twoPt G β J x₁ u * twoPt G β J u v *
        twoPt G β J v x₂ + twoPt G β J x₁ v * twoPt G β J v u * twoPt G β J u x₂)) *
      ((currentSum G β J ∅) ^ 2 * (twoPt G β J x₃ u * twoPt G β J u v *
        twoPt G β J v x₄ + twoPt G β J x₃ v * twoPt G β J v u * twoPt G β J u x₄)) :=
        mul_le_mul h1 h2 hd1 hT
    _ = _ := by ring

/-- Under `G(x₁,v) ≤ M₁ G(x₁,u)`, `G(v,x₂) ≤ M₂ G(u,x₂)`:
`T(x₁,x₂,u,v) ≤ (M₁ + M₂) G(x₁,u) G(u,x₂) G(u,v)`. -/
lemma k2Tree_le_harnack {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ u v : V) {M₁ M₂ : ℝ}
    (h₁ : twoPt G β J x₁ v ≤ M₁ * twoPt G β J x₁ u)
    (h₂ : twoPt G β J v x₂ ≤ M₂ * twoPt G β J u x₂) :
    k2Tree G β J x₁ x₂ u v ≤
      (M₁ + M₂) * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J u v) := by
  unfold k2Tree
  have hn := twoPt_nonneg_fm G hβ hJ
  have huv := hn u v
  have e : twoPt G β J v u = twoPt G β J u v := twoPt_comm_fm G β J v u
  rw [e]
  have a1 : twoPt G β J x₁ u * twoPt G β J u v * twoPt G β J v x₂ ≤
      twoPt G β J x₁ u * twoPt G β J u v * (M₂ * twoPt G β J u x₂) :=
    mul_le_mul_of_nonneg_left h₂ (mul_nonneg (hn x₁ u) huv)
  have a2 : twoPt G β J x₁ v * twoPt G β J u v * twoPt G β J u x₂ ≤
      M₁ * twoPt G β J x₁ u * twoPt G β J u v * twoPt G β J u x₂ := by
    have := mul_le_mul_of_nonneg_right h₁ (mul_nonneg huv (hn u x₂))
    nlinarith [this]
  nlinarith [a1, a2]

open Classical in
/-- **Harnack first-moment upper bound (P35-C16b, finite graphs):** if
`G(x₁,v) ≤ M₁ G(x₁,u)`, `G(v,x₂) ≤ M₂ G(u,x₂)`, `G(x₃,v) ≤ M₃ G(x₃,u)`, `G(v,x₄) ≤ M₄ G(u,x₄)`
for all `v ∈ W`, with `M₁, M₂ ≥ 0`, then
`Z_u[N_W] ≤ (M₁ + M₂)(M₃ + M₄) (Σ_{v ∈ W} G(u,v)²) Z_u[1]`. -/
theorem wInt_reRooted_pairConnCount_le_harnack {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V) {M₁ M₂ M₃ M₄ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : ∀ v ∈ W, twoPt G β J x₁ v ≤ M₁ * twoPt G β J x₁ u)
    (h₂ : ∀ v ∈ W, twoPt G β J v x₂ ≤ M₂ * twoPt G β J u x₂)
    (h₃ : ∀ v ∈ W, twoPt G β J x₃ v ≤ M₃ * twoPt G β J x₃ u)
    (h₄ : ∀ v ∈ W, twoPt G β J v x₄ ≤ M₄ * twoPt G β J u x₄) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2)) ≤
      (M₁ + M₂) * (M₃ + M₄) * (∑ v ∈ W, twoPt G β J u v ^ 2) *
        wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
          (fun _ => 1) := by
  refine (wInt_reRooted_pairConnCount_le_k2 G hβ hJ x₁ x₂ x₃ x₄ u W).trans ?_
  rw [wInt_reRooted_one_eq G hβ hJ]
  have hn := twoPt_nonneg_fm G hβ hJ
  have hz : 0 ≤ (currentSum G β J ∅) ^ 4 := by positivity
  have key : ∀ v ∈ W, k2Tree G β J x₁ x₂ u v * k2Tree G β J x₃ x₄ u v ≤
      (M₁ + M₂) * (M₃ + M₄) * twoPt G β J u v ^ 2 *
        (twoPt G β J x₁ u * twoPt G β J u x₂ * (twoPt G β J x₃ u * twoPt G β J u x₄)) := by
    intro v hv
    have t1 := k2Tree_le_harnack G hβ hJ x₁ x₂ u v (h₁ v hv) (h₂ v hv)
    have t2 := k2Tree_le_harnack G hβ hJ x₃ x₄ u v (h₃ v hv) (h₄ v hv)
    calc _ ≤ ((M₁ + M₂) * (twoPt G β J x₁ u * twoPt G β J u x₂ * twoPt G β J u v)) *
          ((M₃ + M₄) * (twoPt G β J x₃ u * twoPt G β J u x₄ * twoPt G β J u v)) :=
          mul_le_mul t1 t2 (by
            unfold k2Tree
            have := hn x₃ u; have := hn u v; have := hn v x₄; have := hn x₃ v
            have := hn v u; have := hn u x₄
            positivity) (mul_nonneg (add_nonneg hM₁ hM₂) (by
            have := hn x₁ u; have := hn u x₂; have := hn u v; positivity))
      _ = _ := by ring
  calc _ ≤ (currentSum G β J ∅) ^ 4 * ∑ v ∈ W, (M₁ + M₂) * (M₃ + M₄) * twoPt G β J u v ^ 2 *
        (twoPt G β J x₁ u * twoPt G β J u x₂ * (twoPt G β J x₃ u * twoPt G β J u x₄)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum key) hz
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

end FiniteGraph

/-! ## Part C: quantitative subgraph two-point differences at `β_c(4)` -/

section Quantitative

private lemma tanh_nonneg_k2 {t : ℝ} (ht : 0 ≤ t) : 0 ≤ Real.tanh t := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_nonneg (Real.sinh_nonneg_iff.mpr ht) (Real.cosh_pos _).le

private lemma tanh_unit_eq_zero (n : ℕ) (x y : {v // v ∈ boxFinset 4 n})
    (h : ¬ (graphS 4 (boxFinset 4 n)).Adj x y) :
    Real.tanh (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(x, y)) = 0 := by
  simp [unitEdgeCoupling, SimpleGraph.mem_edgeSet, h]

/-- `‖a - b‖_∞` is symmetric. -/
lemma supDist_comm_k2 {d : ℕ} (a b : Site d) : supDist a b = supDist b a := by
  unfold supDist
  congr 1
  funext i
  rw [show b i - a i = -(a i - b i) by ring, Int.natAbs_neg]

/-- **Boundary sums on `B_n`:** if every boundary pair `x ∈ S`, `y ∉ S`, `x ~ y` has
`‖x - u‖_∞ = ρ` and `0 ≤ g x y ≤ K`, then
`Σ_{x ∈ S, y ∉ S} tanh(β_c J_{xy}) g x y ≤ 625 · 8 (2ρ+1)³ · K`
(sphere count of #128 times the ball count `#{y : ‖y - x‖_∞ < 2} ≤ 5⁴`). -/
theorem box_boundary_sum_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (S : Finset {v // v ∈ boxFinset 4 n}) (ρ : ℕ) {K : ℝ} (hK : 0 ≤ K)
    (g : {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ)
    (hg : ∀ x ∈ S, ∀ y ∉ S, (graphS 4 (boxFinset 4 n)).Adj x y →
      supDist u.1 x.1 = ρ ∧ 0 ≤ g x y ∧ g x y ≤ K) :
    ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S),
        Real.tanh (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(x, y)) *
          g x y ≤
      625 * ((8 * (2 * ρ + 1) ^ 3 : ℕ) : ℝ) * K := by
  classical
  set I : {v // v ∈ boxFinset 4 n} → {v // v ∈ boxFinset 4 n} → ℝ := fun x y =>
    if supDist u.1 x.1 = ρ ∧ supDist x.1 y.1 < 2 then K else 0
  have hI0 : ∀ x y, 0 ≤ I x y := fun x y => by
    simp only [I]; split_ifs <;> simp [hK]
  have step1 : ∀ x ∈ S, ∀ y ∈ (Finset.univ \ S),
      Real.tanh (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(x, y)) *
        g x y ≤ I x y := by
    intro x hx y hy
    have hy' : y ∉ S := (Finset.mem_sdiff.1 hy).2
    by_cases hadj : (graphS 4 (boxFinset 4 n)).Adj x y
    · obtain ⟨hρ, hg0, hgK⟩ := hg x hx y hy' hadj
      have hd : supDist x.1 y.1 < 2 := by
        have := supDist_le_of_adj hadj x.1
        rw [supDist_eq_zero_iff.2 rfl] at this
        omega
      simp only [I, hρ, hd, and_self, ↓reduceIte]
      have ht0 := tanh_nonneg_k2
        (mul_nonneg betaC_four_pos.le (unitEdgeCoupling_nonneg (graphS 4 (boxFinset 4 n))
          s(x, y)))
      have ht1 := (Real.tanh_lt_one
        (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(x, y))).le
      calc _ ≤ 1 * K := mul_le_mul ht1 hgK hg0 zero_le_one
        _ = K := one_mul K
    · rw [tanh_unit_eq_zero n x y hadj, zero_mul]
      exact hI0 x y
  have step2 : ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S), I x y ≤ ∑ x, ∑ y, I x y := by
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) fun y _ _ => hI0 x y).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      fun x _ _ => Finset.sum_nonneg fun y _ => hI0 x y
  have step3 : ∀ x, ∑ y, I x y ≤ if supDist u.1 x.1 = ρ then 625 * K else 0 := by
    intro x
    by_cases hx : supDist u.1 x.1 = ρ
    · simp only [I, hx, true_and, ↓reduceIte]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := box_supDist_ball_card_le (boxFinset 4 n) 2 x
      exact mul_le_mul_of_nonneg_right (hc.trans (le_of_eq (by norm_num))) hK
    · simp [I, hx]
  have step4 : ∑ x : {v // v ∈ boxFinset 4 n},
      (if supDist u.1 x.1 = ρ then 625 * K else (0 : ℝ)) ≤
      625 * ((8 * (2 * ρ + 1) ^ 3 : ℕ) : ℝ) * K := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hc : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = ρ).card : ℝ) ≤ ((8 * (2 * ρ + 1) ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast card_supDist_sphere_le n u.1 ρ
    nlinarith [hc]
  calc _ ≤ ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S), I x y :=
        Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => step1 x hx y hy
    _ ≤ ∑ x, ∑ y, I x y := step2
    _ ≤ _ := (Finset.sum_le_sum fun x _ => step3 x).trans step4

/-- `C / s² ≤ 4 C / r²` when `0 < r ≤ 2 s`. -/
lemma div_sq_le_of_two_mul {C s r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (hs : r ≤ 2 * s) :
    C / s ^ 2 ≤ 4 * C / r ^ 2 := by
  have hs0 : 0 < s := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : r ^ 2 ≤ 4 * s ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this hC]

private lemma couplingIn_unit_nonneg (n : ℕ) (S : Finset {v // v ∈ boxFinset 4 n}) :
    ∀ e, 0 ≤ couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) S e := fun e => by
  unfold couplingIn
  split_ifs
  · exact unitEdgeCoupling_nonneg _ e
  · exact le_rfl

/-- **Quantitative inner form (P35-C16b, Part C):** at `β_c(4)`, uniformly in `n`, for
`r₂ ≥ 2` and `‖v - u‖_∞ ≤ r₂ / 2`,
`0 ≤ G_{B_n}(u,v) - G_{B(u,r₂)}(u,v) ≤ C₁ / r₂`, with `C₁ = 640000 C²`, `C` of #25. -/
theorem box4G_sub_ball_le_inv :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ (n : ℕ) (u v : {v // v ∈ boxFinset 4 n}) (r₂ : ℕ), 2 ≤ r₂ →
      2 * supDist u.1 v.1 ≤ r₂ →
      0 ≤ twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v -
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ∧
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v -
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ≤
        C₁ / r₂ := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  refine ⟨640000 * C ^ 2, by positivity, fun n u v r₂ hr₂ huv => ?_⟩
  set Gr := graphS 4 (boxFinset 4 n)
  have hv : supDist u.1 v.1 < r₂ := by omega
  obtain ⟨h0, h1⟩ := box_twoPoint_sub_ball_le n u v (by omega) hv
  refine ⟨h0, h1.trans ?_⟩
  have hR : (2 : ℝ) ≤ r₂ := by exact_mod_cast hr₂
  have hR0 : (0 : ℝ) < r₂ := by linarith
  set K : ℝ := 4 * C / (r₂ : ℝ) ^ 2 * (4 * C / (r₂ : ℝ) ^ 2)
  have hK : 0 ≤ K := by positivity
  have hb := box_boundary_sum_le n u (ivBallSet n u r₂) (r₂ - 1) hK
    (fun x y => twoPointJ Gr (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling Gr) (ivBallSet n u r₂)) u x *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y v) (by
    intro x hx y hy hadj
    simp only [ivBallSet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx hy
    have hxy := supDist_le_of_adj hadj u.1
    have hρ : supDist u.1 x.1 = r₂ - 1 := by omega
    refine ⟨hρ, mul_nonneg (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (couplingIn_unit_nonneg n _) _ _) (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (unitEdgeCoupling_nonneg _) _ _), ?_⟩
    -- the two factors
    have hxu : x ≠ u := fun h => by subst h; rw [supDist_eq_zero_iff.2 rfl] at hρ; omega
    have hf1 : twoPointJ Gr (Ising.betaC 4)
        (couplingIn (unitEdgeCoupling Gr) (ivBallSet n u r₂)) u x ≤ 4 * C / (r₂ : ℝ) ^ 2 := by
      refine (twoPointJ_couplingIn_le _ _ _ betaC_four_pos.le (unitEdgeCoupling_nonneg _)
        _ _ _).trans ?_
      rw [← twoPt_eq_twoPointJ]
      refine (hIR (boxFinset 4 n) u x hxu).trans ?_
      refine div_sq_le_of_two_mul hC.le hR0 ?_
      have : r₂ ≤ 2 * supDist u.1 x.1 := by omega
      have h' : ((r₂ : ℕ) : ℝ) ≤ 2 * ((supDist u.1 x.1 : ℕ) : ℝ) := by exact_mod_cast this
      simpa [supDist] using h'
    have hyv' : r₂ ≤ 2 * supDist y.1 v.1 := by
      have t := supDist_le_add u.1 v.1 y.1
      rw [supDist_comm_k2 v.1 y.1] at t
      omega
    have hyv : y ≠ v := fun h => by
      subst h; rw [supDist_eq_zero_iff.2 rfl] at hyv'; omega
    have hf2 : twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y v ≤
        4 * C / (r₂ : ℝ) ^ 2 := by
      rw [← twoPt_eq_twoPointJ]
      refine (hIR (boxFinset 4 n) y v (Ne.symm hyv)).trans ?_
      refine div_sq_le_of_two_mul hC.le hR0 ?_
      have h' : ((r₂ : ℕ) : ℝ) ≤ 2 * ((supDist y.1 v.1 : ℕ) : ℝ) := by exact_mod_cast hyv'
      simpa [supDist] using h'
    exact mul_le_mul hf1 hf2 (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (unitEdgeCoupling_nonneg _) _ _) (by positivity))
  have hsum : ∑ x ∈ ivBallSet n u r₂, ∑ y ∈ (Finset.univ \ ivBallSet n u r₂),
      Real.tanh (Ising.betaC 4 * unitEdgeCoupling Gr s(x, y)) *
        twoPointJ Gr (Ising.betaC 4) (couplingIn (unitEdgeCoupling Gr) (ivBallSet n u r₂)) u x *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y v =
      ∑ x ∈ ivBallSet n u r₂, ∑ y ∈ (Finset.univ \ ivBallSet n u r₂),
      Real.tanh (Ising.betaC 4 * unitEdgeCoupling Gr s(x, y)) *
        (twoPointJ Gr (Ising.betaC 4) (couplingIn (unitEdgeCoupling Gr) (ivBallSet n u r₂)) u x *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y v) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hsum]
  refine hb.trans ?_
  have hcast : ((8 * (2 * (r₂ - 1) + 1) ^ 3 : ℕ) : ℝ) = 8 * (2 * (r₂ : ℝ) - 1) ^ 3 := by
    rw [show 2 * (r₂ - 1) + 1 = 2 * r₂ - 1 by omega]
    push_cast [Nat.cast_sub (show 1 ≤ 2 * r₂ by omega)]
    ring
  rw [hcast]
  have hc : 8 * (2 * (r₂ : ℝ) - 1) ^ 3 ≤ 64 * (r₂ : ℝ) ^ 3 := by
    have : 2 * (r₂ : ℝ) - 1 ≤ 2 * r₂ := by linarith
    have h3 := pow_le_pow_left₀ (by linarith) this 3
    nlinarith [h3]
  calc 625 * (8 * (2 * (r₂ : ℝ) - 1) ^ 3) * K ≤ 625 * (64 * (r₂ : ℝ) ^ 3) * K := by
        gcongr
    _ = 640000 * C ^ 2 / r₂ := by
        simp only [K]
        field_simp
        ring

/-- **Quantitative outer form under Harnack (P35-C16b, Part C):** at `β_c(4)`, uniformly in
`n`, for `r₁ ≥ 2`, `‖v - u‖_∞ ≥ r₁²`, `‖x₁ - u‖_∞ ≥ r₁`, and the Harnack comparison
`G(y,x₁) ≤ M G(u,x₁)` on `‖y - u‖_∞ < r₁`,
`0 ≤ G_{B_n}(v,x₁) - G_{B_n ∖ B(u,r₁)}(v,x₁) ≤ C₂ M G_{B_n}(u,x₁) / r₁`, with `C₂ = 540000 C`. -/
theorem box4G_sub_outside_le_harnack :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ (n : ℕ) (u v x₁ : {v // v ∈ boxFinset 4 n}) (r₁ : ℕ) (M : ℝ),
      2 ≤ r₁ → r₁ ^ 2 ≤ supDist u.1 v.1 → r₁ ≤ supDist u.1 x₁.1 → 0 ≤ M →
      (∀ y : {v // v ∈ boxFinset 4 n}, supDist u.1 y.1 < r₁ →
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) y x₁ ≤
          M * twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u x₁) →
      0 ≤ twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v x₁ -
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x₁ ∧
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v x₁ -
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x₁ ≤
        C₂ * M / r₁ * twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u x₁ := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  refine ⟨540000 * C, by positivity, fun n u v x₁ r₁ M hr₁ huv hux hM hH => ?_⟩
  set Gr := graphS 4 (boxFinset 4 n)
  have hr1sq : r₁ ≤ r₁ ^ 2 := by nlinarith
  obtain ⟨h0, h1⟩ := box_twoPoint_sub_outside_le n u v x₁ (hr1sq.trans huv) hux
  refine ⟨h0, h1.trans ?_⟩
  have hR : (2 : ℝ) ≤ r₁ := by exact_mod_cast hr₁
  have hR0 : (0 : ℝ) < r₁ := by linarith
  set g₀ := twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) u x₁
  have hg₀ : 0 ≤ g₀ := twoPointJ_nonneg _ _ _ betaC_four_pos.le (unitEdgeCoupling_nonneg _) _ _
  set K : ℝ := 4 * C / ((r₁ : ℝ) ^ 2) ^ 2 * (M * g₀)
  have hK : 0 ≤ K := by positivity
  have hb := box_boundary_sum_le n u (ivOutSet n u r₁) r₁ hK
    (fun a y => twoPointJ Gr (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling Gr) (ivOutSet n u r₁)) v a *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y x₁) (by
    intro a ha y hy hadj
    simp only [ivOutSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at ha hy
    have hay := supDist_le_of_adj hadj.symm u.1
    have hρ : supDist u.1 a.1 = r₁ := by omega
    refine ⟨hρ, mul_nonneg (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (couplingIn_unit_nonneg n _) _ _) (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (unitEdgeCoupling_nonneg _) _ _), ?_⟩
    have hva' : r₁ ^ 2 ≤ 2 * supDist v.1 a.1 := by
      have t := supDist_le_add u.1 a.1 v.1
      rw [supDist_comm_k2 a.1 v.1] at t
      nlinarith
    have hva : a ≠ v := fun h => by
      subst h; rw [supDist_eq_zero_iff.2 rfl] at hva'; nlinarith
    have hf1 : twoPointJ Gr (Ising.betaC 4)
        (couplingIn (unitEdgeCoupling Gr) (ivOutSet n u r₁)) v a ≤
        4 * C / ((r₁ : ℝ) ^ 2) ^ 2 := by
      refine (twoPointJ_couplingIn_le _ _ _ betaC_four_pos.le (unitEdgeCoupling_nonneg _)
        _ _ _).trans ?_
      rw [← twoPt_eq_twoPointJ]
      refine (hIR (boxFinset 4 n) v a hva).trans ?_
      refine div_sq_le_of_two_mul hC.le (by positivity) ?_
      have h' : ((r₁ ^ 2 : ℕ) : ℝ) ≤ 2 * ((supDist v.1 a.1 : ℕ) : ℝ) := by exact_mod_cast hva'
      simpa [supDist] using h'
    exact mul_le_mul hf1 (hH y hy) (twoPointJ_nonneg _ _ _ betaC_four_pos.le
      (unitEdgeCoupling_nonneg _) _ _) (by positivity))
  have hsum : ∑ a ∈ ivOutSet n u r₁, ∑ y ∈ (Finset.univ \ ivOutSet n u r₁),
      Real.tanh (Ising.betaC 4 * unitEdgeCoupling Gr s(a, y)) *
        twoPointJ Gr (Ising.betaC 4) (couplingIn (unitEdgeCoupling Gr) (ivOutSet n u r₁)) v a *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y x₁ =
      ∑ a ∈ ivOutSet n u r₁, ∑ y ∈ (Finset.univ \ ivOutSet n u r₁),
      Real.tanh (Ising.betaC 4 * unitEdgeCoupling Gr s(a, y)) *
        (twoPointJ Gr (Ising.betaC 4) (couplingIn (unitEdgeCoupling Gr) (ivOutSet n u r₁)) v a *
        twoPointJ Gr (Ising.betaC 4) (unitEdgeCoupling Gr) y x₁) :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
  rw [hsum]
  refine hb.trans ?_
  have hcast : ((8 * (2 * r₁ + 1) ^ 3 : ℕ) : ℝ) = 8 * (2 * (r₁ : ℝ) + 1) ^ 3 := by push_cast; ring
  rw [hcast]
  have hc : 8 * (2 * (r₁ : ℝ) + 1) ^ 3 ≤ 216 * (r₁ : ℝ) ^ 3 := by
    have : 2 * (r₁ : ℝ) + 1 ≤ 3 * r₁ := by linarith
    have h3 := pow_le_pow_left₀ (by linarith) this 3
    nlinarith [h3]
  calc 625 * (8 * (2 * (r₁ : ℝ) + 1) ^ 3) * K ≤ 625 * (216 * (r₁ : ℝ) ^ 3) * K := by
        gcongr
    _ = 540000 * C * M / r₁ * g₀ := by
        simp only [K]
        field_simp
        ring

end Quantitative

end Triviality
end Ising
end StatMech
