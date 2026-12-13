/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideBubbleHarnackLower
public import PhyslibExt.CondensedMatter.IsingModel.Sharpness.HighTempVertexField

/-!
# Partner-preserving shell error, shell walk lemmas, subgraph two-point differences (P35-C15b)

## Part A. The partner-preserving shell-boundary error

#141 (`pairConnCount_le_wideShell_add_err`) bounds the global count by the shell count plus
`Errᵢ = #{v ∈ W : u ↔ v in mᵢ, v one-sided in mᵢ}`. `Err₁` forgets that `v` is also connected to
`u` in the *other* current `m₂`, so its integral loses a factor `G(u,v)`. Here the error keeps the
partner connection:

  `ErrPair₁ = #{v ∈ W : u ↔ v in m₁, v one-sided in m₁, u ↔ v in m₂}`

(and `ErrPair₂` with the roles exchanged), and `pairConnCount_le_wideShell_add_errPair` proves

  `N_W ≤ N^{sh}_W + ErrPair₁ + ErrPair₂`,   `ErrPairᵢ ≤ Errᵢ`.

Each count is a count of a *product* event, so it factorizes under the re-rooted weight
(`wInt_reRooted_pairEventCount_eq`, any finite graph):

  `Z_u[ErrPair₁] = Σ_{v ∈ W} Z^{x₁u, ux₂}[u ↔ v ∧ oneSided v] · Z^{x₃u, ux₄}[u ↔ v]`.

The partner factor is bounded by switching back to the sources `x₃x₄, ∅` and #59's two-vertex
hitting bound (`dce_partner_le`):

  `Z^{x₃u, ux₄}[u ↔ v] / Z₀² ≤ Σ_w G(x₃,w) G(w,u) G(w,v) (G(u,x₄)G(v,w) + G(u,v)G(x₄,w) +
    G(u,w)G(x₄,v))`.

## Part B. Shell walk lemmas on `B_n`

With `f` a `1`-Lipschitz height (here `‖· - u‖_∞`) and the shell `[r₁, r₂)` cut exactly as
`ivShellEdge` cuts it (both ends in the shell):

* `exists_innerHit`: a path from `v` (in the shell) to a point of height `≤ r₁` using only edges
  with both ends below `r₂` meets height `r₁`, and its initial piece lies in the shell. On `B_n`
  (`ivShell_inner_of_ball`): `u ↔ v` inside the ball `{‖· - u‖_∞ < r₂}` gives
  `v ↔_{shell} S(r₁)`.
* `exists_outerHit`: symmetric; `v ↔ x₁` using only edges with both ends at height `≥ r₁`, and
  `‖x₁ - u‖_∞ ≥ r₂ - 1`, give `v ↔_{shell} S(r₂ - 1)` (`ivShell_outer_of_ext`).
* `ivShellOneSided_split`: so a one-sided `v` connected to `u` is not connected to `u` inside the
  ball, or not connected to `x₁` outside the inner ball.

## Part C. Subgraph two-point differences (0 Props)

`twoPointJ_sub_couplingIn_le` (any finite graph, `β > 0`, `J ≥ 0`, `o, z ∈ S`):

  `0 ≤ ⟨σ_oσ_z⟩ - ⟨σ_oσ_z⟩_{J|S} ≤ Σ_{x ∈ S, y ∉ S} tanh(βJ_{xy}) ⟨σ_oσ_x⟩_{J|S} ⟨σ_yσ_z⟩`.

This is the Simon–Lieb inequality for a target *inside* `S`. It is proved from the existing
Simon–Lieb inequality (`twoPointJ_simon_finite`, target outside `S`) on `G` plus a ghost vertex
joined to `z` alone (`withGhost`, `vertexGhostCoupling J (pointField z 1)`): the ghost is a
pendant vertex, and `ghost_twoPoint_pendant` computes exactly

  `⟨σ_aσ_ghost⟩ = tanh(βK) ⟨σ_aσ_z⟩`.

The ghost edge `{z, ghost}` contributes the term `tanh β ⟨σ_oσ_z⟩_{J|S}` to the Simon–Lieb sum,
which is the subtracted term. On `B_n` this gives both forms asked for, with the ball
`S = {‖· - u‖_∞ < r₂}` (`box_twoPoint_sub_ball_le`) and with the complement of the ball
`S = {‖· - u‖_∞ ≥ r₁}` (`box_twoPoint_sub_outside_le`).

## Not done here

* The bound is in Lieb's *edge* form `tanh(βJ_{xy}) G_S(o,x) G(y,z)` with `x ∈ S, y ∉ S`, not the
  vertex form `G_S(o,b) G(b,z)` of the packet; no `O(1/r₂)` corollary via the IR bound is drawn.
* No bound on `Z^{x₁u, ux₂}[u ↔ v ∧ oneSided v]` itself.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235, Section 6.
- B. Simon, *Correlation inequalities and the decay of correlations in ferromagnets*, Comm. Math.
  Phys. 77 (1980) 111–126; E. H. Lieb, *A refinement of Simon's correlation inequality*, Comm.
  Math. Phys. 77 (1980) 127–135.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## Part A: product events under the re-rooted weight -/

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Product rule for two sum events:** the four-current integral of
`{P₁(n₁ + n₁')} ∩ {P₂(n₂ + n₂')}` is `Z^{A₁,B₁}[P₁] · Z^{A₂,B₂}[P₂]`. -/
lemma wInt_fourCurrent_event_event {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ B₁ A₂ B₂ : Finset V) (P₁ P₂ : Current V → Prop) :
    wInt (fourCurrentWeight G β J A₁ B₁ A₂ B₂) (fun q =>
        if P₁ (pairSum G q.1) ∧ P₂ (pairSum G q.2) then 1 else 0) =
      doubleCurrentEventSum G β J A₁ B₁ P₁ * doubleCurrentEventSum G β J A₂ B₂ P₂ := by
  rw [fourCurrentWeight_eq_prodW]
  simp_rw [ite_and_eq_mul]
  rw [wInt_prodW_mul (summable_pairW G β J A₁ B₁) (summable_pairW G β J A₂ B₂)
    (pairW_nonneg G hβ hJ A₁ B₁) (pairW_nonneg G hβ hJ A₂ B₂)
    (f := fun p => if P₁ (pairSum G p) then (1 : ℝ) else 0)
    (g := fun p => if P₂ (pairSum G p) then (1 : ℝ) else 0)
    (C := 1) (D := 1) (fun _ => abs_ite_one_zero_le _) (fun _ => abs_ite_one_zero_le _)]
  exact congrArg₂ (· * ·) (wInt_pairW_ind_eq G β J A₁ B₁ P₁)
    (wInt_pairW_ind_eq G β J A₂ B₂ P₂)

open Classical in
/-- **Product-event count:** the number of `v ∈ W` with `P₁ v m₁` and `P₂ v m₂`. -/
noncomputable def pairEventCount (W : Finset V) (P₁ P₂ : V → Current V → Prop)
    (m₁ m₂ : Current V) : ℝ :=
  ((W.filter fun v => P₁ v m₁ ∧ P₂ v m₂).card : ℝ)

omit [Fintype V] [DecidableEq V] in
lemma pairEventCount_nonneg (W : Finset V) (P₁ P₂ : V → Current V → Prop) (m₁ m₂ : Current V) :
    0 ≤ pairEventCount W P₁ P₂ m₁ m₂ :=
  Nat.cast_nonneg _

omit [Fintype V] [DecidableEq V] in
lemma pairEventCount_le_card (W : Finset V) (P₁ P₂ : V → Current V → Prop)
    (m₁ m₂ : Current V) : pairEventCount W P₁ P₂ m₁ m₂ ≤ W.card := by
  classical
  unfold pairEventCount
  exact_mod_cast Finset.card_filter_le _ _

open Classical in
/-- **Exact factorization of a product-event count under the re-rooted weight (finite graphs):**
`Z_u[#{v ∈ W : P₁ v m₁ ∧ P₂ v m₂}] = Σ_{v ∈ W} Z^{x₁u, ux₂}[P₁ v] · Z^{x₃u, ux₄}[P₂ v]`. -/
theorem wInt_reRooted_pairEventCount_eq {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₁ x₂ x₃ x₄ u : V) (W : Finset V)
    (P₁ P₂ : V → Current V → Prop) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairEventCount W P₁ P₂ (pairSum G q.1) (pairSum G q.2)) =
      ∑ v ∈ W, doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂) (P₁ v) *
        doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄) (P₂ v) := by
  have hsum : ∀ v, Summable fun q => reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅
      x₁ x₃ u q * (if P₁ v (pairSum G q.1) ∧ P₂ v (pairSum G q.2) then 1 else 0) := fun v =>
    (summable_reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u).of_nonneg_of_le
      (fun q => mul_nonneg
        (reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q)
        (by split_ifs <;> norm_num))
      fun q => by
        have := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u q
        split_ifs <;> simp [this]
  unfold pairEventCount
  simp_rw [Finset.natCast_card_filter]
  unfold wInt
  simp_rw [Finset.mul_sum]
  rw [Summable.tsum_finsetSum fun v _ => hsum v]
  refine Finset.sum_congr rfl fun v _ => ?_
  have h := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun d => P₁ v d.1 ∧ P₂ v d.2)
  unfold wInt at h
  simp only [sumData] at h
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h.trans ?_)
  have h2 := wInt_fourCurrent_event_event G hβ hJ (pairSrc x₁ x₂ ∆ pairSrc x₁ u) (pairSrc x₁ u)
    (pairSrc x₃ x₄ ∆ pairSrc x₃ u) (pairSrc x₃ u) (P₁ v) (P₂ v)
  unfold wInt at h2
  refine (tsum_mul_ite_congr _ _ _ fun _ => Iff.rfl).trans (h2.trans ?_)
  rw [dce_reRooted_sources, dce_reRooted_sources]

open Classical in
/-- **The partner factor (finite graphs):** switching `Z^{x₃u, ux₄}[u ↔ v]` back to the sources
`x₃x₄, ∅` and #59's two-vertex hitting bound give
`Z^{x₃u, ux₄}[u ↔ v] / Z₀² ≤ Σ_w G(x₃,w)G(w,u)G(w,v)(G(u,x₄)G(v,w) + G(u,v)G(x₄,w) +
G(u,w)G(x₄,v))`. -/
theorem dce_partner_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₃ x₄ u v : V) :
    doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
        (fun m => CurrentConnected G m u v) / (currentSum G β J ∅) ^ 2 ≤
      ∑ w : V, twoPt G β J x₃ w * twoPt G β J w u * twoPt G β J w v *
        (twoPt G β J u x₄ * twoPt G β J v w + twoPt G β J u v * twoPt G β J x₄ w +
          twoPt G β J u w * twoPt G β J x₄ v) := by
  have e1 : doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
      (fun m => CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc x₃ x₄) ∅
        (fun m => CurrentConnected G m x₃ u ∧ CurrentConnected G m x₃ v) := by
    rw [← dce_reRooted_sources, doubleCurrentEventSum_switch_pairSrc]
    unfold doubleCurrentEventSum
    refine tsum_congr fun pq => ?_
    congr 1
    refine if_congr ⟨fun h => ⟨h.2, CurrentConnected.trans G h.2 h.1⟩, fun h => ⟨?_, h.1⟩⟩
      rfl rfl
    exact CurrentConnected.trans G (CurrentConnected.symm G h.1) h.2
  rw [e1]
  exact sourced_doubleCurrent_twoVertex_hit_le G hβ hJ x₃ x₄ u v

end FiniteGraph

/-! ### The partner-preserving error on `B_n` -/

section BoxError

/-- The event of `ErrPair₁` on the first current: `u ↔ v` and `v` one-sided in the shell. -/
def ivOneSidedConn (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (v : {v // v ∈ boxFinset 4 n}) (m : Current {v // v ∈ boxFinset 4 n}) : Prop :=
  CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧ ivShellOneSided n u r₁ r₂ m v

/-- The partner event: `u ↔ v`. -/
def ivConn (n : ℕ) (u v : {v // v ∈ boxFinset 4 n}) (m : Current {v // v ∈ boxFinset 4 n}) :
    Prop :=
  CurrentConnected (graphS 4 (boxFinset 4 n)) m u v

/-- **Partner-preserving error, first current:**
`ErrPair₁ = #{v ∈ W : u ↔ v in m₁, v one-sided in m₁, u ↔ v in m₂}`. -/
noncomputable def ivShellBoundaryErrPair₁ (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m₁ m₂ : Current {v // v ∈ boxFinset 4 n}) :
    ℝ :=
  pairEventCount W (ivOneSidedConn n u r₁ r₂) (ivConn n u) m₁ m₂

/-- **Partner-preserving error, second current:**
`ErrPair₂ = #{v ∈ W : u ↔ v in m₁, u ↔ v in m₂, v one-sided in m₂}`. -/
noncomputable def ivShellBoundaryErrPair₂ (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m₁ m₂ : Current {v // v ∈ boxFinset 4 n}) :
    ℝ :=
  pairEventCount W (ivConn n u) (ivOneSidedConn n u r₁ r₂) m₁ m₂

open Classical in
/-- `ErrPair₁ ≤ Err₁`: keeping the partner only removes terms. -/
lemma ivShellBoundaryErrPair₁_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m₁ m₂ : Current {v // v ∈ boxFinset 4 n}) :
    ivShellBoundaryErrPair₁ n u W r₁ r₂ m₁ m₂ ≤ ivShellBoundaryErr n u W r₁ r₂ m₁ := by
  unfold ivShellBoundaryErrPair₁ pairEventCount ivShellBoundaryErr
  refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.1⟩

open Classical in
/-- `ErrPair₂ ≤ Err₂`. -/
lemma ivShellBoundaryErrPair₂_le (n : ℕ) (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) (m₁ m₂ : Current {v // v ∈ boxFinset 4 n}) :
    ivShellBoundaryErrPair₂ n u W r₁ r₂ m₁ m₂ ≤ ivShellBoundaryErr n u W r₁ r₂ m₂ := by
  unfold ivShellBoundaryErrPair₂ pairEventCount ivShellBoundaryErr
  refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, hv.2.2⟩

open Classical in
/-- **Global count versus shell count, partner kept (P35-C15b, Part A):** for `W` inside the
block annuli `B` and inside the shell `[r₁, r₂)`,
`N_W ≤ N^{sh}_W + ErrPair₁ + ErrPair₂`. -/
theorem pairConnCount_le_wideShell_add_errPair {n : ℕ} (u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    pairConnCount (graphS 4 (boxFinset 4 n)) W u (pairSum (graphS 4 (boxFinset 4 n)) q.1)
        (pairSum (graphS 4 (boxFinset 4 n)) q.2) ≤
      ivWideShellCount n u B r₁ r₂ q +
        ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
          (pairSum (graphS 4 (boxFinset 4 n)) q.2) +
        ivShellBoundaryErrPair₂ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
          (pairSum (graphS 4 (boxFinset 4 n)) q.2) := by
  set G := graphS 4 (boxFinset 4 n)
  set m₁ := pairSum G q.1
  set m₂ := pairSum G q.2
  rw [pairConnCount_eq_cross_add_not u W r₁ r₂ m₁ m₂, add_assoc]
  refine add_le_add ?_ ?_
  · unfold ivWideShellCount
    rw [restrictConfig_sum₁_eq, restrictConfig_sum₂_eq]
    refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hWB hv.1, hv.2.2⟩
  · unfold ivShellBoundaryErrPair₁ ivShellBoundaryErrPair₂ pairEventCount
    have hsub : (W.filter fun v => (CurrentConnected G m₁ u v ∧ CurrentConnected G m₂ u v) ∧
        ¬ (ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v ∧
          ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v)) ⊆
        (W.filter fun v => ivOneSidedConn n u r₁ r₂ v m₁ ∧ ivConn n u v m₂) ∪
          (W.filter fun v => ivConn n u v m₁ ∧ ivOneSidedConn n u r₁ r₂ v m₂) := by
      intro v hv
      rw [Finset.mem_filter] at hv
      obtain ⟨hvW, ⟨hc₁, hc₂⟩, hx⟩ := hv
      obtain ⟨h₁, h₂⟩ := hWr v hvW
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      by_cases hx₁ : ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₁) v
      · have hx₂ : ¬ ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m₂) v :=
          fun h => hx ⟨hx₁, h⟩
        exact Or.inr ⟨hvW, hc₁, hc₂, ivShellOneSided_of_not_crosses u m₂ hc₂ h₁ h₂ hx₂⟩
      · exact Or.inl ⟨hvW, ⟨hc₁, ivShellOneSided_of_not_crosses u m₁ hc₁ h₁ h₂ hx₁⟩, hc₂⟩
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

open Classical in
/-- **Part A, integrated against `ivRW`:**
`Z_u[N_W] ≤ Z_u[N^{sh}_W] + Z_u[ErrPair₁] + Z_u[ErrPair₂]`. -/
theorem wInt_ivRW_pairConnCount_le_errPair {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => pairConnCount (graphS 4 (boxFinset 4 n)) W u
          (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
            (pairSum (graphS 4 (boxFinset 4 n)) q.2)) +
        wInt (ivRW n x₁ x₂ x₃ x₄ u)
          (fun q => ivShellBoundaryErrPair₂ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
            (pairSum (graphS 4 (boxFinset 4 n)) q.2)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have sN : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      pairConnCount G W u (pairSum G q.1) (pairSum G q.2) :=
    summable_mul_of_abs_le hw hw0 (C := W.card) fun q => by
      rw [abs_of_nonneg (pairConnCount_nonneg G _ _ _ _)]
      unfold pairConnCount
      exact_mod_cast Finset.card_filter_le _ _
  have sS : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q * ivWideShellCount n u B r₁ r₂ q :=
    summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivWideShellCount_nonneg n u B r₁ r₂ q)]
      exact ivWideShellCount_le n u B r₁ r₂ q
  have sE₁ : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum G q.1) (pairSum G q.2) :=
    summable_mul_of_abs_le hw hw0 fun q => by
      simp only [ivShellBoundaryErrPair₁]
      rw [abs_of_nonneg (pairEventCount_nonneg _ _ _ _ _)]
      exact pairEventCount_le_card _ _ _ _ _
  have sE₂ : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      ivShellBoundaryErrPair₂ n u W r₁ r₂ (pairSum G q.1) (pairSum G q.2) :=
    summable_mul_of_abs_le hw hw0 fun q => by
      simp only [ivShellBoundaryErrPair₂]
      rw [abs_of_nonneg (pairEventCount_nonneg _ _ _ _ _)]
      exact pairEventCount_le_card _ _ _ _ _
  have sSE : Summable fun q => ivRW n x₁ x₂ x₃ x₄ u q *
      (ivWideShellCount n u B r₁ r₂ q +
        ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum G q.1) (pairSum G q.2)) :=
    (sS.add sE₁).congr fun q => by ring
  rw [← wInt_add_eq sS sE₁, ← wInt_add_eq sSE sE₂]
  refine wInt_mono hw0 sN ((sSE.add sE₂).congr fun q => by ring) fun q => ?_
  exact pairConnCount_le_wideShell_add_errPair u W B r₁ r₂ hWB hWr q

open Classical in
/-- **Exact factorization of the partner-preserving error (P35-C15b, Part A):**
`Z_u[ErrPair₁] = Σ_{v ∈ W} Z^{x₁u, ux₂}[u ↔ v ∧ oneSided v] · Z^{x₃u, ux₄}[u ↔ v]`. -/
theorem wInt_ivRW_errPair₁_eq {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
          (pairSum (graphS 4 (boxFinset 4 n)) q.2)) =
      ∑ v ∈ W, doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (ivOneSidedConn n u r₁ r₂ v) *
        doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₃ u) (pairSrc u x₄)
          (ivConn n u v) :=
  wInt_reRooted_pairEventCount_eq _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) x₁ x₂ x₃ x₄ u W _ _

open Classical in
/-- **Exact factorization, second current:**
`Z_u[ErrPair₂] = Σ_{v ∈ W} Z^{x₁u, ux₂}[u ↔ v] · Z^{x₃u, ux₄}[u ↔ v ∧ oneSided v]`. -/
theorem wInt_ivRW_errPair₂_eq {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => ivShellBoundaryErrPair₂ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
          (pairSum (graphS 4 (boxFinset 4 n)) q.2)) =
      ∑ v ∈ W, doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (ivConn n u v) *
        doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₃ u) (pairSrc u x₄)
          (ivOneSidedConn n u r₁ r₂ v) :=
  wInt_reRooted_pairEventCount_eq _ betaC_four_pos.le
    (fun e _ => unitEdgeCoupling_nonneg _ e) x₁ x₂ x₃ x₄ u W _ _

open Classical in
/-- **The partner-preserving error with its partner bounded:** with `G = G_{B_n}` at `β_c(4)`,
`Z_u[ErrPair₁] ≤ Z₀² Σ_{v ∈ W} Z^{x₁u, ux₂}[u ↔ v ∧ oneSided v] · Hit(x₃, x₄, u, v)`, where
`Hit` is the right side of `dce_partner_le`. -/
theorem wInt_ivRW_errPair₁_le {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => ivShellBoundaryErrPair₁ n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1)
          (pairSum (graphS 4 (boxFinset 4 n)) q.2)) ≤
      (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 *
        ∑ v ∈ W, doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (ivOneSidedConn n u r₁ r₂ v) *
        ∑ w : {v // v ∈ boxFinset 4 n},
          twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₃ w *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) w u *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) w v *
          (twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u x₄ *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v w +
          twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₄ w +
          twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u w *
            twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
              (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) x₄ v) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ : 0 < (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅) ^ 2 :=
    pow_pos (currentSum_empty_pos G _ _) 2
  rw [wInt_ivRW_errPair₁_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  have hp := dce_partner_le G hβ hJ x₃ x₄ u v
  rw [div_le_iff₀ hZ] at hp
  have h1 : 0 ≤ doubleCurrentEventSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u)
      (pairSrc u x₂) (ivOneSidedConn n u r₁ r₂ v) :=
    doubleCurrentEventSum_nonneg_pz G hβ hJ _ _ _
  calc _ ≤ doubleCurrentEventSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u)
        (pairSrc u x₂) (ivOneSidedConn n u r₁ r₂ v) * (_ * _) :=
        mul_le_mul_of_nonneg_left hp h1
    _ = _ := by ring

end BoxError

/-! ## Part B: shell walk lemmas -/

section ShellWalk

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- An edge of the current restricted to `P` satisfies `P` and is an edge of the current. -/
lemma restrictCurrent_adj {P : Sym2 V → Prop} {m : Current V} {a b : V}
    (h : (currentSubgraph G (restrictCurrent P m)).Adj a b) :
    G.Adj a b ∧ P s(a, b) ∧ 1 ≤ m s(a, b) := by
  classical
  obtain ⟨hadj, hm⟩ := h
  unfold restrictCurrent at hm
  by_cases hP : P s(a, b)
  · simp only [hP, ite_true] at hm
    exact ⟨hadj, hP, hm⟩
  · simp [hP] at hm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- An edge satisfying `P` of the current is an edge of the current restricted to `P`. -/
lemma restrictCurrent_adj_of {P : Sym2 V → Prop} {m : Current V} {a b : V} (hadj : G.Adj a b)
    (hP : P s(a, b)) (hm : 1 ≤ m s(a, b)) :
    (currentSubgraph G (restrictCurrent P m)).Adj a b := by
  classical
  refine ⟨hadj, ?_⟩
  unfold restrictCurrent
  simpa [hP] using hm

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Inner hit (any graph):** let `f` change by at most `1` along edges. If `v ↔ w` by `m`
restricted to the edges with both ends below `hi`, `lo ≤ f v < hi` and `f w ≤ lo`, then `v` is
joined, inside the shell `[lo, hi)`, to a vertex at height `lo`. -/
theorem exists_innerHit (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {lo hi : ℕ} (m : Current V) {v w : V} (hw : f w ≤ lo)
    (hvw : CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, f x < hi) m) v w)
    (hlo : lo ≤ f v) (hhi : f v < hi) :
    ∃ a, f a = lo ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v a := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact ⟨_, le_antisymm hw hlo, CurrentConnected.refl G _ _⟩
  | @cons a b c hadj p ih =>
    by_cases hend : f a = lo
    · exact ⟨a, hend, CurrentConnected.refl G _ _⟩
    obtain ⟨hG, hP, hm⟩ := restrictCurrent_adj G hadj
    have hab := hf a b hG
    have hb : f b < hi := hP b (Sym2.mem_mk_right a b)
    obtain ⟨y, hy, hc⟩ := ih hw (by omega) hb
    refine ⟨y, hy, SimpleGraph.Reachable.trans ?_ hc⟩
    refine SimpleGraph.Adj.reachable (restrictCurrent_adj_of G hG ?_ hm)
    intro x hx
    rcases Sym2.mem_iff.1 hx with h | h <;> rw [h] <;> omega

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- **Outer hit (any graph):** if `v ↔ w` by `m` restricted to the edges with both ends at height
`≥ lo`, `lo ≤ f v < hi` and `f w + 1 ≥ hi`, then `v` is joined, inside the shell `[lo, hi)`, to a
vertex at height `hi - 1`. -/
theorem exists_outerHit (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    {lo hi : ℕ} (m : Current V) {v w : V} (hw : hi ≤ f w + 1)
    (hvw : CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x) m) v w)
    (hlo : lo ≤ f v) (hhi : f v < hi) :
    ∃ b, f b + 1 = hi ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v b := by
  obtain ⟨p⟩ := hvw
  induction p with
  | nil => exact ⟨_, by omega, CurrentConnected.refl G _ _⟩
  | @cons a b c hadj p ih =>
    by_cases hend : f a + 1 = hi
    · exact ⟨a, hend, CurrentConnected.refl G _ _⟩
    obtain ⟨hG, hP, hm⟩ := restrictCurrent_adj G hadj
    have hab := hf a b hG
    have hb : lo ≤ f b := hP b (Sym2.mem_mk_right a b)
    obtain ⟨y, hy, hc⟩ := ih hw hb (by omega)
    refine ⟨y, hy, SimpleGraph.Reachable.trans ?_ hc⟩
    refine SimpleGraph.Adj.reachable (restrictCurrent_adj_of G hG ?_ hm)
    intro x hx
    have ha : lo ≤ f a := hlo
    rcases Sym2.mem_iff.1 hx with h | h <;> rw [h] <;> omega

end ShellWalk

section BoxWalk

/-- Edges with both ends inside the ball `{‖· - u‖_∞ < r}`. -/
def ivBallEdge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : Prop :=
  ∀ v ∈ e, supDist u.1 v.1 < r

/-- Edges with both ends outside the ball `{‖· - u‖_∞ < r}`. -/
def ivExtEdge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ)
    (e : Sym2 {v // v ∈ boxFinset 4 n}) : Prop :=
  ∀ v ∈ e, r ≤ supDist u.1 v.1

/-- **Ball connection reaches the inner sphere:** if `u ↔ v` inside the ball `{‖· - u‖_∞ < r₂}`
and `r₁ ≤ ‖v - u‖_∞ < r₂`, then `v` reaches the sphere `r₁` inside the shell `[r₁, r₂)`. -/
theorem ivShell_inner_of_ball {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {v : {v // v ∈ boxFinset 4 n}}
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n))
      (restrictCurrent (ivBallEdge n u r₂) m) u v)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂) :
    ∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivShellEdge n u r₁ r₂) m) v a := by
  have hu0 : supDist u.1 u.1 ≤ r₁ := by rw [supDist_eq_zero_iff.2 rfl]; exact Nat.zero_le _
  exact exists_innerHit (graphS 4 (boxFinset 4 n)) (fun a => supDist u.1 a.1)
    (fun a b h => ⟨supDist_le_of_adj h u.1, supDist_le_of_adj h.symm u.1⟩) m hu0
    (CurrentConnected.symm _ hconn) h₁ h₂

/-- **Exterior connection reaches the outer sphere:** if `v ↔ x` outside the ball
`{‖· - u‖_∞ < r₁}`, `‖x - u‖_∞ ≥ r₂ - 1` and `r₁ ≤ ‖v - u‖_∞ < r₂`, then `v` reaches the sphere
`r₂ - 1` inside the shell `[r₁, r₂)`. -/
theorem ivShell_outer_of_ext {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {v x : {v // v ∈ boxFinset 4 n}}
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n))
      (restrictCurrent (ivExtEdge n u r₁) m) v x)
    (hx : r₂ ≤ supDist u.1 x.1 + 1)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂) :
    ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivShellEdge n u r₁ r₂) m) v b :=
  exists_outerHit (graphS 4 (boxFinset 4 n)) (fun a => supDist u.1 a.1)
    (fun _ _ h => ⟨supDist_le_of_adj h u.1, supDist_le_of_adj h.symm u.1⟩) m hx hconn h₁ h₂

/-- **One-sided splits (P35-C15b, Part B):** if `u ↔ v`, `v` is in the shell `[r₁, r₂)` and
one-sided, and `‖x₁ - u‖_∞ ≥ r₂ - 1`, then either `u ↔ v` but not inside the ball
`{‖· - u‖_∞ < r₂}`, or `u ↔ v` but `v` is not joined to `x₁` outside the ball
`{‖· - u‖_∞ < r₁}`. -/
theorem ivShellOneSided_split {n : ℕ} (u x₁ : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {v : {v // v ∈ boxFinset 4 n}}
    (hconn : CurrentConnected (graphS 4 (boxFinset 4 n)) m u v)
    (hos : ivShellOneSided n u r₁ r₂ m v)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂)
    (hx : r₂ ≤ supDist u.1 x₁.1 + 1) :
    (CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
        ¬ CurrentConnected (graphS 4 (boxFinset 4 n))
          (restrictCurrent (ivBallEdge n u r₂) m) u v) ∨
      (CurrentConnected (graphS 4 (boxFinset 4 n)) m u v ∧
        ¬ CurrentConnected (graphS 4 (boxFinset 4 n))
          (restrictCurrent (ivExtEdge n u r₁) m) v x₁) := by
  rcases hos with ⟨_, hout⟩ | ⟨_, hin⟩
  · exact Or.inr ⟨hconn, fun h => hout (ivShell_outer_of_ext u m h hx h₁ h₂)⟩
  · exact Or.inl ⟨hconn, fun h => hin (ivShell_inner_of_ball u m h h₁ h₂)⟩

end BoxWalk

/-! ## Part C: subgraph two-point differences -/

section Ghost

open FieldGhostDict

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The field `K` at the single site `z`. -/
noncomputable def pointField (z : V) (K : ℝ) : V → ℝ := fun x => if x = z then K else 0

omit [Fintype V] in
lemma spin_eq_one_or_neg_one {W : Type*} (s : ConfigSpace W) (x : W) :
    spin s x = 1 ∨ spin s x = -1 := by
  unfold spin
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
@[simp] lemma spin_rec_some (b : Bool) (τ : V → Bool) (x : V) :
    spin (fun a => Option.rec b τ a : Option V → Bool) (some x) = spin τ x := rfl

/-- `exp(c σ) = cosh c + σ sinh c` for `σ = ±1`. -/
lemma exp_mul_pm (c σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    Real.exp (c * σ) = Real.cosh c + σ * Real.sinh c := by
  rcases hσ with rfl | rfl
  · rw [mul_one, one_mul, Real.cosh_add_sinh]
  · rw [mul_neg_one, neg_one_mul, ← sub_eq_add_neg, Real.cosh_sub_sinh]

/-- The ghost Boltzmann weight for a field at `z` alone: the original weight times
`exp(βK σ_ghost σ_z)`. -/
lemma ghost_boltzmann_point (β : ℝ) (J : Sym2 V → ℝ) (z : V) (K : ℝ)
    (s : ConfigSpace (Option V)) :
    boltzmannJ (withGhost G) β (vertexGhostCoupling J (pointField z K)) s =
      boltzmannJ G β J (fun x => s (some x)) *
        Real.exp (β * K * (spin s none * spin s (some z))) := by
  unfold boltzmannJ
  rw [vertexGhost_bondSum, ← Real.exp_add]
  congr 1
  have hb : (∑ e ∈ G.edgeFinset, J e * bond s (Sym2.map some e)) =
      ∑ e ∈ G.edgeFinset, J e * bond (fun x ↦ s (some x)) e :=
    Finset.sum_congr rfl (fun e _ ↦ by rw [bond_map_some])
  have hf : (∑ x : V, pointField z K x * spin s (some x)) = K * spin s (some z) := by
    unfold pointField
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hb, hf]
  ring

/-- `∑_s σ_ghost^k ...` split: the ghost partition function is `2 cosh(βK) Z`. -/
lemma ghost_partition_point (β : ℝ) (J : Sym2 V → ℝ) (z : V) (K : ℝ) :
    partitionJ (withGhost G) β (vertexGhostCoupling J (pointField z K)) =
      2 * Real.cosh (β * K) * partitionJ G β J := by
  unfold partitionJ
  rw [sum_option_config, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [ghost_boltzmann_point, ghost_boltzmann_point]
  simp only [split_ghost_spin, spin_rec_some]
  have hz := spin_eq_one_or_neg_one τ z
  rw [exp_mul_pm _ _ (by rcases hz with h | h <;> simp [spinB, h]),
    exp_mul_pm _ _ (by rcases hz with h | h <;> simp [spinB, h])]
  simp only [spinB, ite_true, Bool.false_eq_true, ite_false]
  ring

/-- **The pendant ghost:** with the ghost joined to `z` alone with coupling `K`,
`⟨σ_aσ_ghost⟩ = tanh(βK) ⟨σ_aσ_z⟩`. -/
theorem ghost_twoPoint_pendant (β : ℝ) (J : Sym2 V → ℝ) (z : V) (K : ℝ) (a : V) :
    twoPointJ (withGhost G) β (vertexGhostCoupling J (pointField z K)) (some a) none =
      Real.tanh (β * K) * twoPointJ G β J a z := by
  unfold twoPointJ expectationJ
  rw [ghost_partition_point]
  have hsrc : sourcePair (some a) (none : Option V) = {some a, none} :=
    sourcePair_eq_pair (by simp)
  rw [hsrc]
  have hnum : (∑ s : ConfigSpace (Option V), spinProd {some a, none} s *
      boltzmannJ (withGhost G) β (vertexGhostCoupling J (pointField z K)) s) =
      2 * Real.sinh (β * K) *
        ∑ τ : ConfigSpace V, spinProd (sourcePair a z) τ * boltzmannJ G β J τ := by
    rw [sum_option_config, Fintype.sum_bool, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [ghost_boltzmann_point, ghost_boltzmann_point]
    simp only [split_ghost_spin, spin_rec_some]
    have hp : ∀ b : Bool, spinProd {some a, none} (fun x => Option.rec b τ x : Option V → Bool) =
        spin τ a * spinB b := by
      intro b
      unfold spinProd
      rw [Finset.prod_pair (by simp)]
      rfl
    rw [hp, hp]
    have hsq : spinProd (sourcePair a z) τ = spin τ a * spin τ z := by
      by_cases haz : a = z
      · subst haz
        rw [sourcePair_self]
        unfold spinProd
        rcases spin_eq_one_or_neg_one τ a with h | h <;> rw [h] <;> simp
      · rw [sourcePair_eq_pair haz]
        unfold spinProd
        rw [Finset.prod_pair haz]
    rw [hsq]
    have hz := spin_eq_one_or_neg_one τ z
    rw [exp_mul_pm _ _ (by rcases hz with h | h <;> simp [spinB, h]),
      exp_mul_pm _ _ (by rcases hz with h | h <;> simp [spinB, h])]
    simp only [spinB, ite_true, Bool.false_eq_true, ite_false]
    have he : (boltzmannJ G β J fun x => τ x) = boltzmannJ G β J τ := rfl
    rw [he]
    ring
  rw [hnum, Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (β * K) ≠ 0 := (Real.cosh_pos _).ne'
  have hZ : partitionJ G β J ≠ 0 := (partitionJ_pos G β J).ne'
  field_simp

/-- The sum over the complement of `S.map some` in `Option V`: the ghost plus the complement
of `S`. -/
lemma sum_compl_map_some (S : Finset V) (h : Option V → ℝ) :
    ∑ y ∈ (Finset.univ \ S.map someEmb), h y = h none + ∑ y ∈ (Finset.univ \ S), h (some y) := by
  have e : (Finset.univ \ S.map someEmb) = insert none ((Finset.univ \ S).map someEmb) := by
    ext y
    cases y <;> simp
  rw [e, Finset.sum_insert (by simp), Finset.sum_map]
  rfl

/-- **Simon–Lieb for a target inside `S` (any finite graph, P35-C15b, Part C):** for `β > 0`,
`J ≥ 0` and `o, z ∈ S`,
`⟨σ_oσ_z⟩ - ⟨σ_oσ_z⟩_{J|S} ≤ Σ_{x ∈ S, y ∉ S} tanh(βJ_{xy}) ⟨σ_oσ_x⟩_{J|S} ⟨σ_yσ_z⟩`. -/
theorem twoPointJ_sub_couplingIn_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 < β) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset V) (o z : V) (ho : o ∈ S) (hz : z ∈ S) :
    twoPointJ G β J o z - twoPointJ G β (couplingIn J S) o z ≤
      ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S),
        Real.tanh (β * J s(x, y)) * twoPointJ G β (couplingIn J S) o x *
          twoPointJ G β J y z := by
  classical
  have hghost : ∀ e : Sym2 (Option V), 0 ≤ vertexGhostCoupling J (pointField z 1) e := by
    intro e
    induction e using Sym2.inductionOn with
    | _ a' b' =>
        cases a' <;> cases b' <;> simp [vertexGhostCoupling, pointField, hJ] <;>
          split_ifs <;> norm_num
  have hsim := twoPointJ_simon_finite (withGhost G) β
    (vertexGhostCoupling J (pointField z 1)) hβ.le hghost (S.map someEmb)
    (some o) none (by simp [ho]) (by simp [someEmb])
  rw [ghost_twoPoint_pendant, Finset.sum_map] at hsim
  simp_rw [sum_compl_map_some] at hsim
  simp only [someEmb_apply, twoPointJ_couplingIn_vertexGhost_map_some, twoPointJ_self,
    vertexGhostCoupling_some_none, vertexGhostCoupling_some_some, ghost_twoPoint_pendant,
    mul_one] at hsim
  have ht : 0 < Real.tanh (β * 1) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hfield : ∑ x ∈ S, Real.tanh (β * pointField z 1 x) *
      twoPointJ G β (couplingIn J S) o x =
      Real.tanh (β * 1) * twoPointJ G β (couplingIn J S) o z := by
    unfold pointField
    rw [Finset.sum_eq_single z (fun x _ hx => by simp [hx]) (fun h => absurd hz h)]
    simp
  rw [Finset.sum_add_distrib, hfield] at hsim
  simp only [mul_one] at hsim ht
  have hrhs : (∑ x ∈ S, ∑ y ∈ (Finset.univ \ S), Real.tanh (β * J s(x, y)) *
      twoPointJ G β (couplingIn J S) o x * (Real.tanh β * twoPointJ G β J y z)) =
      Real.tanh β * ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S),
        Real.tanh (β * J s(x, y)) * twoPointJ G β (couplingIn J S) o x * twoPointJ G β J y z := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hrhs] at hsim
  have key : Real.tanh β * (twoPointJ G β J o z - twoPointJ G β (couplingIn J S) o z) ≤
      Real.tanh β * ∑ x ∈ S, ∑ y ∈ (Finset.univ \ S),
        Real.tanh (β * J s(x, y)) * twoPointJ G β (couplingIn J S) o x *
          twoPointJ G β J y z := by
    linarith
  exact le_of_mul_le_mul_left key ht

/-- **GKS lower bound:** `⟨σ_oσ_z⟩_{J|S} ≤ ⟨σ_oσ_z⟩` for `β, J ≥ 0`. -/
lemma twoPointJ_couplingIn_le (β : ℝ) (J : Sym2 V → ℝ) (hβ : 0 ≤ β) (hJ : ∀ e, 0 ≤ J e)
    (S : Finset V) (o z : V) :
    twoPointJ G β (couplingIn J S) o z ≤ twoPointJ G β J o z :=
  expectationJ_couplingIn_le G β J hβ hJ S _

end Ghost

/-! ### The box forms -/

section BoxDifference

/-- The ball `{v ∈ B_n : ‖v - u‖_∞ < r}`. -/
noncomputable def ivBallSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun v => supDist u.1 v.1 < r

/-- The outside of the ball, `{v ∈ B_n : ‖v - u‖_∞ ≥ r}`. -/
noncomputable def ivOutSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun v => r ≤ supDist u.1 v.1

/-- **Removing the outside of a ball (P35-C15b, Part C, inner form):** at `β_c(4)` on `B_n`,
for `v` in the ball `{‖· - u‖_∞ < r₂}`,
`0 ≤ G(u,v) - G_{B(u,r₂)}(u,v) ≤ Σ_{x ∈ B(u,r₂), y ∉ B(u,r₂)} tanh(β J_{xy}) G_{B(u,r₂)}(u,x)
G(y,v)`. -/
theorem box_twoPoint_sub_ball_le (n : ℕ) (u v : {v // v ∈ boxFinset 4 n}) {r₂ : ℕ}
    (hr : 0 < r₂) (hv : supDist u.1 v.1 < r₂) :
    0 ≤ twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v -
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ∧
      twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u v -
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ≤
      ∑ x ∈ ivBallSet n u r₂, ∑ y ∈ (Finset.univ \ ivBallSet n u r₂),
        Real.tanh (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(x, y)) *
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u x *
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) y v := by
  have hJ : ∀ e, 0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e :=
    unitEdgeCoupling_nonneg _
  have hu : u ∈ ivBallSet n u r₂ := by
    simp [ivBallSet, supDist_eq_zero_iff.2 rfl, hr]
  have hv' : v ∈ ivBallSet n u r₂ := by simp [ivBallSet, hv]
  refine ⟨sub_nonneg.2 (twoPointJ_couplingIn_le _ _ _ betaC_four_pos.le hJ _ _ _), ?_⟩
  exact twoPointJ_sub_couplingIn_le _ _ _ betaC_four_pos hJ _ _ _ hu hv'

/-- **Removing a ball (P35-C15b, Part C, outer form):** at `β_c(4)` on `B_n`, for `v, x₁` outside
the ball `{‖· - u‖_∞ < r₁}`, with `S = B_n \ B(u, r₁)`,
`0 ≤ G(v,x₁) - G_S(v,x₁) ≤ Σ_{a ∈ S, y ∈ B(u,r₁)} tanh(β J_{ay}) G_S(v,a) G(y,x₁)`. -/
theorem box_twoPoint_sub_outside_le (n : ℕ) (u v x₁ : {v // v ∈ boxFinset 4 n}) {r₁ : ℕ}
    (hv : r₁ ≤ supDist u.1 v.1) (hx : r₁ ≤ supDist u.1 x₁.1) :
    0 ≤ twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v x₁ -
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x₁ ∧
      twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) v x₁ -
        twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x₁ ≤
      ∑ a ∈ ivOutSet n u r₁, ∑ y ∈ (Finset.univ \ ivOutSet n u r₁),
        Real.tanh (Ising.betaC 4 * unitEdgeCoupling (graphS 4 (boxFinset 4 n)) s(a, y)) *
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v a *
          twoPointJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) y x₁ := by
  have hJ : ∀ e, 0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e :=
    unitEdgeCoupling_nonneg _
  have hv' : v ∈ ivOutSet n u r₁ := by simp [ivOutSet, hv]
  have hx' : x₁ ∈ ivOutSet n u r₁ := by simp [ivOutSet, hx]
  refine ⟨sub_nonneg.2 (twoPointJ_couplingIn_le _ _ _ betaC_four_pos.le hJ _ _ _), ?_⟩
  exact twoPointJ_sub_couplingIn_le _ _ _ betaC_four_pos hJ _ _ _ hv' hx'

end BoxDifference

end Triviality
end Ising
end StatMech
