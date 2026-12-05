/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveTwoCoreHeadline
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover

/-!
# Closing the two-core headline (P35-C20a), PARTIAL

Wave 32 packet, base #157 + #158 merged. `G = freePhysTwoPoint 4 β_c(4)`.

## What is proved (0 new Props)

**(c) The one-sided window Prop of #157 from two-source merge pieces.** #157's
`InfVol4AdShellOneSided5` (`θ → 0`) asks that, under the re-rooted weight, some window vertex `v`
joined to `u` has a one-sided cluster in the shell `[rlo, rhi)`.

* `twoCross_of_oneSided` (deterministic, any `k`): for `r₁ + 2 ≤ w ≤ wh`, `wh + 2 ≤ r₂`,
  `v` at height in `[w, wh)` joined to `u`, `x` at height `≥ r₂` joined to `u`, a one-sided
  shell cluster of `v` gives two disjoint buffer crossings of `[r₁ + 2, w)` (inner-only case: the
  exterior clusters of `v` and of `x` are disjoint) or of `[wh + 1, r₂ - 1)` (outer-only case:
  the ball clusters of `v` and of `u` are disjoint). Both crossing lemmas are needed, one per
  case.
* `ivPairW2_twoCross_le_of_pieces2`: #158's two-source pieces `InfVol4BallMergePieces2` on monotone
  sub-radii `r_0 ≤ … ≤ r_M` give `Z^{x₁u, x₂u}[2 crossings of [r_0, r_M)] ≤ mergeErr · Z₁ Z₂`,
  `mergeErr = (1 - c₁)^M + Σ_i (c₁ δ_i + ε₁_i + ε₂_i)`. It is #142/#145/#152's one-source chain
  with the pair weight `pairW A B` (`condHitDeficit_crossing_le2`,
  `ivSubMergeD_condHitDeficit_le2`, `ivBallMerge_of_pieces2`).
* `wInt_ivRW_left_le`, `wInt_ivRW_right_le`: switching. Under `ivRW` the event `OS(n₁ + n₁') ∧
  x₁ ↔ u` is a sum event; after switching its sources are `(x₂u, x₁u)` and it factors off the
  second pair.
* `wInt_ivRW_oneSided_le`: `Z_u[OS₁ ∨ OS₂] ≤ 2 (εI + εO) Z_u[1]` per `u`.
* `shellOneSidedOn_of_pieces2`: the summed Prop on any radii (`InfVol4ShellOneSidedOn`).
* `infVol4AdShellOneSided5_of_pieces2`: #157's Prop itself, on #157's tower and
  `GoodHarnack4Box` points, from `InfVol4BallMergePieces2` on inner sub-radii in
  `[rlo + 2, wlo]` and outer sub-radii in `[whi + 1, rhi - 1]`.

## Planner claim checked

"#158 supplies #157's missing inputs" is **not** true as stated. `ivOffClusterCrossing_le` is a
single-current (`Z^{xu}`) bound, while #157's off-cluster count `D_l` lives on the double current
`n_l + n_l'`; and #158's two-source pieces are buffer pieces, which have to be instantiated on
shell sub-annuli (done here, part (c)). On #157's tower `wlo = rlo²` and `rhi = whi⁴`: the inner
window has no room for a fourth-power sub-annulus and the outer window for exactly one, while
#158's off-cluster bound (`offClusterK_pow4_le`) needs fourth-power steps. So `θ → 0` needs the
new tower (a), which is not built here.

## Not done (PARTIAL)

* (a) the 3-buffer tower `adTower2` and its scale facts: NOT ATTACKED.
* (b) discharge of `InfVol4AdOffClusterUpper5` by pair cluster conditioning: NOT ATTACKED.
* (d) the master theorem on Core 2 + Core 3 only: NOT ATTACKED.

Also in this PR: one-line merge fix in #158's file (`supDist_le_of_adj` was renamed
`supDist_le_of_adj_nb` on #157's base).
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

/-! ## A. Levels along walks (any finite graph) -/

section Levels

variable {V : Type*}
variable (G : SimpleGraph V)

open Classical in
/-- A step of the restricted current is a `P`-edge carrying current. -/
lemma restrictCurrent_pos {P : Sym2 V → Prop} {m : Current V} {e : Sym2 V}
    (h : 1 ≤ restrictCurrent P m e) : P e ∧ 1 ≤ m e := by
  unfold restrictCurrent at h
  split_ifs at h with hP
  · exact ⟨hP, h⟩
  · exact absurd h (by norm_num)

open Classical in
/-- Restricting to a larger edge set along the edges of `G` keeps connections. -/
lemma conn_restrict_mono_adj {E E' : Sym2 V → Prop} (m : Current V)
    (h : ∀ a b, G.Adj a b → E s(a, b) → E' s(a, b)) {v w : V}
    (hc : CurrentConnected G (restrictCurrent E m) v w) :
    CurrentConnected G (restrictCurrent E' m) v w := by
  refine SimpleGraph.Reachable.mono (fun a b (hab : G.Adj a b ∧ 1 ≤ restrictCurrent E m s(a, b)) =>
    (⟨hab.1, ?_⟩ : G.Adj a b ∧ 1 ≤ restrictCurrent E' m s(a, b))) hc
  obtain ⟨hE, hm⟩ := restrictCurrent_pos (h := hab.2)
  unfold restrictCurrent
  rw [ite_eq_left_iff.2 fun h' => absurd (h a b hab.1 hE) h']
  exact hm

open Classical in
/-- The trivial restriction. -/
lemma restrictCurrent_true (m : Current V) : restrictCurrent (fun _ => True) m = m := by
  funext e
  simp [restrictCurrent]

open Classical in
/-- A buffer connection is a connection of the restricted current. -/
lemma bufConn_iff_restrict [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (Pin Pext : Sym2 V → Prop) [DecidablePred Pin] [DecidablePred Pext]
    (k : ↥G.edgeFinset → ℕ) (x y : V) :
    bufConn G Pin Pext k x y ↔
      CurrentConnected G (restrictCurrent (fun e => ¬ Pin e ∧ ¬ Pext e) (ofEdgeFun G k)) x y := by
  have : ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) k) =
      restrictCurrent (fun e => ¬ Pin e ∧ ¬ Pext e) (ofEdgeFun G k) := by
    funext e
    unfold ofEdgeFun restrictCur restrictCurrent
    split_ifs <;> simp_all
  unfold bufConn
  rw [this]

/-- The first step of a nontrivial connection. -/
lemma exists_adj_of_reach {H : SimpleGraph V} (hH : ∀ a b, H.Adj a b → G.Adj a b) {a b : V}
    (hab : H.Reachable a b) (hne : a ≠ b) : ∃ c, G.Adj a c ∧ H.Reachable c b := by
  obtain ⟨p⟩ := hab
  cases p with
  | nil => exact absurd rfl hne
  | cons h q => exact ⟨_, hH _ _ h, ⟨q⟩⟩

/-- The first step of a nontrivial current connection. -/
lemma exists_adj_of_conn {m : Current V} {a b : V} (hab : CurrentConnected G m a b)
    (hne : a ≠ b) : ∃ c, G.Adj a c ∧ CurrentConnected G m c b :=
  exists_adj_of_reach G (H := currentSubgraph G m) (fun _ _ h => h.1) hab hne

open Classical in
/-- **Up to the top level.** Let `f` change by at most `1` along edges, and let every `P`-edge
lie at height `≥ lo`. If `v` (height in `[lo, hi)`) is joined by `m|_P` to a vertex of height
`≥ hi - 1`, then `v` is joined in the shell `[lo, hi)` to a vertex of height `hi - 1`. -/
theorem reach_top_level (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    (P : Sym2 V → Prop) (m : Current V) {lo hi : ℕ} (hP : ∀ e, P e → ∀ x ∈ e, lo ≤ f x)
    {v z : V} (hvz : CurrentConnected G (restrictCurrent P m) v z)
    (hlo : lo ≤ f v) (hhi : f v < hi) (hz : hi ≤ f z + 1) :
    ∃ b, f b + 1 = hi ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v b := by
  obtain ⟨p⟩ := hvz
  revert hlo hhi
  induction p with
  | nil => exact fun _ hhi => ⟨_, by omega, CurrentConnected.refl _ _ _⟩
  | @cons a a' z h q ih =>
    intro hlo hhi
    by_cases ha : f a + 1 = hi
    · exact ⟨a, ha, CurrentConnected.refl _ _ _⟩
    · obtain ⟨hPe, hm⟩ := restrictCurrent_pos (h := h.2)
      have h1 := (hf a a' h.1).1
      have h2 := hP _ hPe a' (Sym2.mem_mk_right a a')
      obtain ⟨b, hb, hc⟩ := ih hz h2 (by omega)
      refine ⟨b, hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨h.1, ?_⟩) hc⟩
      unfold restrictCurrent
      rw [ite_eq_left]
      · exact hm
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ⟨hlo, hhi⟩
        · exact ⟨h2, by omega⟩

open Classical in
/-- **Down to the bottom level.** As `reach_top_level`, with every `P`-edge at height `< hi`
and the target at height `≤ lo`: `v` is joined in the shell `[lo, hi)` to a vertex of height
`lo`. -/
theorem reach_bot_level (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    (P : Sym2 V → Prop) (m : Current V) {lo hi : ℕ} (hP : ∀ e, P e → ∀ x ∈ e, f x < hi)
    {v z : V} (hvz : CurrentConnected G (restrictCurrent P m) v z)
    (hlo : lo ≤ f v) (hhi : f v < hi) (hz : f z ≤ lo) :
    ∃ a, f a = lo ∧
      CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x ∧ f x < hi) m) v a := by
  obtain ⟨p⟩ := hvz
  revert hlo hhi
  induction p with
  | nil => exact fun hlo _ => ⟨_, by omega, CurrentConnected.refl _ _ _⟩
  | @cons a a' z h q ih =>
    intro hlo hhi
    by_cases ha : f a = lo
    · exact ⟨a, ha, CurrentConnected.refl _ _ _⟩
    · obtain ⟨hPe, hm⟩ := restrictCurrent_pos (h := h.2)
      have h1 := (hf a a' h.1).2
      have h2 := hP _ hPe a' (Sym2.mem_mk_right a a')
      obtain ⟨b, hb, hc⟩ := ih hz (by omega) h2
      refine ⟨b, hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨h.1, ?_⟩) hc⟩
      unfold restrictCurrent
      rw [ite_eq_left]
      · exact hm
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact ⟨hlo, hhi⟩
        · exact ⟨by omega, h2⟩

open Classical in
/-- **Down to a level, no upper bound.** If `v` (height `≥ lo`) is joined by `m` to a vertex of
height `≤ lo`, then `v` is joined, through edges with both ends at height `≥ lo`, to a vertex of
height `lo`. -/
theorem reach_bot_level_ext (f : V → ℕ) (hf : ∀ a b, G.Adj a b → f b ≤ f a + 1 ∧ f a ≤ f b + 1)
    (m : Current V) {lo : ℕ} {v z : V} (hvz : CurrentConnected G m v z) (hlo : lo ≤ f v)
    (hz : f z ≤ lo) :
    ∃ a, f a = lo ∧ CurrentConnected G (restrictCurrent (fun e => ∀ x ∈ e, lo ≤ f x) m) v a := by
  obtain ⟨p⟩ := hvz
  revert hlo
  induction p with
  | nil => exact fun hlo => ⟨_, by omega, CurrentConnected.refl _ _ _⟩
  | @cons a a' z h q ih =>
    intro hlo
    by_cases ha : f a = lo
    · exact ⟨a, ha, CurrentConnected.refl _ _ _⟩
    · have h1 := (hf a a' h.1).2
      obtain ⟨b, hb, hc⟩ := ih hz (by omega)
      refine ⟨b, hb, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ⟨h.1, ?_⟩) hc⟩
      unfold restrictCurrent
      rw [ite_eq_left]
      · exact h.2
      · intro x hx
        rcases Sym2.mem_iff.1 hx with rfl | rfl
        · exact hlo
        · omega

end Levels

/-! ## B. One-sided shell clusters force two disjoint crossings (deterministic, box) -/

section OneSided

variable {n : ℕ}

local notation "Gn" => graphS 4 (boxFinset 4 n)

/-- The height `‖a - u‖_∞` changes by at most `1` along edges. -/
lemma supDist_lip (u : {v // v ∈ boxFinset 4 n}) :
    ∀ a b : {v // v ∈ boxFinset 4 n}, (graphS 4 (boxFinset 4 n)).Adj a b →
      supDist u.1 b.1 ≤ supDist u.1 a.1 + 1 ∧ supDist u.1 a.1 ≤ supDist u.1 b.1 + 1 :=
  fun _ _ h => ⟨supDist_le_of_adj h u.1, supDist_le_of_adj h.symm u.1⟩

lemma supDist_self_zero (u : {v // v ∈ boxFinset 4 n}) : supDist u.1 u.1 = 0 :=
  supDist_eq_zero_iff.2 rfl

/-- Along an edge, an end at height `≥ r + 2` puts both ends at height `≥ r`. -/
lemma outer_of_not_inner_adj (u : {v // v ∈ boxFinset 4 n}) {r : ℕ}
    {a b : {v // v ∈ boxFinset 4 n}} (hab : (graphS 4 (boxFinset 4 n)).Adj a b)
    (h : ¬ ivInnerEdge n u (r + 2) s(a, b)) : ivOuterEdge n u r s(a, b) := by
  have hl := supDist_lip u a b hab
  unfold ivInnerEdge at h
  push Not at h
  obtain ⟨y, hy, hy2⟩ := h
  intro z hz
  rcases Sym2.mem_iff.1 hy with rfl | rfl <;> rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega

open Classical in
/-- **A crossing of `[r₁ + 2, w)` from a far point, outside `B(u, r₁)`.** If `y` is at height
`≥ w ≥ r₁ + 2` and `y ↔ u` in `k`, some buffer crossing `c → d` of the annulus
(`Pin = B(u, r₁ + 2)`, `Pext` the edges leaving `B(u, w)`) starts at a `c` joined to `y` through
edges with both ends at height `≥ r₁`. -/
theorem exists_crossing_ext (u : {v // v ∈ boxFinset 4 n}) {r₁ w : ℕ} (hw : r₁ + 2 ≤ w)
    (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) {y : {v // v ∈ boxFinset 4 n}}
    (hy : w ≤ supDist u.1 y.1)
    (hyu : CurrentConnected (graphS 4 (boxFinset 4 n))
      (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) y u) :
    ∃ c d, OnEdges (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2)) c ∧
      OnEdges (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u w e) d ∧
      bufConn (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2))
        (fun e => ¬ ivInnerEdge n u w e) k c d ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivOuterEdge n u r₁) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) y c := by
  set G := graphS 4 (boxFinset 4 n)
  set f : {v // v ∈ boxFinset 4 n} → ℕ := fun a => supDist u.1 a.1
  have hf := supDist_lip u
  obtain ⟨a, ha, hya⟩ := reach_bot_level_ext G f hf _ hyu (lo := r₁) (by simp only [f]; omega)
    (by simp only [f, supDist_self_zero]; omega)
  set Pin0 : Sym2 {v // v ∈ boxFinset 4 n} → Prop :=
    fun e => ¬ ivOuterEdge n u r₁ e ∧ ivInnerEdge n u (r₁ + 2) e
  set Pext0 : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun _ => False
  have hE : ∀ c d, CurrentConnected G (restrictCurrent (ivOuterEdge n u r₁) (ofEdgeFun G k)) c d →
      bufConn G Pin0 Pext0 k c d := fun c d h =>
    (bufConn_iff_restrict G Pin0 Pext0 k c d).2
      (conn_restrict_mono_adj G _ (fun _ _ _ he => ⟨fun h => h.1 he, not_false⟩) h)
  have hE' : ∀ c d, bufConn G Pin0 Pext0 k c d →
      CurrentConnected G (restrictCurrent (ivOuterEdge n u r₁) (ofEdgeFun G k)) c d := by
    intro c d h
    refine conn_restrict_mono_adj G _ (fun a b hab he => ?_)
      ((bufConn_iff_restrict G Pin0 Pext0 k c d).1 h)
    by_cases ho : ivOuterEdge n u r₁ s(a, b)
    · exact ho
    · have : ¬ ivInnerEdge n u (r₁ + 2) s(a, b) := fun hi => he.1 ⟨ho, hi⟩
      exact outer_of_not_inner_adj u hab this
  have hya' : CurrentConnected G (restrictCurrent (ivOuterEdge n u r₁) (ofEdgeFun G k)) y a := hya
  obtain ⟨p⟩ := hE a y (SimpleGraph.Reachable.symm hya')
  have hne : y ≠ a := fun h => by rw [h] at hy; simp only [f] at ha; omega
  obtain ⟨c₀, hc₀, -⟩ := exists_adj_of_conn G hya' hne
  have hb : OnEdges G (fun e => ¬ ivInnerEdge n u w e) y :=
    ⟨s(y, c₀), G.mem_edgeFinset.2 hc₀, fun h => by have := h y (Sym2.mem_mk_left _ _); omega,
      Sym2.mem_mk_left _ _⟩
  obtain ⟨c₁, hc₁, -⟩ := exists_adj_of_conn G (SimpleGraph.Reachable.symm hya') (Ne.symm hne)
  have hl := (hf a c₁ hc₁).1
  have hc : OnEdges G (ivInnerEdge n u (r₁ + 2)) a :=
    ⟨s(a, c₁), G.mem_edgeFinset.2 hc₁, fun z hz => by
      rcases Sym2.mem_iff.1 hz with rfl | rfl
      · simp only [f] at ha; omega
      · simp only [f] at ha hl; omega, Sym2.mem_mk_left _ _⟩
  obtain ⟨c', d, h1, h2, h3, h4⟩ := exists_subCrossing G (Pin := Pin0) (Pext := Pext0)
    (fun _ he => he.2) (fun _ he => he.elim) k p hb a hc (SimpleGraph.Reachable.refl _)
  exact ⟨c', d, h1, h2, h3, SimpleGraph.Reachable.trans hya' (hE' a c' h4)⟩

open Classical in
/-- **A crossing of `[wh + 1, r₂ - 1)` inside the ball `B(u, r₂)`.** If `y` (height `< wh`) is
joined inside `B(u, r₂)` to a vertex `b` of height `r₂ - 1`, some buffer crossing `c → d`
starts at a `c` joined to `y` inside `B(u, r₂)`. -/
theorem exists_crossing_ball (u : {v // v ∈ boxFinset 4 n}) {wh r₂ : ℕ} (hr : wh + 2 ≤ r₂)
    (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) {y b : {v // v ∈ boxFinset 4 n}}
    (hy : supDist u.1 y.1 < wh) (hb : supDist u.1 b.1 + 1 = r₂)
    (hyb : CurrentConnected (graphS 4 (boxFinset 4 n))
      (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) y b) :
    ∃ c d, OnEdges (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1)) c ∧
      OnEdges (graphS 4 (boxFinset 4 n)) (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) d ∧
      bufConn (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) k c d ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) y c := by
  set G := graphS 4 (boxFinset 4 n)
  have hf := supDist_lip u
  set Pin0 : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun _ => False
  set Pext0 : Sym2 {v // v ∈ boxFinset 4 n} → Prop := fun e => ¬ ivInnerEdge n u r₂ e
  have hE : ∀ c d, CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) c d →
      bufConn G Pin0 Pext0 k c d := fun c d h =>
    (bufConn_iff_restrict G Pin0 Pext0 k c d).2
      (conn_restrict_mono_adj G _ (fun _ _ _ he => ⟨not_false, fun h => h he⟩) h)
  have hE' : ∀ c d, bufConn G Pin0 Pext0 k c d →
      CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) c d :=
    fun c d h => conn_restrict_mono_adj G _ (fun _ _ _ he => not_not.1 he.2)
      ((bufConn_iff_restrict G Pin0 Pext0 k c d).1 h)
  obtain ⟨p⟩ := hE y b hyb
  have hne : y ≠ b := fun h => by rw [h] at hy; omega
  obtain ⟨c₀, hc₀, -⟩ := exists_adj_of_conn G (SimpleGraph.Reachable.symm hyb) (Ne.symm hne)
  have hbd : OnEdges G (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) b :=
    ⟨s(b, c₀), G.mem_edgeFinset.2 hc₀, fun h => by have := h b (Sym2.mem_mk_left _ _); omega,
      Sym2.mem_mk_left _ _⟩
  obtain ⟨c₁, hc₁, -⟩ := exists_adj_of_conn G hyb hne
  have hl := (hf y c₁ hc₁).1
  have hc : OnEdges G (ivInnerEdge n u (wh + 1)) y :=
    ⟨s(y, c₁), G.mem_edgeFinset.2 hc₁, fun z hz => by
      rcases Sym2.mem_iff.1 hz with rfl | rfl <;> omega, Sym2.mem_mk_left _ _⟩
  obtain ⟨c', d, h1, h2, h3, h4⟩ := exists_subCrossing G (Pin := Pin0) (Pext := Pext0)
    (Pin' := ivInnerEdge n u (wh + 1)) (Pext' := fun e => ¬ ivInnerEdge n u (r₂ - 1) e)
    (fun _ he => he.elim) (fun _ he hi => he fun z hz => by have := hi z hz; omega) k p hbd y hc
    (SimpleGraph.Reachable.refl _)
  exact ⟨c', d, h1, h2, h3, hE' y c' h4⟩

open Classical in
/-- **Inner-only case (0 Props).** If `v` (height in `[w, r₂)`, `w ≥ r₁ + 2`) and `x` (height
`≥ r₂`) are joined to `u` in `k`, and the shell cluster of `v` in `[r₁, r₂)` does not reach the
outer sphere, then `k` has two disjoint buffer crossings of `[r₁ + 2, w)`. -/
theorem twoCross_inner_of_oneSided (u : {v // v ∈ boxFinset 4 n}) {r₁ w r₂ : ℕ}
    (hw : r₁ + 2 ≤ w) (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)
    {v x : {v // v ∈ boxFinset 4 n}} (hv : w ≤ supDist u.1 v.1) (hv' : supDist u.1 v.1 < r₂)
    (hvu : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) v u)
    (hx : r₂ ≤ supDist u.1 x.1)
    (hxu : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) x u)
    (hno : ¬ ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivShellEdge n u r₁ r₂) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) v b) :
    TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2))
      (fun e => ¬ ivInnerEdge n u w e) k := by
  set G := graphS 4 (boxFinset 4 n)
  obtain ⟨c₁, d₁, hc₁, hd₁, h₁, hv₁⟩ := exists_crossing_ext u hw k hv hvu
  obtain ⟨c₂, d₂, hc₂, hd₂, h₂, hx₂⟩ := exists_crossing_ext u hw k
    (show w ≤ supDist u.1 x.1 by omega) hxu
  refine ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, h₁, h₂, fun h12 => hno ?_⟩
  have h12' : CurrentConnected G (restrictCurrent (ivOuterEdge n u r₁) (ofEdgeFun G k)) c₁ c₂ :=
    conn_restrict_mono_adj G _ (fun a b hab he => outer_of_not_inner_adj u hab he.1)
      ((bufConn_iff_restrict G _ _ k c₁ c₂).1 h12)
  exact reach_top_level G (fun a => supDist u.1 a.1) (supDist_lip u) (ivOuterEdge n u r₁) _
    (fun _ he => he) (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.trans hv₁ h12')
      (SimpleGraph.Reachable.symm hx₂)) (by omega) hv' (by omega)

open Classical in
/-- **Outer-only case (0 Props).** If `v` (height in `[r₁, wh)`) has a shell cluster in
`[r₁, r₂)` that reaches the outer sphere but not the inner one, and `u ↔ x` in `k` with `x` at
height `≥ r₂ ≥ wh + 2`, then `k` has two disjoint buffer crossings of `[wh + 1, r₂ - 1)` inside
`B(u, r₂)`: the ball clusters of `v` and of `u`. -/
theorem twoCross_outer_of_oneSided (u : {v // v ∈ boxFinset 4 n}) {r₁ wh r₂ : ℕ}
    (hwh : 1 ≤ wh) (hr : wh + 2 ≤ r₂) (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)
    {v x : {v // v ∈ boxFinset 4 n}} (hv1 : r₁ ≤ supDist u.1 v.1) (hv : supDist u.1 v.1 < wh)
    (hx : r₂ ≤ supDist u.1 x.1)
    (hxu : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) u x)
    (hout : ∃ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = r₂ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivShellEdge n u r₁ r₂) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) v b)
    (hno : ¬ ∃ a : {v // v ∈ boxFinset 4 n}, supDist u.1 a.1 = r₁ ∧
      CurrentConnected (graphS 4 (boxFinset 4 n))
        (restrictCurrent (ivShellEdge n u r₁ r₂) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k)) v a) :
    TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
      (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) k := by
  set G := graphS 4 (boxFinset 4 n)
  obtain ⟨b, hb, hvb⟩ := hout
  have hvb' : CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) v b :=
    conn_restrict_mono_adj G _ (fun _ _ _ he z hz => (he z hz).2) hvb
  obtain ⟨c₁, d₁, hc₁, hd₁, h₁, hv₁⟩ := exists_crossing_ball u hr k hv hb hvb'
  have hxu' : CurrentConnected G (restrictCurrent (fun _ => True) (ofEdgeFun G k)) u x := by
    rw [restrictCurrent_true]; exact hxu
  obtain ⟨b', hb', hub'⟩ := reach_top_level G (fun a => supDist u.1 a.1) (supDist_lip u)
    (fun _ => True) _ (lo := 0) (hi := r₂) (fun _ _ _ _ => Nat.zero_le _) hxu' (Nat.zero_le _)
    (by simp only [supDist_self_zero]; omega) (by omega)
  have hub'' : CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) u b' :=
    conn_restrict_mono_adj G _ (fun _ _ _ he z hz => (he z hz).2) hub'
  obtain ⟨c₂, d₂, hc₂, hd₂, h₂, hu₂⟩ := exists_crossing_ball u hr k
    (by simp only [supDist_self_zero]; omega) hb' hub''
  refine ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, h₁, h₂, fun h12 => hno ?_⟩
  have h12' : CurrentConnected G (restrictCurrent (ivInnerEdge n u r₂) (ofEdgeFun G k)) c₁ c₂ :=
    conn_restrict_mono_adj G _ (fun _ _ _ he z hz => by have := not_not.1 he.2 z hz; omega)
      ((bufConn_iff_restrict G _ _ k c₁ c₂).1 h12)
  exact reach_bot_level G (fun a => supDist u.1 a.1) (supDist_lip u) (ivInnerEdge n u r₂) _
    (fun _ he => he) (SimpleGraph.Reachable.trans (SimpleGraph.Reachable.trans hv₁ h12')
      (SimpleGraph.Reachable.symm hu₂)) hv1 (by omega)
    (by simp only [supDist_self_zero]; omega)

open Classical in
/-- **One-sided window event forces two disjoint crossings (0 Props).** For `r₁ + 2 ≤ w`,
`w ≤ wh`, `wh + 2 ≤ r₂`: if a vertex `v` of the window `[w, wh)` joined to `u` in `k` has a
one-sided cluster in the shell `[r₁, r₂)`, and `u ↔ x` in `k` with `x` at height `≥ r₂`, then `k`
has two disjoint buffer crossings of `[r₁ + 2, w)` or of `[wh + 1, r₂ - 1)`. -/
theorem twoCross_of_oneSided (u : {v // v ∈ boxFinset 4 n}) {r₁ w wh r₂ : ℕ}
    (hw : r₁ + 2 ≤ w) (_hwh : w ≤ wh) (hr : wh + 2 ≤ r₂)
    (k : ↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) {v x : {v // v ∈ boxFinset 4 n}}
    (hv : w ≤ supDist u.1 v.1) (hv' : supDist u.1 v.1 < wh)
    (hvu : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) u v)
    (hx : r₂ ≤ supDist u.1 x.1)
    (hxu : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) u x)
    (hos : ivShellOneSided n u r₁ r₂ (ofEdgeFun (graphS 4 (boxFinset 4 n)) k) v) :
    TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2))
        (fun e => ¬ ivInnerEdge n u w e) k ∨
      TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) k := by
  rcases hos with ⟨-, hno⟩ | ⟨hout, hno⟩
  · exact Or.inl (twoCross_inner_of_oneSided u hw k hv (by omega)
      (SimpleGraph.Reachable.symm hvu) hx (SimpleGraph.Reachable.symm hxu) hno)
  · exact Or.inr (twoCross_outer_of_oneSided u (by omega) hr k (by omega) hv' hx hxu hout hno)

end OneSided

/-! ## C. Two-source sub-annulus merge chain -/

section TwoSourceSplit

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Domain-Markov bound for crossing events, two sources (0 Props).** #142's
`condHitDeficit_crossing_le` for the pair weight with sources `(A, B)`:
`condHitDeficit ≤ Σ_{a on Q} w(a₁) w(a₂) max 0 (c₀ Z_{¬Q}^{B₁,B₂}[1] - Z_{¬Q}^{B₁,B₂}[E_k])`,
`B₁ = ∂a₁ ∆ A`, `B₂ = ∂a₂ ∆ B`. -/
theorem condHitDeficit_crossing_le2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A B : Finset V) (Q : Sym2 V → Prop)
    (E : ℕ → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop)
    (Pin Pext : ℕ → Sym2 V → Prop) [∀ j, DecidablePred (Pin j)] [∀ j, DecidablePred (Pext j)]
    (hE : ∀ j p, E j p ↔ ¬ TwoDisjointBufferCrossings G (Pin j) (Pext j) (pairSumE G p))
    (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ)
    (hin : ∀ e, ¬ Pin k e ∧ ¬ Pext k e → ¬ Q e)
    (hext : ∀ j ∈ I, k < j → ∀ e, ¬ Pin j e ∧ ¬ Pext j e → Q e) :
    condHitDeficit (pairW G β J A B) E I c₀ k ≤
      ∑' a, extW G β J Q a * max 0 (c₀ * wInt (inPairW2 G β J Q A B a) (fun _ => 1) -
        wInt (inPairW2 G β J Q A B a) (fun b => if E k (b.1.1, b.2.1) then 1 else 0)) := by
  have hw := summable_pairW G β J A B
  have hw0 := pairW_nonneg G hβ hJ A B
  have hH : ∀ a b, hitPattern E (I.filter (k < ·)) ((pairSplit G Q).symm (a, b)) =
      hitPattern E (I.filter (k < ·)) (a.1.1, a.2.1) := by
    intro a b
    have hjE : ∀ j ∈ I.filter (k < ·),
        (E j ((pairSplit G Q).symm (a, b)) ↔ E j (a.1.1, a.2.1)) := fun j hj => by
      obtain ⟨hjI, hkj⟩ := Finset.mem_filter.1 hj
      rw [hE, hE]
      exact not_congr (twoCross_congr G (hext j hjI hkj) (restrictCur_pairSumE_split_ext G Q a b))
    ext j
    unfold hitPattern
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h1, (hjE j h1).1 h2⟩
    · intro h
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 h
      exact Finset.mem_filter.2 ⟨h1, (hjE j h1).2 h2⟩
  have hEk : ∀ a b, E k ((pairSplit G Q).symm (a, b)) ↔ E k (b.1.1, b.2.1) := by
    intro a b
    rw [hE, hE]
    exact not_congr (twoCross_congr G hin (restrictCur_pairSumE_split_in G Q a b))
  refine (condHitDeficit_le_of_split hw hw0 (pairSplit G Q) E I hc₀ k _ hH _ hEk).trans
    (le_of_eq (tsum_congr fun a => ?_))
  simp_rw [pairW_pairSplit_symm2]
  unfold wInt
  simp_rw [mul_one, mul_assoc]
  rw [tsum_mul_left, tsum_mul_left]
  have hx := extW_nonneg G hβ hJ Q a
  rw [show ∀ S SE : ℝ, c₀ * (extW G β J Q a * S) - extW G β J Q a * SE =
      extW G β J Q a * (c₀ * S - SE) from fun S SE => by ring, mul_max_of_nonneg _ _ hx,
    mul_zero]

end TwoSourceSplit

section TwoSourceBoxChain

open Classical in
/-- **Exact domain-Markov reduction on half-open sub-annuli, two sources (0 Props).** -/
theorem ivSubMergeD_condHitDeficit_le2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n})
    {r : ℕ → ℕ} (hr : Monotone r) (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (i : ℕ) :
    condHitDeficit (ivPairW2 n x₁ x₂ u) (ivSubMergeD n u r) I c₀ i ≤
      ∑' a, ivExtW n u (r (i + 1)) a *
        max 0 (c₀ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) -
          wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a)
            (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine condHitDeficit_crossing_le2 G betaC_four_pos.le hJ (pairSrc x₁ u) (pairSrc x₂ u)
    (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (ivSubMergeD n u r) (fun j => ivInnerEdge n u (r j))
    (fun j e => ¬ ivInnerEdge n u (r (j + 1)) e) (fun _ _ => Iff.rfl) I hc₀ i (fun e h => h.2) ?_
  intro j _ hij e he hin
  exact he.1 fun v hv => lt_of_lt_of_le (hin v hv) (hr (Nat.succ_le_of_lt hij))

open Classical in
/-- **Ball merge from its pieces, two sources (0 Props).** #152's `ivBallMerge_of_pieces` for
the interior pair weight of `Z^{x₁u, x₂u}`. -/
theorem ivBallMerge_of_pieces2 (n : ℕ) (x₁ x₂ u : {v // v ∈ boxFinset 4 n}) (r : ℕ → ℕ)
    (i : ℕ) (a : IvExtPair n u (r (i + 1))) {c₁ ε₁ ε₂ : ℝ}
    (hI : c₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
      ivBallInter2 n x₁ x₂ u (r i) (r (i + 1)) a +
        ε₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1))
    (hP : ivBallFail2 n x₁ x₂ u (r i) (r (i + 1)) a ≤
      ε₂ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1)) :
    c₁ * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) ≤
      wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a)
          (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0) +
        (ε₁ + ε₂) * wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  unfold ivBallInter2 at hI
  unfold ivBallFail2 at hP
  have hdec := wInt_ind_le_of_decomp (w := ivBallW2 n x₁ x₂ u (r (i + 1)) a)
    (summable_inPairW2 G (Ising.betaC 4) (unitEdgeCoupling G)
      (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSrc x₁ u) (pairSrc x₂ u) a)
    (inPairW2_nonneg G betaC_four_pos.le hJ _ _ _ a)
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
  have hcov : wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
        if ¬ BufCrossCover G (ivInnerEdge n u (r i))
          (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) b.1.1 b.2.1 then 1 else 0) =
      wInt (ivBallW2 n x₁ x₂ u (r (i + 1)) a) (fun b =>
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
/-- **Two disjoint crossings of a two-source pair from the two-source pieces (0 Props).** If
`InfVol4BallMergePieces2` holds on monotone sub-radii `r_0 ≤ … ≤ r_M`, then for `x₁, x₂` at
distance `≥ ρout` from `u`, the weight under `Z^{x₁u, x₂u}` of "`n₁ + n₂` has two disjoint
crossings of `[r_0, r_M)`" is at most
`((1 - c₁)^M + Σ_{i < M} (c₁ δ_i + ε₁_i + ε₂_i)) · Z^{x₁u}[1] Z^{x₂u}[1]`. -/
theorem ivPairW2_twoCross_le_of_pieces2 {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ} {δ ε₁ ε₂ : ℕ → ℕ → ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1)
    (hr : ∀ R j, Monotone (r R j)) (hε₁ : ∀ R i, 0 ≤ ε₁ R i) (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (h : InfVol4BallMergePieces2 T ρout M r c₁ δ ε₁ ε₂) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x₁ x₂ : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x₁.1 → ρout R j ≤ supDist u.1 x₂.1 →
        wInt (ivPairW2 n x₁ x₂ u) (fun p => if TwoDisjointBufferCrossings
            (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r R j 0))
            (fun e => ¬ ivInnerEdge n u (r R j (M R)) e)
            (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
          ((1 - c₁) ^ M R + ∑ i ∈ range (M R), (c₁ * δ R i + (ε₁ R i + ε₂ R i))) *
            (wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)) := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x₁ x₂ h₁ h₂
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x₁ u) (pairSrc x₂ u)
  set E := ivSubMergeD n u (r R j)
  set Z := wInt (ivSingleW n x₁ u) (fun _ => 1) * wInt (ivSingleW n x₂ u) (fun _ => 1)
  have hstep : wInt (ivPairW2 n x₁ x₂ u) (fun p => if TwoDisjointBufferCrossings G
      (ivInnerEdge n u (r R j 0)) (fun e => ¬ ivInnerEdge n u (r R j (M R)) e)
        (pairSumE G p) then 1 else 0) ≤
      wInt (ivPairW2 n x₁ x₂ u) (fun p => if ∀ i ∈ range (M R), ¬ E i p then 1 else 0) := by
    refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _)
      (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _) fun p => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd (fun i hi => ?_) h2
      have hi' := Finset.mem_range.1 hi
      exact not_not.2 (twoDisjointBufferCrossings_mono G
        (fun e he v hv => (he v hv).trans_le (hr R j (Nat.zero_le i)))
        (fun e he hin => he fun v hv => (hin v hv).trans_le (hr R j hi')) h1)
    · exact zero_le_one
    · exact le_rfl
  have hdef : ∀ i ∈ range (M R), condHitDeficit (ivPairW2 n x₁ x₂ u) E (range (M R)) c₁ i ≤
      (c₁ * δ R i + (ε₁ R i + ε₂ R i)) * Z := by
    intro i hi
    obtain ⟨GoodExt, hG, hB⟩ := hn j hj u x₁ x₂ h₁ h₂ i (Finset.mem_range.1 hi)
    obtain ⟨hs, hX, hS, heq⟩ := ivExtBall2_basics n x₁ x₂ u (r R j (i + 1))
    have hSE : ∀ a, 0 ≤ wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
        (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) := fun a =>
      (ivBallW2_unit n x₁ x₂ u _ a (fun b => by split_ifs <;> norm_num)
        (fun b => by split_ifs <;> norm_num)).1
    refine (ivSubMergeD_condHitDeficit_le2 n x₁ x₂ u (hr R j) _ hc0 i).trans ?_
    refine (tsum_deficit_le_goodBad (X := ivExtW n u (r R j (i + 1)))
      (S := fun a => wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1))
      (SE := fun a => wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a)
        (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0))
      GoodExt hX hS hSE hs hc0 (add_nonneg (hε₁ R i) (hε₂ R i))
      (fun a ha => ivBallMerge_of_pieces2 n x₁ x₂ u (r R j) i a (hG a ha).1 (hG a ha).2)).trans ?_
    rw [heq, wInt_ivPairW2_one]
    calc c₁ * (∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
            wInt (ivBallW2 n x₁ x₂ u (r R j (i + 1)) a) (fun _ => 1)) + (ε₁ R i + ε₂ R i) * Z
        ≤ c₁ * (δ R i * Z) + (ε₁ R i + ε₂ R i) * Z := by gcongr
      _ = (c₁ * δ R i + (ε₁ R i + ε₂ R i)) * Z := by ring
  refine hstep.trans ((wInt_noHit_le_deficit_sum hw hw0 E hc0 hc1 _).trans ?_)
  rw [show wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u) (pairSrc x₂ u))
      (fun _ => 1) = Z from wInt_ivPairW2_one n x₁ x₂ u, Finset.card_range, add_mul,
    Finset.sum_mul]
  exact (add_le_add_iff_left _).2 (Finset.sum_le_sum hdef)

end TwoSourceBoxChain

/-! ## D. The one-sided shell event under the re-rooted weight -/

section ShellOneSided

open Classical in
/-- **Switching a left event (0 Props).** If, under the two-source pair weight `Z^{x₂u, x₁u}`,
the event `P(n₁ + n₁') ∧ x₁ ↔ u` has weight `≤ ε Z^{x₂u}[1] Z^{x₁u}[1]`, then under the re-rooted
weight it has weight `≤ ε Z_u[1]`. -/
theorem wInt_ivRW_left_le (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (P : (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) → Prop) {ε : ℝ}
    (h : wInt (ivPairW2 n x₂ x₁ u) (fun p => if P (pairSum (graphS 4 (boxFinset 4 n)) p) ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum (graphS 4 (boxFinset 4 n)) p) x₁ u
        then 1 else 0) ≤
      ε * (wInt (ivSingleW n x₂ u) (fun _ => 1) * wInt (ivSingleW n x₁ u) (fun _ => 1))) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => if P (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum (graphS 4 (boxFinset 4 n)) q.1) x₁ u
        then 1 else 0) ≤
      ε * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun s => P s.1 ∧ CurrentConnected G s.1 x₁ u)
  rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc, fourCurrentWeight_eq_prodW] at hZ
  have hM := wInt_prodW_mul (summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G)
      (pairSrc x₂ u) (pairSrc x₁ u)) (summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G)
      (pairSrc x₄ u) (pairSrc x₃ u)) (pairW_nonneg G hβ hJ _ _) (pairW_nonneg G hβ hJ _ _)
    (f := fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x₁ u then 1 else 0)
    (g := fun _ => (1 : ℝ)) (C := 1) (D := 1) (fun _ => abs_ite_one_zero_le _)
    (fun _ => by norm_num)
  simp only [mul_one] at hM
  have h1 := wInt_reRootedWeight_one_eq G hβ hJ x₁ x₂ x₃ x₄ u
  have h2 := wInt_ivPairW2_one n x₄ x₃ u
  have h3 := wInt_ivPairW2_one n x₂ x₁ u
  simp only [ivSingleW, wInt_singleW_one] at h2 h3 h
  have hnn : 0 ≤ wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₄ u)
      (pairSrc x₃ u)) (fun _ => 1) := wInt_nonneg (pairW_nonneg G hβ hJ _ _) fun _ => zero_le_one
  refine Eq.trans_le ?_ (hZ.trans_le ?_)
  · first
      | (congr 1; done)
      | (congr 1; funext q; split_ifs with ha hb hb <;>
          first | rfl | exact absurd ha hb | exact absurd hb ha)
  refine Eq.trans_le (?_ : _ = wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u)
      (pairSrc x₁ u)) (fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x₁ u
        then 1 else 0) *
    wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₄ u) (pairSrc x₃ u))
      (fun _ => 1)) ?_
  · rw [← hM]
    first
      | (congr 1; done)
      | (congr 1; funext q; split_ifs with ha hb hb <;>
          first | rfl | exact absurd ha hb | exact absurd hb ha)
  rw [h1]
  rw [← h2]
  calc _ ≤ ε * (Sharpness.currentSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u) *
          Sharpness.currentSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₁ u)) *
          wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₄ u) (pairSrc x₃ u))
            (fun _ => 1) := mul_le_mul_of_nonneg_right h hnn
    _ = _ := by ring

open Classical in
/-- **Switching a right event (0 Props).** The mirror of `wInt_ivRW_left_le` for
`P(n₂ + n₂') ∧ x₃ ↔ u` under `Z^{x₄u, x₃u}`. -/
theorem wInt_ivRW_right_le (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (P : (Sym2 {v // v ∈ boxFinset 4 n} → ℕ) → Prop) {ε : ℝ}
    (h : wInt (ivPairW2 n x₄ x₃ u) (fun p => if P (pairSum (graphS 4 (boxFinset 4 n)) p) ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum (graphS 4 (boxFinset 4 n)) p) x₃ u
        then 1 else 0) ≤
      ε * (wInt (ivSingleW n x₄ u) (fun _ => 1) * wInt (ivSingleW n x₃ u) (fun _ => 1))) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => if P (pairSum (graphS 4 (boxFinset 4 n)) q.2) ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum (graphS 4 (boxFinset 4 n)) q.2) x₃ u
        then 1 else 0) ≤
      ε * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hZ := wInt_reRootedWeight_sumEvent G hβ hJ (pairSrc x₁ x₂) (pairSrc x₃ x₄) x₁ x₃ u
    (fun s => P s.2 ∧ CurrentConnected G s.2 x₃ u)
  rw [pairSrc_symmDiff_pairSrc, pairSrc_symmDiff_pairSrc, fourCurrentWeight_eq_prodW] at hZ
  have hM := wInt_prodW_mul (summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G)
      (pairSrc x₂ u) (pairSrc x₁ u)) (summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G)
      (pairSrc x₄ u) (pairSrc x₃ u)) (pairW_nonneg G hβ hJ _ _) (pairW_nonneg G hβ hJ _ _)
    (f := fun _ => (1 : ℝ))
    (g := fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x₃ u then 1 else 0)
    (C := 1) (D := 1) (fun _ => by norm_num) (fun _ => abs_ite_one_zero_le _)
  simp only [one_mul] at hM
  have h1 := wInt_reRootedWeight_one_eq G hβ hJ x₁ x₂ x₃ x₄ u
  have h2 := wInt_ivPairW2_one n x₂ x₁ u
  simp only [ivSingleW, wInt_singleW_one] at h2 h
  have hnn : 0 ≤ wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u)
      (pairSrc x₁ u)) (fun _ => 1) := wInt_nonneg (pairW_nonneg G hβ hJ _ _) fun _ => zero_le_one
  refine Eq.trans_le ?_ (hZ.trans_le ?_)
  · first
      | (congr 1; done)
      | (congr 1; funext q; split_ifs with ha hb hb <;>
          first | rfl | exact absurd ha hb | exact absurd hb ha)
  refine Eq.trans_le (?_ : _ = wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u)
      (pairSrc x₁ u)) (fun _ => 1) *
    wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₄ u) (pairSrc x₃ u))
      (fun p => if P (pairSum G p) ∧ CurrentConnected G (pairSum G p) x₃ u then 1 else 0)) ?_
  · rw [← hM]
    first
      | (congr 1; done)
      | (congr 1; funext q; split_ifs with ha hb hb <;>
          first | rfl | exact absurd ha hb | exact absurd hb ha)
  rw [h1]
  rw [← h2]
  calc _ ≤ wInt (pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x₂ u) (pairSrc x₁ u))
          (fun _ => 1) * (ε * (Sharpness.currentSum G (Ising.betaC 4) (unitEdgeCoupling G)
            (pairSrc x₄ u) * Sharpness.currentSum G (Ising.betaC 4) (unitEdgeCoupling G)
            (pairSrc x₃ u))) := mul_le_mul_of_nonneg_left h hnn
    _ = _ := by ring

/-- Summability of `w · (1_A + 1_B)`. -/
lemma summable_mul_ind_add {Ω : Type*} {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (A B : Ω → Prop) [DecidablePred A] [DecidablePred B] :
    Summable fun ω => w ω * ((if A ω then (1 : ℝ) else 0) + (if B ω then 1 else 0)) :=
  summable_mul_of_abs_le hw hw0 (C := 2) fun ω => by split_ifs <;> norm_num

open Classical in
/-- **Pointwise: one-sided window event ⇒ two disjoint crossings (0 Props).** For a pair `p` of
currents in `B_n`, `1[OS_W(n₁ + n₂) ∧ x ↔ u] ≤ 1[2Cross_{[r₁+2, w)}] + 1[2Cross_{[wh+1, r₂-1)}]`
when the window `W` lies in `[w, wh)` and `x` at height `≥ r₂`. -/
lemma oneSided_ind_le_twoCross (n : ℕ) (u x : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) {r₁ w wh r₂ : ℕ}
    (hW : ∀ v ∈ W, w ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < wh)
    (hw : r₁ + 2 ≤ w) (hwh : w ≤ wh) (hr : wh + 2 ≤ r₂) (hx : r₂ ≤ supDist u.1 x.1)
    (p : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) ×
      (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) :
    (if ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) p) ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (pairSum (graphS 4 (boxFinset 4 n)) p) x u
      then (1 : ℝ) else 0) ≤
      (if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2))
          (fun e => ¬ ivInnerEdge n u w e) (pairSumE (graphS 4 (boxFinset 4 n)) p)
        then 1 else 0) +
      (if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
          (fun e => ¬ ivInnerEdge n u (r₂ - 1) e) (pairSumE (graphS 4 (boxFinset 4 n)) p)
        then 1 else 0) := by
  set G := graphS 4 (boxFinset 4 n)
  have hk : pairSum G p = ofEdgeFun G (pairSumE G p) := by
    rw [ofEdgeFun_pairSumE]
    rfl
  by_cases hos : ivOneSidedIn n u W r₁ r₂ (pairSum G p) ∧ CurrentConnected G (pairSum G p) x u
  · rw [ite_eq_left hos]
    obtain ⟨⟨v, hvW, huv, hsh⟩, hxu⟩ := hos
    rw [hk] at huv hsh hxu
    obtain ⟨hv, hv'⟩ := hW v hvW
    rcases twoCross_of_oneSided u hw hwh hr (pairSumE G p) hv hv' huv hx
        (SimpleGraph.Reachable.symm hxu) hsh with h | h
    · exact le_add_of_le_of_nonneg (ite_eq_left h).ge (by split_ifs <;> norm_num)
    · exact le_add_of_nonneg_of_le (by split_ifs <;> norm_num) (ite_eq_left h).ge
  · rw [ite_eq_right hos]
    exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)

open Classical in
/-- **Two-source pair bound for the one-sided event (0 Props).** If the inner and outer
two-crossing weights of `Z^{yu, xu}` are `≤ εI Z^{yu}[1] Z^{xu}[1]` and `≤ εO Z^{yu}[1] Z^{xu}[1]`,
then `Z^{yu, xu}[OS_W ∧ x ↔ u] ≤ (εI + εO) Z^{yu}[1] Z^{xu}[1]`. -/
theorem wInt_ivPairW2_oneSided_le (n : ℕ) (y x u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) {r₁ w wh r₂ : ℕ}
    (hW : ∀ v ∈ W, w ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < wh)
    (hw : r₁ + 2 ≤ w) (hwh : w ≤ wh) (hr : wh + 2 ≤ r₂) (hx : r₂ ≤ supDist u.1 x.1)
    {εI εO : ℝ}
    (hI : wInt (ivPairW2 n y x u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2)) (fun e => ¬ ivInnerEdge n u w e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εI * (wInt (ivSingleW n y u) (fun _ => 1) * wInt (ivSingleW n x u) (fun _ => 1)))
    (hO : wInt (ivPairW2 n y x u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εO * (wInt (ivSingleW n y u) (fun _ => 1) * wInt (ivSingleW n x u) (fun _ => 1))) :
    wInt (ivPairW2 n y x u) (fun p => if ivOneSidedIn n u W r₁ r₂
        (pairSum (graphS 4 (boxFinset 4 n)) p) ∧ CurrentConnected (graphS 4 (boxFinset 4 n))
          (pairSum (graphS 4 (boxFinset 4 n)) p) x u then 1 else 0) ≤
      (εI + εO) * (wInt (ivSingleW n y u) (fun _ => 1) * wInt (ivSingleW n x u) (fun _ => 1)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw' := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc y u) (pairSrc x u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc y u) (pairSrc x u)
  have hs : ∀ (Q : _ → Prop) [DecidablePred Q], Summable fun p =>
      ivPairW2 n y x u p * (if Q p then (1 : ℝ) else 0) := fun Q _ =>
    summable_mul_of_abs_le hw' hw0 fun p => abs_ite_one_zero_le _
  refine (wInt_mono hw0 (hs _) (summable_mul_ind_add hw' hw0 _ _)
    (oneSided_ind_le_twoCross n u x W hW hw hwh hr hx)).trans ?_
  rw [wInt_add_eq (hs _) (hs _)]
  linarith

open Classical in
/-- **The one-sided window event under the re-rooted weight (0 Props, per `u`).** With the window
`W ⊆ [w, wh)`, `r₁ + 2 ≤ w ≤ wh`, `wh + 2 ≤ r₂` and `x₁, x₃` at height `≥ r₂`: if the inner and
outer two-crossing weights of `Z^{x₂u, x₁u}` and of `Z^{x₄u, x₃u}` are bounded by `εI` and `εO`
(times the product of the two one-source weights), then
`Z_u[OS_W(n₁ + n₁') ∨ OS_W(n₂ + n₂')] ≤ 2 (εI + εO) Z_u[1]`. -/
theorem wInt_ivRW_oneSided_le (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) {r₁ w wh r₂ : ℕ}
    (hW : ∀ v ∈ W, w ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < wh)
    (hw : r₁ + 2 ≤ w) (hwh : w ≤ wh) (hr : wh + 2 ≤ r₂)
    (hx₁ : r₂ ≤ supDist u.1 x₁.1) (hx₃ : r₂ ≤ supDist u.1 x₃.1) {εI εO : ℝ}
    (hI₁ : wInt (ivPairW2 n x₂ x₁ u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2)) (fun e => ¬ ivInnerEdge n u w e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εI * (wInt (ivSingleW n x₂ u) (fun _ => 1) * wInt (ivSingleW n x₁ u) (fun _ => 1)))
    (hO₁ : wInt (ivPairW2 n x₂ x₁ u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εO * (wInt (ivSingleW n x₂ u) (fun _ => 1) * wInt (ivSingleW n x₁ u) (fun _ => 1)))
    (hI₂ : wInt (ivPairW2 n x₄ x₃ u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r₁ + 2)) (fun e => ¬ ivInnerEdge n u w e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εI * (wInt (ivSingleW n x₄ u) (fun _ => 1) * wInt (ivSingleW n x₃ u) (fun _ => 1)))
    (hO₂ : wInt (ivPairW2 n x₄ x₃ u) (fun p => if TwoDisjointBufferCrossings
        (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (wh + 1))
        (fun e => ¬ ivInnerEdge n u (r₂ - 1) e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      εO * (wInt (ivSingleW n x₄ u) (fun _ => 1) * wInt (ivSingleW n x₃ u) (fun _ => 1))) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q =>
        if ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
          ivOneSidedIn n u W r₁ r₂ (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) ≤
      2 * (εI + εO) * wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hwS := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hs : ∀ (Q : FourCurrentConfig G → Prop) [DecidablePred Q], Summable fun q =>
      ivRW n x₁ x₂ x₃ x₄ u q * (if Q q then (1 : ℝ) else 0) := fun Q _ =>
    summable_mul_of_abs_le hwS hw0 fun q => abs_ite_one_zero_le _
  have hpt : ∀ q, ivRW n x₁ x₂ x₃ x₄ u q ≠ 0 →
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∨ ivOneSidedIn n u W r₁ r₂ (pairSum G q.2)
        then (1 : ℝ) else 0) ≤
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u
        then 1 else 0) +
      (if ivOneSidedIn n u W r₁ r₂ (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u
        then 1 else 0) := by
    intro q hq
    have hc : CurrentConnected G (pairSum G q.1) x₁ u ∧
        CurrentConnected G (pairSum G q.2) x₃ u := by
      by_contra hc
      apply hq
      exact mul_eq_zero_of_right _ (ite_eq_right hc)
    by_cases h1 : ivOneSidedIn n u W r₁ r₂ (pairSum G q.1) ∨
        ivOneSidedIn n u W r₁ r₂ (pairSum G q.2)
    · rw [ite_eq_left h1]
      rcases h1 with h | h
      · exact le_add_of_le_of_nonneg (ite_eq_left (⟨h, hc.1⟩ : ivOneSidedIn n u W r₁ r₂
          (pairSum G q.1) ∧ CurrentConnected G (pairSum G q.1) x₁ u)).ge
          (by split_ifs <;> norm_num)
      · exact le_add_of_nonneg_of_le (by split_ifs <;> norm_num)
          (ite_eq_left (⟨h, hc.2⟩ : ivOneSidedIn n u W r₁ r₂
          (pairSum G q.2) ∧ CurrentConnected G (pairSum G q.2) x₃ u)).ge
    · rw [ite_eq_right h1]
      exact add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
  refine (wInt_mono_of_ne_zero hw0 (hs _) (summable_mul_ind_add hwS hw0 _ _) hpt).trans ?_
  rw [wInt_add_eq (hs _) (hs _)]
  have hL := wInt_ivRW_left_le n x₁ x₂ x₃ x₄ u (ivOneSidedIn n u W r₁ r₂)
    (wInt_ivPairW2_oneSided_le n x₂ x₁ u W hW hw hwh hr hx₁ hI₁ hO₁)
  have hR := wInt_ivRW_right_le n x₁ x₂ x₃ x₄ u (ivOneSidedIn n u W r₁ r₂)
    (wInt_ivPairW2_oneSided_le n x₄ x₃ u W hW hw hwh hr hx₃ hI₂ hO₂)
  linarith

end ShellOneSided

/-! ## E. The summed one-sided Prop on any radii -/

section ShellSummed

open Classical in
/-- **Shrinking the annulus of a two-crossing event (0 Props).** Two disjoint crossings of
`[a, b)` give two of `[a', b')` for `a ≤ a'`, `b' ≤ b`. -/
lemma wInt_ivPairW2_twoCross_mono (n : ℕ) (y x u : {v // v ∈ boxFinset 4 n}) {a b a' b' : ℕ}
    (ha : a ≤ a') (hb : b' ≤ b) :
    wInt (ivPairW2 n y x u) (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
        (ivInnerEdge n u a) (fun e => ¬ ivInnerEdge n u b e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) ≤
      wInt (ivPairW2 n y x u) (fun p => if TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n))
        (ivInnerEdge n u a') (fun e => ¬ ivInnerEdge n u b' e)
        (pairSumE (graphS 4 (boxFinset 4 n)) p) then 1 else 0) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc y u) (pairSrc x u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc y u) (pairSrc x u)
  refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _)
    (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _) fun p => ?_
  by_cases h : TwoDisjointBufferCrossings G (ivInnerEdge n u a) (fun e => ¬ ivInnerEdge n u b e)
    (pairSumE G p)
  · rw [ite_eq_left h]
    exact (ite_eq_left (twoDisjointBufferCrossings_mono G (Pin' := ivInnerEdge n u a')
      (Pext' := fun e => ¬ ivInnerEdge n u b' e)
      (fun e he v hv => (he v hv).trans_le ha)
      (fun e he hin => he fun v hv => (hin v hv).trans_le hb) h)).ge
  · rw [ite_eq_right h]
    split_ifs <;> norm_num

/-- The window set `{v : wlo ≤ ‖v - u‖_∞ < whi}`. -/
noncomputable def ivWindowSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (wlo whi : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun v => wlo ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < whi

lemma adWindowSet_eq (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (j : ℕ) :
    adWindowSet n u j = ivWindowSet n u (adWlo j) (adWhi j) := rfl

open Classical in
/-- **The one-sided window Prop on any radii.** `InfVol4AdShellOneSided5` with the separation
scale `L`, the index sets `T` and the radii `rlo ≤ wlo ≤ whi ≤ rhi` as parameters. -/
def InfVol4ShellOneSidedOn (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (rlo wlo whi rhi : ℕ → ℕ)
    (Good : IvGoodPoint5) (θ : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ x₁ x₂ x₃ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
    IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 →
    ∀ᶠ n : ℕ in atTop, ∀ (h₁ : x₁.1 ∈ boxFinset 4 n) (h₂ : x₂.1 ∈ boxFinset 4 n)
      (h₃ : x₃.1 ∈ boxFinset 4 n) (h₄ : x₄.1 ∈ boxFinset 4 n), ∀ j ∈ T R,
      ∑ u : {v // v ∈ boxFinset 4 n},
          (if Good R n x₁.1 x₂.1 x₃.1 x₄.1 u.1 then
            wInt (ivRW n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩ u) (fun q =>
              if ivOneSidedIn n u (ivWindowSet n u (wlo j) (whi j)) (rlo j) (rhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.1) ∨
                ivOneSidedIn n u (ivWindowSet n u (wlo j) (whi j)) (rlo j) (rhi j)
                  (pairSum (graphS 4 (boxFinset 4 n)) q.2) then 1 else 0) else 0) ≤
        θ R * ivCard n ⟨x₁.1, h₁⟩ ⟨x₂.1, h₂⟩ ⟨x₃.1, h₃⟩ ⟨x₄.1, h₄⟩

/-- **#157's Prop is the instance on the adaptive tower.** -/
theorem infVol4AdShellOneSided5_iff (Good : IvGoodPoint5) (θ : ℕ → ℝ) :
    InfVol4AdShellOneSided5 Good θ ↔
      InfVol4ShellOneSidedOn adL adT adRlo adWlo adWhi adRhi Good θ := Iff.rfl

/-- The one-sided error of a merge chain: `(1 - c₁)^M + Σ_{i < M} (c₁ δ_i + ε₁_i + ε₂_i)`. -/
noncomputable def mergeErr (c₁ : ℝ) (M : ℕ) (δ ε₁ ε₂ : ℕ → ℝ) : ℝ :=
  (1 - c₁) ^ M + ∑ i ∈ range M, (c₁ * δ i + (ε₁ i + ε₂ i))

lemma mergeErr_nonneg {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1) (M : ℕ) {δ ε₁ ε₂ : ℕ → ℝ}
    (hδ : ∀ i, 0 ≤ δ i) (hε₁ : ∀ i, 0 ≤ ε₁ i) (hε₂ : ∀ i, 0 ≤ ε₂ i) :
    0 ≤ mergeErr c₁ M δ ε₁ ε₂ :=
  add_nonneg (pow_nonneg (by linarith) _) (Finset.sum_nonneg fun i _ =>
    add_nonneg (mul_nonneg hc0 (hδ i)) (add_nonneg (hε₁ i) (hε₂ i)))

open Classical in
/-- **Discharge of the one-sided window Prop from two-source merge pieces (0 new Props).** On any
radii with `rlo + 2 ≤ wlo ≤ whi`, `whi + 2 ≤ rhi`, if good points have all four sources at
distance `≥ ρfar ≥ rhi`, and #158's two-source pieces `InfVol4BallMergePieces2` hold on monotone
inner sub-radii `rI` inside `[rlo + 2, wlo]` and outer sub-radii `rO` inside `[whi + 1, rhi - 1]`
(sources at distance `≥ ρfar`), then the one-sided window Prop holds with
`θ = 2 (mergeErr_I + mergeErr_O)`. -/
theorem shellOneSidedOn_of_pieces2 {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {rlo wlo whi rhi : ℕ → ℕ}
    {Good : IvGoodPoint5} {ρfar : ℕ → ℕ → ℕ}
    (hfar : ∀ R n (x₁ x₂ x₃ x₄ : Site 4) (u : {v // v ∈ boxFinset 4 n}),
      Good R n x₁ x₂ x₃ x₄ u.1 → ∀ j ∈ T R,
        ρfar R j ≤ supDist u.1 x₁ ∧ ρfar R j ≤ supDist u.1 x₂ ∧
          ρfar R j ≤ supDist u.1 x₃ ∧ ρfar R j ≤ supDist u.1 x₄)
    (hgeo : ∀ R, ∀ j ∈ T R, rlo j + 2 ≤ wlo j ∧ wlo j ≤ whi j ∧ whi j + 2 ≤ rhi j ∧
      rhi j ≤ ρfar R j)
    {MI MO : ℕ → ℕ} {rI rO : ℕ → ℕ → ℕ → ℕ}
    (hrI : ∀ R j, Monotone (rI R j)) (hrO : ∀ R j, Monotone (rO R j))
    (hI0 : ∀ R, ∀ j ∈ T R, rlo j + 2 ≤ rI R j 0 ∧ rI R j (MI R) ≤ wlo j)
    (hO0 : ∀ R, ∀ j ∈ T R, whi j + 1 ≤ rO R j 0 ∧ rO R j (MO R) ≤ rhi j - 1)
    {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1) {δI ε₁I ε₂I δO ε₁O ε₂O : ℕ → ℕ → ℝ}
    (hδI : ∀ R i, 0 ≤ δI R i) (hε₁I : ∀ R i, 0 ≤ ε₁I R i) (hε₂I : ∀ R i, 0 ≤ ε₂I R i)
    (hδO : ∀ R i, 0 ≤ δO R i) (hε₁O : ∀ R i, 0 ≤ ε₁O R i) (hε₂O : ∀ R i, 0 ≤ ε₂O R i)
    (hPI : InfVol4BallMergePieces2 T ρfar MI rI c₁ δI ε₁I ε₂I)
    (hPO : InfVol4BallMergePieces2 T ρfar MO rO c₁ δO ε₁O ε₂O) :
    InfVol4ShellOneSidedOn L T rlo wlo whi rhi Good fun R =>
      2 * (mergeErr c₁ (MI R) (δI R) (ε₁I R) (ε₂I R) +
        mergeErr c₁ (MO R) (δO R) (ε₁O R) (ε₂O R)) := by
  filter_upwards [ivPairW2_twoCross_le_of_pieces2 hc0 hc1 hrI hε₁I hε₂I hPI,
    ivPairW2_twoCross_le_of_pieces2 hc0 hc1 hrO hε₁O hε₂O hPO] with R hIR hOR
  intro x₁ x₂ x₃ x₄ _
  filter_upwards [hIR, hOR] with n hIn hOn
  intro h₁ h₂ h₃ h₄ j hj
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set θ := 2 * (mergeErr c₁ (MI R) (δI R) (ε₁I R) (ε₂I R) +
    mergeErr c₁ (MO R) (δO R) (ε₁O R) (ε₂O R))
  have hθ : 0 ≤ θ := mul_nonneg zero_le_two (add_nonneg
    (mergeErr_nonneg hc0 hc1 _ (hδI R) (hε₁I R) (hε₂I R))
    (mergeErr_nonneg hc0 hc1 _ (hδO R) (hε₁O R) (hε₂O R)))
  obtain ⟨hg1, hg2, hg3, hg4⟩ := hgeo R j hj
  obtain ⟨hi0, hiM⟩ := hI0 R j hj
  obtain ⟨ho0, hoM⟩ := hO0 R j hj
  refine le_trans (Finset.sum_le_sum fun u _ => ?_)
    (le_trans (le_of_eq (Finset.mul_sum _ _ _).symm) (mul_le_mul_of_nonneg_left
      (sum_wInt_reRootedWeight_le G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃) hθ))
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc X₁ X₂) ∅ (pairSrc X₃ X₄) ∅ X₁ X₃ u
  split_ifs with hG
  · obtain ⟨d₁, d₂, d₃, d₄⟩ := hfar R n x₁.1 x₂.1 x₃.1 x₄.1 u hG j hj
    have hI := fun (y x : {v // v ∈ boxFinset 4 n}) (hy : ρfar R j ≤ supDist u.1 y.1)
        (hx : ρfar R j ≤ supDist u.1 x.1) =>
      (wInt_ivPairW2_twoCross_mono n y x u hi0 hiM).trans (hIn j hj u y x hy hx)
    have hO := fun (y x : {v // v ∈ boxFinset 4 n}) (hy : ρfar R j ≤ supDist u.1 y.1)
        (hx : ρfar R j ≤ supDist u.1 x.1) =>
      (wInt_ivPairW2_twoCross_mono n y x u ho0 hoM).trans (hOn j hj u y x hy hx)
    exact wInt_ivRW_oneSided_le n X₁ X₂ X₃ X₄ u (ivWindowSet n u (wlo j) (whi j))
      (fun v hv => (Finset.mem_filter.1 hv).2) hg1 hg2 hg3 (hg4.trans d₁) (hg4.trans d₃)
      (hI X₂ X₁ d₂ d₁) (hO X₂ X₁ d₂ d₁) (hI X₄ X₃ d₄ d₃) (hO X₄ X₃ d₄ d₃)
  · exact mul_nonneg hθ (wInt_nonneg hw0 fun _ => zero_le_one)

end ShellSummed

/-! ## F. Instance on #157's adaptive tower -/

section AdaptiveInstance

lemma adRlo_add_two_le_adWlo (j : ℕ) : adRlo j + 2 ≤ adWlo j := by
  have h4 := four_le_adRlo j
  have hsq : adWlo j = adRlo j * adRlo j := by
    unfold adWlo adRlo
    rw [← pow_add, two_mul]
  rw [hsq]
  nlinarith

lemma adWhi_add_two_le_adRhi (j : ℕ) : adWhi j + 2 ≤ adRhi j := by
  have h4 : 4 ≤ adWhi j := (four_le_adRlo j).trans ((adRlo_le_adWlo j).trans (adWlo_le_adWhi j))
  have hle : adWhi j * adWhi j ≤ adRhi j := by
    unfold adWhi adRhi
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  nlinarith

open Classical in
/-- **#157's one-sided Prop from two-source merge pieces on its own tower (0 new Props).** On
`T_adapt` with `GoodHarnack4Box` points (sources at distance `≥ 2 L(R) ≥ ρout_j`), for any
monotone inner sub-radii inside `[rlo_j + 2, wlo_j]` and outer sub-radii inside
`[whi_j + 1, rhi_j - 1]` on which #158's `InfVol4BallMergePieces2` holds with source distance
`2 L(R)`, `InfVol4AdShellOneSided5` holds with `θ = 2 (mergeErr_I + mergeErr_O)`.

Caveat (why the packet asks for a new tower): on this tower `wlo_j = rlo_j²` and
`rhi_j = whi_j⁴`, so the inner window has no room for even one fourth-power sub-annulus and the
outer one for exactly one; #158's off-cluster crossing bound (`offClusterK_pow4_le`) needs
fourth-power sub-annuli. `θ → 0` needs `M_I, M_O → ∞`, so Pieces2 would be asked on narrow
sub-annuli where no bound is known. -/
theorem infVol4AdShellOneSided5_of_pieces2 {MI MO : ℕ → ℕ} {rI rO : ℕ → ℕ → ℕ → ℕ}
    (hrI : ∀ R j, Monotone (rI R j)) (hrO : ∀ R j, Monotone (rO R j))
    (hI0 : ∀ R, ∀ j ∈ adT R, adRlo j + 2 ≤ rI R j 0 ∧ rI R j (MI R) ≤ adWlo j)
    (hO0 : ∀ R, ∀ j ∈ adT R, adWhi j + 1 ≤ rO R j 0 ∧ rO R j (MO R) ≤ adRhi j - 1)
    {c₁ : ℝ} (hc0 : 0 ≤ c₁) (hc1 : c₁ ≤ 1) {δI ε₁I ε₂I δO ε₁O ε₂O : ℕ → ℕ → ℝ}
    (hδI : ∀ R i, 0 ≤ δI R i) (hε₁I : ∀ R i, 0 ≤ ε₁I R i) (hε₂I : ∀ R i, 0 ≤ ε₂I R i)
    (hδO : ∀ R i, 0 ≤ δO R i) (hε₁O : ∀ R i, 0 ≤ ε₁O R i) (hε₂O : ∀ R i, 0 ≤ ε₂O R i)
    (hPI : InfVol4BallMergePieces2 adT (fun R _ => 2 * adL R) MI rI c₁ δI ε₁I ε₂I)
    (hPO : InfVol4BallMergePieces2 adT (fun R _ => 2 * adL R) MO rO c₁ δO ε₁O ε₂O) :
    InfVol4AdShellOneSided5 (fun R _ => GoodHarnack4Box R) fun R =>
      2 * (mergeErr c₁ (MI R) (δI R) (ε₁I R) (ε₂I R) +
        mergeErr c₁ (MO R) (δO R) (ε₁O R) (ε₂O R)) := by
  rw [infVol4AdShellOneSided5_iff]
  refine shellOneSidedOn_of_pieces2 (ρfar := fun R _ => 2 * adL R) ?_ ?_ hrI hrO hI0 hO0
    hc0 hc1 hδI hε₁I hε₂I hδO hε₁O hε₂O hPI hPO
  · intro R n x₁ x₂ x₃ x₄ u hG j _
    obtain ⟨⟨⟨h1, -⟩, ⟨h2, -⟩, ⟨h3, -⟩, ⟨h4, -⟩⟩, -⟩ := hG
    simp only [supDist_comm_k2 u.1]
    exact ⟨h1, h2, h3, h4⟩
  · intro R j hj
    refine ⟨adRlo_add_two_le_adWlo j, adWlo_le_adWhi j, adWhi_add_two_le_adRhi j, ?_⟩
    have := (adRhi_le_adOut j).trans (adOut_le_adL hj)
    omega

end AdaptiveInstance

end Triviality
end Ising
end StatMech
