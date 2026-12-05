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

DOCSTRING-PLACEHOLDER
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

end Triviality
end Ising
end StatMech
