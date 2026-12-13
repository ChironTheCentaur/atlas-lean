/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK3ConnectivityProof

/-!
# Core 2 from monotonicity of the `k = 2` slack (P35-C20c)

Wave 32 packet, Core 2 only. #149 reduced `K3Perm6Bound 1` to the per-instance named Prop
`K3ClusterSlack` (`Z^{xu,uy}[u ↔ v ∧ u ↔ w] ≤ D`, the drop of the `k = 2` majorant at `w` when the
cluster of `v` is removed), and #156 to the equivalent `K3CovExcess C`. Both are statements about
the `k = 3` connection itself. This file replaces them by a statement about the `k = 2` slack only.

## What is proved (no named hypothesis unless stated)

* **Nested cluster conditioning with an inside event** (`dce_and_out_eq`). If `F` reads only the
  edges inside `S`, `P` reads only the edges not inside `S` and forces no crossing of `∂S`, and the
  sources lie in `S`, then `Z^{A,B}[F ∧ P] = Z_in^{A,B}[F] · Z_out^{∅,∅}[P]`. This is the
  two-current, inside-event form of the cluster factorization: the earlier factorizations
  (`doubleCurrentEventSum_factor_rightB`, `dce_eq_sum_inSum_outSum`) allow an event on one side
  only.
* **Cluster bridge** (`dce_conn_cluster_bridge`). For `v ∉ S ∋ x, u, y`,
  `Z^{xu,uy}[u ↔ w ∧ V ∖ C(v) = S] · Z_{J|S}(∅)² = Z_{J|S}^{xu,uy}[u ↔ w] · μ_v(S)`: removing the
  cluster of `v` leaves the `k = 2` connection of the restricted coupling `J|S`.
* **Exact k = 3 identity** (`dce_k3_eq_majorant_sub`). With `s(J) = k3SlackSum J x u y w` the
  `k = 2` slack at `w`,
  `Z^{xu,uy}[u ↔ v ∧ u ↔ w] = D - (s(J) - Σ_S μ_v(S) s(J|S) / Z_{J|S}(∅)²)`,
  the sum over the `S` containing `x, u, y, w`.
* Hence `K3ClusterSlack` is EQUIVALENT to the averaged slack inequality `K2SlackClusterAvg`
  (`k3ClusterSlack_iff_avg`), and the pointwise named Prop below gives `K3Perm6Bound 1`
  (`k3Perm6Bound_one_of_slackRestrictMono`).

## Named Prop

`K2SlackRestrictMono`: the normalized `k = 2` slack `s(J) / Z_J(∅)²` does not increase when the
coupling is restricted to a vertex set `T ∋ x, u, y, w`. This is a statement about the `k = 2`
connection on a graph and a subgraph; no `k = 3` event and no constant appear. Exact enumeration
(4-6 vertices, couplings up to `6`, coinciding points allowed): 0 violations in 1,221 restrictions
and all single-edge deletions (300 graphs); the reverse inequality fails in 695 (control).

## Not proved

`K2SlackRestrictMono` itself. It is a monotonicity of a covariance of two-point drops
(`slack = Σ_S μ_v(S) (G(x,u) - G_S(x,u)) (G(u,y) - G_S(u,y))`) in the coupling, which no
Griffiths/GHS inequality in the tree gives.
-/

@[expose] public section

open Finset
open scoped BigOperators symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Two outside currents with an event -/

open Classical in
/-- Summand of `outSum2`: two currents on the edges not inside `S`, with sources `C` and `D`, and
an event `P` on their sum. -/
noncomputable def outTerm2 (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) (P : Current V → Prop)
    (b : OutCur G S × OutCur G S) : ℝ :=
  outTerm G β J S C b.1 * outTerm G β J S D b.2 *
    (if P (fun e => ofEdgeFun G (bFull G S b.1) e + ofEdgeFun G (bFull G S b.2) e) then 1 else 0)

/-- The double-current sum over the edges not inside `S`, with sources `C, D` and event `P`. -/
noncomputable def outSum2 (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) (P : Current V → Prop) :
    ℝ :=
  ∑' b, outTerm2 G β J S C D P b

lemma norm_outTerm2_le (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) (P : Current V → Prop)
    (b : OutCur G S × OutCur G S) :
    ‖outTerm2 G β J S C D P b‖ ≤ ‖outTerm G β J S C b.1 * outTerm G β J S D b.2‖ := by
  classical
  unfold outTerm2
  rw [norm_mul (outTerm G β J S C b.1 * outTerm G β J S D b.2)]
  have h : ‖(if P (fun e => ofEdgeFun G (bFull G S b.1) e + ofEdgeFun G (bFull G S b.2) e)
      then (1 : ℝ) else 0)‖ ≤ 1 := by split_ifs <;> simp
  calc _ ≤ ‖outTerm G β J S C b.1 * outTerm G β J S D b.2‖ * 1 :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = _ := mul_one _

lemma summable_norm_outTerm2 (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V)
    (P : Current V → Prop) : Summable fun b => ‖outTerm2 G β J S C D P b‖ :=
  (summable_norm_outTerm₂ G β J S C D).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_outTerm2_le G β J S C D P)

open Classical in
/-- The re-assembled summand, with an inside event `F` and an outside event `P`. -/
lemma dce_summand_reEdge_eq2 (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (F P : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m'))
    (HP : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, ¬ edgeInside S e → m e = m' e) →
      (P m ↔ P m'))
    (a₁ a₂ : InCur G S) (b₁ b₂ : OutCur G S) :
    (if Sharpness.sources G (ofEdgeFun G (reEdge G S (a₁, b₁))) = A
        then weight G β J (ofEdgeFun G (reEdge G S (a₁, b₁))) else 0) *
      (if Sharpness.sources G (ofEdgeFun G (reEdge G S (a₂, b₂))) = B
        then weight G β J (ofEdgeFun G (reEdge G S (a₂, b₂))) else 0) *
      (if (F (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
          ofEdgeFun G (reEdge G S (a₂, b₂)) e) ∧ P (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
          ofEdgeFun G (reEdge G S (a₂, b₂)) e)) then 1 else 0) =
    ∑ X : Finset V, ∑ Y : Finset V, inTerm G β J S X Y F (a₁, a₂) *
      outTerm2 G β J S (A ∆ X) (B ∆ Y) P (b₁, b₂) := by
  rw [sources_reEdge_split, sources_reEdge_split, weight_reEdge_split, weight_reEdge_split]
  have hF : F (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
      ofEdgeFun G (reEdge G S (a₂, b₂)) e) ↔
      F (fun e => ofEdgeFun G (aFull G S a₁) e + ofEdgeFun G (aFull G S a₂) e) := by
    refine HF _ _ fun e he hin => ?_
    have hi : isIn G S ⟨e, he⟩ := hin
    simp only [ofEdgeFun, dite_eq_left he, reEdge_eq_add]
    unfold bFull; rw [dite_eq_left hi, dite_eq_left hi]; simp
  have hP : P (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
      ofEdgeFun G (reEdge G S (a₂, b₂)) e) ↔
      P (fun e => ofEdgeFun G (bFull G S b₁) e + ofEdgeFun G (bFull G S b₂) e) := by
    refine HP _ _ fun e he hout => ?_
    have hi : ¬ isIn G S ⟨e, he⟩ := hout
    simp only [ofEdgeFun, dite_eq_left he, reEdge_eq_add]
    unfold aFull; rw [dite_eq_right hi, dite_eq_right hi]; simp
  have hsplit : (if (F (fun e => ofEdgeFun G (aFull G S a₁) e + ofEdgeFun G (aFull G S a₂) e) ∧
        P (fun e => ofEdgeFun G (bFull G S b₁) e + ofEdgeFun G (bFull G S b₂) e)) then (1 : ℝ)
        else 0) =
      (if F (fun e => ofEdgeFun G (aFull G S a₁) e + ofEdgeFun G (aFull G S a₂) e) then 1
        else 0) *
      (if P (fun e => ofEdgeFun G (bFull G S b₁) e + ofEdgeFun G (bFull G S b₂) e) then 1
        else 0) := by
    split_ifs <;> simp_all
  rw [if_congr (and_congr hF hP) rfl rfl, hsplit, ← sum_ite_symmDiff_split,
    ← sum_ite_symmDiff_split, Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold inTerm outTerm2 outTerm
  ring

open Classical in
/-- **Inside/outside split with an event on each side:** if `F` reads only the edges inside `S`
and `P` only the edges not inside `S`,
`Z^{A,B}[F ∧ P] = Σ_{X,Y} Z_in^{X,Y}[F] · Z_out^{A ∆ X, B ∆ Y}[P]`. -/
theorem dce_eq_sum_inSum_outSum2 (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (F P : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m'))
    (HP : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, ¬ edgeInside S e → m e = m' e) →
      (P m ↔ P m')) :
    doubleCurrentEventSum G β J A B (fun m => F m ∧ P m) =
      ∑ X : Finset V, ∑ Y : Finset V, inSum G β J S X Y F * outSum2 G β J S (A ∆ X) (B ∆ Y) P := by
  let e1 := Equiv.piEquivPiSubtypeProd (isIn G S) (fun _ : ↥G.edgeFinset => ℕ)
  let Φ : (InCur G S × InCur G S) × (OutCur G S × OutCur G S) ≃
      (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) :=
    (Equiv.prodProdProdComm (InCur G S) (InCur G S) (OutCur G S) (OutCur G S)).trans
      (e1.symm.prodCongr e1.symm)
  have hterm : ∀ X Y, Summable fun x : (InCur G S × InCur G S) × (OutCur G S × OutCur G S) =>
      inTerm G β J S X Y F x.1 * outTerm2 G β J S (A ∆ X) (B ∆ Y) P x.2 :=
    fun X Y => summable_mul_of_summable_norm (f := inTerm G β J S X Y F)
      (g := outTerm2 G β J S (A ∆ X) (B ∆ Y) P)
      (summable_norm_inTerm G β J S X Y F) (summable_norm_outTerm2 G β J S (A ∆ X) (B ∆ Y) P)
  unfold doubleCurrentEventSum
  rw [← Φ.tsum_eq]
  have hc : ∀ x : (InCur G S × InCur G S) × (OutCur G S × OutCur G S),
      (Φ x).1 = reEdge G S (x.1.1, x.2.1) ∧ (Φ x).2 = reEdge G S (x.1.2, x.2.2) :=
    fun x => ⟨rfl, rfl⟩
  have hpt : ∀ x : (InCur G S × InCur G S) × (OutCur G S × OutCur G S),
      (if Sharpness.sources G (ofEdgeFun G (Φ x).1) = A
          then weight G β J (ofEdgeFun G (Φ x).1) else 0) *
        (if Sharpness.sources G (ofEdgeFun G (Φ x).2) = B
          then weight G β J (ofEdgeFun G (Φ x).2) else 0) *
        (if (F (fun e => ofEdgeFun G (Φ x).1 e + ofEdgeFun G (Φ x).2 e) ∧
          P (fun e => ofEdgeFun G (Φ x).1 e + ofEdgeFun G (Φ x).2 e)) then 1 else 0) =
      ∑ X : Finset V, ∑ Y : Finset V, inTerm G β J S X Y F x.1 *
        outTerm2 G β J S (A ∆ X) (B ∆ Y) P x.2 := fun x => by
    obtain ⟨h1, h2⟩ := hc x
    rw [h1, h2]
    exact dce_summand_reEdge_eq2 G β J S A B F P HF HP x.1.1 x.1.2 x.2.1 x.2.2
  rw [tsum_congr hpt]
  rw [Summable.tsum_finsetSum (fun X _ => summable_sum fun Y _ => hterm X Y)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Summable.tsum_finsetSum (fun Y _ => hterm X Y)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← tsum_mul_tsum_of_summable_norm (f := inTerm G β J S X Y F)
    (g := outTerm2 G β J S (A ∆ X) (B ∆ Y) P)
    (summable_norm_inTerm G β J S X Y F)
    (summable_norm_outTerm2 G β J S (A ∆ X) (B ∆ Y) P), inSum_eq_tsum_inTerm]
  rfl

/-! ## B. Vanishing of the mixed terms -/

open Classical in
lemma inSum_eq_zero_left (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop)
    (hX : ¬ X ⊆ S) : inSum G β J S X Y F = 0 := by
  unfold inSum
  refine (tsum_congr fun a => ?_).trans tsum_zero
  rw [ite_eq_right (fun h => hX (by rw [← h]; exact sources_aFull_subset G S a.1)), zero_mul,
    zero_mul]

open Classical in
lemma inSum_eq_zero_right (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop)
    (hY : ¬ Y ⊆ S) : inSum G β J S X Y F = 0 := by
  unfold inSum
  refine (tsum_congr fun a => ?_).trans tsum_zero
  have h2 : (if Sharpness.sources G (ofEdgeFun G (aFull G S a.2)) = Y
      then weight G β J (ofEdgeFun G (aFull G S a.2)) else 0) = 0 :=
    ite_eq_right (fun h => hY (by rw [← h]; exact sources_aFull_subset G S a.2))
  rw [h2, mul_zero, zero_mul]

/-- Under a no-crossing event, an outside part carries current only on edges inside `Sᶜ`. -/
lemma bFull_edgeInside_compl {S : Finset V} {P : Current V → Prop}
    (hnc : ∀ m, P m → NoCrossing G m S) {b₁ b₂ : OutCur G S}
    (hP : P (fun e => ofEdgeFun G (bFull G S b₁) e + ofEdgeFun G (bFull G S b₂) e))
    (i : ↥G.edgeFinset) (hi : 1 ≤ bFull G S b₁ i ∨ 1 ≤ bFull G S b₂ i) :
    edgeInside Sᶜ (i : Sym2 V) := by
  have hni : ¬ isIn G S i := fun h => by
    unfold bFull at hi; rw [dite_eq_left h, dite_eq_left h] at hi; omega
  have hm : 1 ≤ (fun e => ofEdgeFun G (bFull G S b₁) e + ofEdgeFun G (bFull G S b₂) e)
      (i : Sym2 V) := by
    show 1 ≤ ofEdgeFun G (bFull G S b₁) (i : Sym2 V) + ofEdgeFun G (bFull G S b₂) (i : Sym2 V)
    unfold ofEdgeFun; rw [dite_eq_left i.2, dite_eq_left i.2]
    change 1 ≤ bFull G S b₁ i + bFull G S b₂ i
    omega
  rcases hnc _ hP _ i.2 hm with h | h
  · exact absurd h hni
  · exact h

open Classical in
lemma outSum2_eq_zero_left (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) (P : Current V → Prop)
    (hnc : ∀ m, P m → NoCrossing G m S) (hC : C ⊆ S) (hne : C ≠ ∅) :
    outSum2 G β J S C D P = 0 := by
  unfold outSum2
  refine (tsum_congr fun b => ?_).trans tsum_zero
  unfold outTerm2 outTerm
  by_cases hP : P (fun e => ofEdgeFun G (bFull G S b.1) e + ofEdgeFun G (bFull G S b.2) e)
  · have hsub := sources_bFull_subset_compl G S b.1 fun i hi =>
      bFull_edgeInside_compl G hnc hP i (Or.inl hi)
    rw [ite_eq_right (fun h => hne ?_), zero_mul, zero_mul]
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact Finset.mem_compl.mp (hsub (by rw [h]; exact hz)) (hC hz)
  · rw [ite_eq_right hP, mul_zero]

open Classical in
lemma outSum2_eq_zero_right (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) (P : Current V → Prop)
    (hnc : ∀ m, P m → NoCrossing G m S) (hD : D ⊆ S) (hne : D ≠ ∅) :
    outSum2 G β J S C D P = 0 := by
  unfold outSum2
  refine (tsum_congr fun b => ?_).trans tsum_zero
  unfold outTerm2 outTerm
  by_cases hP : P (fun e => ofEdgeFun G (bFull G S b.1) e + ofEdgeFun G (bFull G S b.2) e)
  · have hsub := sources_bFull_subset_compl G S b.2 fun i hi =>
      bFull_edgeInside_compl G hnc hP i (Or.inr hi)
    have h2 : (if Sharpness.sources G (ofEdgeFun G (bFull G S b.2)) = D
        then weight G β J (ofEdgeFun G (bFull G S b.2)) else 0) = 0 := by
      refine ite_eq_right fun h => hne ?_
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact Finset.mem_compl.mp (hsub (by rw [h]; exact hz)) (hD hz)
    rw [h2, mul_zero, zero_mul]
  · rw [ite_eq_right hP, mul_zero]

omit [Fintype V] in
lemma symmDiff_subset_of_subset {A X S : Finset V} (hA : A ⊆ S) (hX : X ⊆ S) : A ∆ X ⊆ S :=
  le_trans symmDiff_le_sup (sup_le hA hX)

open Classical in
/-- **Nested cluster conditioning (0 Props):** if `F` reads only the edges inside `S`, `P` reads
only the edges not inside `S` and forces no crossing of `∂S`, and `A, B ⊆ S`, then
`Z^{A,B}[F ∧ P] = Z_in^{A,B}[F] · Z_out^{∅,∅}[P]`. -/
theorem dce_and_out_eq (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V) (F P : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m'))
    (HP : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, ¬ edgeInside S e → m e = m' e) →
      (P m ↔ P m'))
    (hnc : ∀ m, P m → NoCrossing G m S) (hA : A ⊆ S) (hB : B ⊆ S) :
    doubleCurrentEventSum G β J A B (fun m => F m ∧ P m) =
      inSum G β J S A B F * outSum2 G β J S ∅ ∅ P := by
  rw [dce_eq_sum_inSum_outSum2 G β J S A B F P HF HP]
  have hzX : ∀ X Y : Finset V, X ≠ A →
      inSum G β J S X Y F * outSum2 G β J S (A ∆ X) (B ∆ Y) P = 0 := fun X Y hXA => by
    by_cases hX : X ⊆ S
    · rw [outSum2_eq_zero_left G β J S _ _ P hnc (symmDiff_subset_of_subset hA hX)
        (fun h => hXA ((symmDiff_eq_empty_iff A X).mp h).symm), mul_zero]
    · rw [inSum_eq_zero_left G β J S X Y F hX, zero_mul]
  have hzY : ∀ Y : Finset V, Y ≠ B →
      inSum G β J S A Y F * outSum2 G β J S (A ∆ A) (B ∆ Y) P = 0 := fun Y hYB => by
    by_cases hY : Y ⊆ S
    · rw [outSum2_eq_zero_right G β J S _ _ P hnc (symmDiff_subset_of_subset hB hY)
        (fun h => hYB ((symmDiff_eq_empty_iff B Y).mp h).symm), mul_zero]
    · rw [inSum_eq_zero_right G β J S A Y F hY, zero_mul]
  rw [Finset.sum_eq_single A (fun X _ hX => Finset.sum_eq_zero fun Y _ => hzX X Y hX)
      (fun h => absurd (Finset.mem_univ A) h),
    Finset.sum_eq_single B (fun Y _ hY => hzY Y hY) (fun h => absurd (Finset.mem_univ B) h),
    symmDiff_self, symmDiff_self]
  rfl

/-! ## C. The cluster bridge for the `k = 2` connection -/

/-- Under no crossing of `∂S`, a connection starting in `S` stays inside `S`. -/
lemma connIn_of_noCrossing {m : Current V} {S : Finset V} (hnc : NoCrossing G m S) {a b : V}
    (ha : a ∈ S) (h : CurrentConnected G m a b) : ConnIn G S m a b ∧ b ∈ S := by
  classical
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨SimpleGraph.Reachable.refl _, ha⟩
  | @cons a c b hadj p ih =>
    rw [currentSubgraph_adj] at hadj
    have he : s(a, c) ∈ G.edgeFinset := by rw [SimpleGraph.mem_edgeFinset]; exact hadj.1
    have hc : c ∈ S := by
      rcases hnc _ he hadj.2 with h | h
      · exact h c (Sym2.mem_mk_right a c)
      · exact absurd ha (Finset.mem_compl.mp (h a (Sym2.mem_mk_left a c)))
    have hin : edgeInside S s(a, c) := by
      intro z hz
      rw [Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hc
    obtain ⟨h1, h2⟩ := ih hc
    refine ⟨SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) h1, h2⟩
    rw [currentSubgraph_adj]
    refine ⟨hadj.1, ?_⟩
    unfold restrictCurrent
    rw [ite_eq_left hin]
    exact hadj.2

/-- `ConnIn S` reads only the edges inside `S`. -/
lemma connIn_congr_inside (S : Finset V) (a b : V) (m m' : Current V)
    (h : ∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) :
    ConnIn G S m a b ↔ ConnIn G S m' a b := by
  classical
  unfold ConnIn
  refine currentConnected_congr_edges G (fun e he => ?_) a b
  unfold restrictCurrent
  by_cases hS : edgeInside S e
  · rw [ite_eq_left hS, ite_eq_left hS]; exact h e he hS
  · rw [ite_eq_right hS, ite_eq_right hS]

open Classical in
/-- **Cluster bridge (0 Props):** for `v ∉ S ∋ x, u, y`,
`Z^{xu,uy}[u ↔ w ∧ V ∖ C(v) = S] · Z_{J|S}(∅)² = Z_{J|S}^{xu,uy}[u ↔ w] · μ_v(S)`. -/
theorem dce_conn_cluster_bridge (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x u y v w : V)
    (hv : v ∉ S) (hx : x ∈ S) (hu : u ∈ S) (hy : y ∈ S) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w ∧ notConnComp G m v = S) *
        currentSum G β (couplingIn J S) ∅ ^ 2 =
      doubleCurrentEventSum G β (couplingIn J S) (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w) * mpMu G β J v S := by
  have HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (ConnIn G S m u w ↔ ConnIn G S m' u w) := fun m m' h => connIn_congr_inside G S u w m m' h
  have HT : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      ((fun _ : Current V => True) m ↔ (fun _ : Current V => True) m') := fun _ _ _ => Iff.rfl
  have HP : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, ¬ edgeInside S e → m e = m' e) →
      (notConnComp G m v = S ↔ notConnComp G m' v = S) := fun m m' hagree =>
    ⟨fun hm => notConnComp_congr G m m' S v hv hm hagree,
      fun hm' => notConnComp_congr G m' m S v hv hm' fun i hi hni => (hagree i hi hni).symm⟩
  have hnc : ∀ m, notConnComp G m v = S → NoCrossing G m S := fun m hm =>
    noCrossing_of_event G m S v hv hm
  have hA : pairSrc x u ⊆ S := pairSrc_subset_ws hx hu
  have hB : pairSrc u y ⊆ S := pairSrc_subset_ws hu hy
  -- the left side, with `u ↔ w` replaced by the inside connection
  have hL : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w ∧ notConnComp G m v = S) =
      inSum G β J S (pairSrc x u) (pairSrc u y) (fun m => ConnIn G S m u w) *
        outSum2 G β J S ∅ ∅ (fun m => notConnComp G m v = S) := by
    have hiff : ∀ m, (CurrentConnected G m u w ∧ notConnComp G m v = S) ↔
        (ConnIn G S m u w ∧ notConnComp G m v = S) := fun m =>
      ⟨fun h => ⟨(connIn_of_noCrossing G (hnc m h.2) hu h.1).1, h.2⟩,
        fun h => ⟨connIn_imp_conn G h.1, h.2⟩⟩
    rw [← dce_and_out_eq G β J S _ _ _ _ HF HP hnc hA hB]
    convert dce_congr_ws G β J (pairSrc x u) (pairSrc u y) hiff
  have hMu : mpMu G β J v S =
      inSum G β J S ∅ ∅ (fun _ => True) * outSum2 G β J S ∅ ∅ (fun m => notConnComp G m v = S) := by
    unfold mpMu
    have hiff : ∀ m, notConnComp G m v = S ↔ (True ∧ notConnComp G m v = S) := fun m =>
      ⟨fun h => ⟨trivial, h⟩, fun h => h.2⟩
    rw [← dce_and_out_eq G β J S ∅ ∅ _ _ HT HP hnc (Finset.empty_subset S) (Finset.empty_subset S)]
    convert dce_congr_ws G β J ∅ ∅ hiff
  have hR : doubleCurrentEventSum G β (couplingIn J S) (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w) =
      inSum G β J S (pairSrc x u) (pairSrc u y) (fun m => ConnIn G S m u w) := by
    rw [← dce_couplingIn_connIn_eq G β J S _ _ u w]
    convert dce_couplingIn_eq_inSum G β J S (pairSrc x u) (pairSrc u y) _ HF
  have hZ : currentSum G β (couplingIn J S) ∅ ^ 2 = inSum G β J S ∅ ∅ (fun _ => True) := by
    rw [sq, ← dce_true_ws G β (couplingIn J S) ∅ ∅]
    convert dce_couplingIn_eq_inSum G β J S ∅ ∅ _ HT
  rw [hL, hMu, hR, hZ]
  ring

/-! ## D. The exact `k = 3` identity and the reduction -/

/-- `S` holds the sources `x, u, y` and the `k = 2` point `w`. -/
def K3Good (S : Finset V) (x u y w : V) : Prop := x ∈ S ∧ u ∈ S ∧ y ∈ S ∧ w ∈ S

instance (S : Finset V) (x u y w : V) : Decidable (K3Good S x u y w) := by
  unfold K3Good; infer_instance

/-- The normalized `k = 2` slack of the restricted coupling `J|S`. -/
noncomputable def k2SlackRestr (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x u y w : V) : ℝ :=
  k3SlackSum G β (couplingIn J S) x u y w / currentSum G β (couplingIn J S) ∅ ^ 2

lemma mpK2B_eq_zero_of_not_good (β : ℝ) (J : Sym2 V → ℝ) {S : Finset V} {x u y w : V}
    (h : ¬ K3Good S x u y w) : mpK2B G β J S x u y w = 0 := by
  unfold K3Good at h
  unfold mpK2B mpG
  by_cases hx : x ∈ S <;> by_cases hu : u ∈ S <;> by_cases hy : y ∈ S <;> by_cases hw : w ∈ S <;>
    simp_all

lemma mpK2B_eq_of_good (β : ℝ) (J : Sym2 V → ℝ) {S : Finset V} {x u y w : V}
    (h : K3Good S x u y w) :
    mpK2B G β J S x u y w =
      twoPt G β (couplingIn J S) x u * twoPt G β (couplingIn J S) u w *
          twoPt G β (couplingIn J S) w y +
        twoPt G β (couplingIn J S) x w * twoPt G β (couplingIn J S) w u *
          twoPt G β (couplingIn J S) u y := by
  obtain ⟨hx, hu, hy, hw⟩ := h
  unfold mpK2B mpG
  simp [hx, hu, hy, hw]

open Classical in
/-- **One cluster of `v` (0 Props):** the `u ↔ w, u ↮ v` connection on `{V ∖ C(v) = S}` is
`μ_v(S) (k2b_S(w) - s(J|S)/Z_{J|S}(∅)²)` when `S` holds `x, u, y, w`, and `0` otherwise. -/
theorem dce_conn_out_eq (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V) (x u y v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => (CurrentConnected G m u w ∧ ¬ CurrentConnected G m v u) ∧
          notConnComp G m v = S) =
      if K3Good S x u y w then
        mpMu G β J v S * (mpK2B G β J S x u y w - k2SlackRestr G β J S x u y w)
      else 0 := by
  by_cases hvS : v ∈ S
  · -- `v ∉ V ∖ C(v)`: both sides vanish
    have h0 : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => (CurrentConnected G m u w ∧ ¬ CurrentConnected G m v u) ∧
          notConnComp G m v = S) = 0 :=
      mp_dce_eq_zero G β J _ _ _ fun m h => mp_not_mem_notConnComp_self G m v (h.2 ▸ hvS)
    rw [h0, mpMu_of_mem G β J hvS]
    split_ifs <;> ring
  by_cases hg : K3Good S x u y w
  · obtain ⟨hx, hu, hy, hw⟩ := hg
    rw [ite_eq_left ⟨hx, hu, hy, hw⟩]
    have hev : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => (CurrentConnected G m u w ∧ ¬ CurrentConnected G m v u) ∧
          notConnComp G m v = S) =
        doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected G m u w ∧ notConnComp G m v = S) :=
      dce_congr_ws G β J _ _ fun m =>
        ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by
          have := h.2 ▸ hu
          rwa [mem_notConnComp] at this⟩, h.2⟩⟩
    have hbr := dce_conn_cluster_bridge G β J S x u y v w hvS hx hu hy
    have hsl := k3SlackSum_eq G β (couplingIn J S) x u y w
    have hZ : 0 < currentSum G β (couplingIn J S) ∅ ^ 2 :=
      pow_pos (currentSum_empty_pos G β (couplingIn J S)) 2
    have hD : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
          (fun m => CurrentConnected G m u w ∧ notConnComp G m v = S) =
        doubleCurrentEventSum G β (couplingIn J S) (pairSrc x u) (pairSrc u y)
            (fun m => CurrentConnected G m u w) * mpMu G β J v S /
          currentSum G β (couplingIn J S) ∅ ^ 2 := by
      rw [eq_div_iff hZ.ne', hbr]
    rw [hev, mpK2B_eq_of_good G β J ⟨hx, hu, hy, hw⟩, hD]
    unfold k2SlackRestr
    have hZ0 : currentSum G β (couplingIn J S) ∅ ≠ 0 := (currentSum_empty_pos G β _).ne'
    rw [hsl]
    field_simp
    ring
  · rw [ite_eq_right hg]
    rw [dce_add_sourceConn_ws G β J (pairSrc u y) x u, doubleCurrentEventSum_swap,
      dce_add_sourceConn_ws G β J _ u y]
    refine mp_dce_eq_zero G β J _ _ _ fun m h => ?_
    obtain ⟨⟨⟨⟨huw, hvu⟩, hR⟩, hxu⟩, huy⟩ := h
    have hnc := noCrossing_of_event G m S v hvS hR
    have hu : u ∈ S := by rw [← hR, mem_notConnComp]; exact hvu
    exact hg ⟨(connIn_of_noCrossing G hnc hu (CurrentConnected.symm G hxu)).2, hu,
      (connIn_of_noCrossing G hnc hu huy).2, (connIn_of_noCrossing G hnc hu huw).2⟩

open Classical in
/-- **Exact `k = 3` identity (0 Props):** with `D` the #149 cluster majorant and `s(J)` the
`k = 2` slack at `w`,
`Z^{xu,uy}[u ↔ v ∧ u ↔ w] = D - (s(J) - Σ_{S ∋ x,u,y,w} μ_v(S) s(J|S) / Z_{J|S}(∅)²)`. -/
theorem dce_k3_eq_majorant_sub (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) :
    doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      mpK3Majorant G β J x y u v w -
        (k3SlackSum G β J x u y w -
          ∑ S : Finset V, if K3Good S x u y w then
            mpMu G β J v S * k2SlackRestr G β J S x u y w else 0) := by
  have hsplit := dce_split_ws G β J (pairSrc x u) (pairSrc u y)
    (fun m => CurrentConnected G m u w) (fun m => CurrentConnected G m v u)
  have hk3 : doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u w) =
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => CurrentConnected G m u w ∧ CurrentConnected G m v u) :=
    dce_congr_ws G β J _ _ fun m =>
      ⟨fun h => ⟨h.2, CurrentConnected.symm G h.1⟩, fun h => ⟨CurrentConnected.symm G h.2, h.1⟩⟩
  have hpart := mp_dce_partition G β J (pairSrc x u) (pairSrc u y)
    (fun m => CurrentConnected G m u w ∧ ¬ CurrentConnected G m v u) v
  have hterm : ∀ S : Finset V,
      doubleCurrentEventSum G β J (pairSrc x u) (pairSrc u y)
        (fun m => (CurrentConnected G m u w ∧ ¬ CurrentConnected G m v u) ∧
          notConnComp G m v = S) =
      (if K3Good S x u y w then mpMu G β J v S * mpK2B G β J S x u y w else 0) -
        (if K3Good S x u y w then mpMu G β J v S * k2SlackRestr G β J S x u y w else 0) :=
    fun S => by
      rw [dce_conn_out_eq G β J S x u y v w]
      split_ifs <;> ring
  have hK2B : ∑ S : Finset V, mpK2B G β J S x u y w * mpMu G β J v S =
      ∑ S : Finset V, if K3Good S x u y w then mpMu G β J v S * mpK2B G β J S x u y w
        else 0 := by
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hg : K3Good S x u y w
    · rw [ite_eq_left hg]; ring
    · rw [ite_eq_right hg, mpK2B_eq_zero_of_not_good G β J hg, zero_mul]
  have hsl := k3SlackSum_eq G β J x u y w
  rw [hk3]
  unfold mpK3Majorant
  rw [hK2B, hsl]
  simp_rw [hterm] at hpart
  rw [Finset.sum_sub_distrib] at hpart
  linarith

/-! ## E. The named Prop and the reduction -/

/-- **Averaged slack inequality (per instance):** removing the cluster of `v` does not increase the
`k = 2` slack at `w` on average, `Σ_{S ∋ x,u,y,w} μ_v(S) s(J|S) / Z_{J|S}(∅)² ≤ s(J)`. -/
def K2SlackClusterAvg (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) : Prop :=
  (∑ S : Finset V, if K3Good S x u y w then mpMu G β J v S * k2SlackRestr G β J S x u y w
    else 0) ≤ k3SlackSum G β J x u y w

open Classical in
/-- **#149's `K3ClusterSlack` is exactly the averaged slack inequality (0 Props).** -/
theorem k3ClusterSlack_iff_avg (β : ℝ) (J : Sym2 V → ℝ) (x y u v w : V) :
    K3ClusterSlack G β J x y u v w ↔ K2SlackClusterAvg G β J x y u v w := by
  unfold K3ClusterSlack K2SlackClusterAvg
  rw [dce_k3_eq_majorant_sub G β J x y u v w]
  constructor <;> intro h <;> linarith

end FiniteGraph

/-- **Named Prop (P35-C20c): the `k = 2` slack is monotone under vertex restriction.** On every
finite ferromagnetic graph, for every vertex set `T` holding `x, u, y, w`, the normalized slack
`s(J) / Z_J(∅)²`, with
`s(J) = Z_J(∅)² (G_{xu} G_{uw} G_{wy} + G_{xw} G_{wu} G_{uy}) - Z_J^{xu,uy}[u ↔ w]`,
does not increase when `J` is replaced by `J|T` (cross-multiplied form). -/
def K2SlackRestrictMono : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (x u y w : W) (T : Finset W), x ∈ T → u ∈ T → y ∈ T → w ∈ T →
      k3SlackSum H β (couplingIn J T) x u y w * currentSum H β J ∅ ^ 2 ≤
        k3SlackSum H β J x u y w * currentSum H β (couplingIn J T) ∅ ^ 2

section Reduction

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
/-- **Pointwise monotonicity gives the averaged inequality (0 Props beyond the named Prop).** -/
theorem k2SlackClusterAvg_of_restrictMono (hM : K2SlackRestrictMono) {β : ℝ} (hβ : 0 ≤ β)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y u v w : V) :
    K2SlackClusterAvg G β J x y u v w := by
  unfold K2SlackClusterAvg
  have hZ : 0 < currentSum G β J ∅ ^ 2 := pow_pos (currentSum_empty_pos G β J) 2
  have hs0 := k3SlackSum_nonneg G hβ hJ x u y w
  have hle : ∀ S : Finset V, (if K3Good S x u y w then
      mpMu G β J v S * k2SlackRestr G β J S x u y w else 0) ≤
      mpMu G β J v S * (k3SlackSum G β J x u y w / currentSum G β J ∅ ^ 2) := fun S => by
    have hmu := mpMu_nonneg G hβ hJ v S
    by_cases hg : K3Good S x u y w
    · rw [ite_eq_left hg]
      refine mul_le_mul_of_nonneg_left ?_ hmu
      obtain ⟨hx, hu, hy, hw⟩ := hg
      have h := hM V G β J hβ hJ x u y w S hx hu hy hw
      have hZS : 0 < currentSum G β (couplingIn J S) ∅ ^ 2 :=
        pow_pos (currentSum_empty_pos G β (couplingIn J S)) 2
      unfold k2SlackRestr
      rw [div_le_div_iff₀ hZS hZ]
      exact h
    · rw [ite_eq_right hg]
      exact mul_nonneg hmu (div_nonneg hs0 hZ.le)
  calc _ ≤ ∑ S : Finset V, mpMu G β J v S * (k3SlackSum G β J x u y w /
        currentSum G β J ∅ ^ 2) := Finset.sum_le_sum fun S _ => hle S
    _ = k3SlackSum G β J x u y w := by
      rw [← Finset.sum_mul, mp_sum_mpMu]
      exact mul_div_cancel₀ _ hZ.ne'

/-- **Core 2 with constant `1` from the `k = 2` named Prop:** `K2SlackRestrictMono` gives
`K3Perm6Bound 1`, through #149's `K3ClusterSlack` on every finite ferromagnetic graph. -/
theorem k3Perm6Bound_one_of_slackRestrictMono (hM : K2SlackRestrictMono) : K3Perm6Bound 1 :=
  k3Perm6Bound_one_of_clusterSlack fun _ _ _ H _ β J hβ hJ x y u v w =>
    (k3ClusterSlack_iff_avg H β J x y u v w).mpr
      (k2SlackClusterAvg_of_restrictMono H hM hβ hJ x y u v w)

/-- **Core 2 for any constant `C₃ ≥ 1` from the `k = 2` named Prop.** -/
theorem k3Perm6Bound_of_slackRestrictMono (hM : K2SlackRestrictMono) {C : ℝ} (hC : 1 ≤ C) :
    K3Perm6Bound C :=
  K3Perm6Bound.mono hC (k3Perm6Bound_one_of_slackRestrictMono hM)

/-- **`K3CovExcess 1` (the #156 form of Core 2) from the `k = 2` named Prop.** -/
theorem k3CovExcess_of_slackRestrictMono (hM : K2SlackRestrictMono) : K3CovExcess 1 :=
  k3CovExcess_of_perm6Bound (k3Perm6Bound_one_of_slackRestrictMono hM)

end Reduction

end Triviality
end Ising
end StatMech
