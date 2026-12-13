/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCK2AndQuantitativeSubgraph
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAdaptiveBubbleBlocks

/-!
# Shell first-moment closure from double-current source monotonicity (P35-C17b)

One named hypothesis, `DoubleCurrentSourceMono`: on every finite ferromagnetic graph, for every
event `F` increasing in the trace of the summed current and every source set `B`,

  `Z^{A,∅}[F] · Z(B) ≤ Z^{A,B}[F] · Z(∅)`.

(Single currents are not monotone in their sources; the double-current statement held with no
violation in exact brute force over all small cases tried, and its reverse fails.)

## (a) Restricted connections (M2)

`dce_connIn_ge`: for `S ⊆ V`,
`Z^{A,∅}[a ↔_S b] ≥ Z(A ∆ ab) Z₀ G_S(a,b)`, where `↔_S` uses only edges inside `S` and
`G_S` is the two-point function of the coupling restricted to `S`. Proof: split the current
into its inside and outside parts (`dce_eq_sum_inSum_outSum`, exact), apply the Prop to the
graph with coupling `J|S`, switch inside, and re-index.

## (b) Exact finite-graph shell lower bound

`dce_shell_lower`: with (M1) `dce_sourceMono_pairSrc` (drop the source pair `ux₂` at the price
`G(u,x₂)`) and Bonferroni,

  `Z^{x₁u,ux₂}[u ↔_S v ∧ v ↔_T x₁]
    ≥ Z₀² G(u,x₂) (G(x₁,v)G(u,v) - G(x₁,v)(G - G_S)(u,v) - (G - G_T)(x₁,v) G(u,v))`.

No `ErrPair` term appears.

## (c) Box form

`box_shellFirstMoment_ge`: at `β_c(4)` on `B_n`, with `S` the ball `B(u,r₂)` and `T` the
outside of `B(u,r₁)`, the pair event forces a shell crossing (`ivShellCrosses_of_pairEvent`),
and the quantitative subgraph bounds of P35-C16b give, under the Harnack comparisons,

  `(a² Σ_W G(u,v)² - 2 a δ Σ_W G(u,v)) Z_u[1] ≤ Z_u[N^{sh}_W]`,
  `a = c_H - C₂ M / r₁`, `δ = M_H C₁ / r₂`.

The transfer to the adaptive blocks `T_adapt` at `β = B(W_j)` is not done here.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section FiniteGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An event of a current that is increasing in its trace: if every edge open in `m` is open
in `m'`, then `F m → F m'`. -/
def TraceMonotone (F : Current V → Prop) : Prop :=
  ∀ m m' : Current V, (∀ e, 1 ≤ m e → 1 ≤ m' e) → F m → F m'

/-- `a ↔ b` using only edges with both ends in `S`. -/
def ConnIn (S : Finset V) (m : Current V) (a b : V) : Prop :=
  CurrentConnected G (restrictCurrent (edgeInside S) m) a b

omit [DecidableEq V] in
lemma currentConnected_congr_edges {m m' : Current V} (h : ∀ e ∈ G.edgeFinset, m e = m' e)
    (x y : V) : CurrentConnected G m x y ↔ CurrentConnected G m' x y := by
  classical
  have : currentSubgraph G m = currentSubgraph G m' := by
    ext a b
    rw [currentSubgraph_adj, currentSubgraph_adj]
    constructor
    · rintro ⟨hab, hm⟩
      exact ⟨hab, (h _ (SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet G).2 hab))) ▸ hm⟩
    · rintro ⟨hab, hm⟩
      exact ⟨hab,
        (h _ (SimpleGraph.mem_edgeFinset.2 ((SimpleGraph.mem_edgeSet G).2 hab))).symm ▸ hm⟩
  unfold CurrentConnected; rw [this]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma connected_mono_trace {m m' : Current V} (h : ∀ e, 1 ≤ m e → 1 ≤ m' e) {x y : V}
    (hc : CurrentConnected G m x y) : CurrentConnected G m' x y :=
  hc.mono fun a b hab => by
    rw [currentSubgraph_adj] at hab ⊢
    exact ⟨hab.1, h _ hab.2⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma connIn_traceMonotone (S : Finset V) (a b : V) :
    TraceMonotone (fun m => ConnIn G S m a b) := by
  classical
  intro m m' h hc
  refine connected_mono_trace G (fun e he => ?_) hc
  unfold restrictCurrent at he ⊢
  by_cases hS : edgeInside S e
  · simp only [hS, ite_true] at he ⊢; exact h e he
  · simp [hS] at he

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma connIn_imp_conn {S : Finset V} {m : Current V} {a b : V} (h : ConnIn G S m a b) :
    CurrentConnected G m a b := by
  classical
  refine connected_mono_trace G (fun e he => ?_) h
  unfold restrictCurrent at he
  split_ifs at he <;> omega

/-! ### The named Prop -/

/-- **Named Prop (P35-C17b): source monotonicity of double random currents.** On every finite
ferromagnetic graph, for all source sets `A, B` and every event `F` increasing in the trace of
`n₁ + n₂`, `P^{A,B}[F] ≥ P^{A,∅}[F]`, i.e.
`Z^{A,∅}[F] · Z(B) ≤ Z^{A,B}[F] · Z(∅)`. -/
def DoubleCurrentSourceMono : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (β : ℝ) (J : Sym2 W → ℝ), 0 ≤ β → (∀ e ∈ H.edgeFinset, 0 ≤ J e) →
    ∀ (A B : Finset W) (F : Current W → Prop) [DecidablePred F], TraceMonotone F →
      doubleCurrentEventSum H β J A ∅ F * currentSum H β J B ≤
        doubleCurrentEventSum H β J A B F * currentSum H β J ∅


/-! ### M1: adding a source pair to the second current -/

/-- **(M1) from source monotonicity:** `G(x,y) Z^{A,∅}[F] ≤ Z^{A,xy}[F]` for `F` increasing. -/
theorem dce_sourceMono_pairSrc (hSM : DoubleCurrentSourceMono) {β : ℝ} (hβ : 0 ≤ β)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (x y : V)
    (F : Current V → Prop) [DecidablePred F] (hF : TraceMonotone F) :
    twoPt G β J x y * doubleCurrentEventSum G β J A ∅ F ≤
      doubleCurrentEventSum G β J A (pairSrc x y) F := by
  have h := hSM V G β J hβ hJ A (pairSrc x y) F hF
  have hZ := currentSum_empty_pos G β J
  unfold twoPt
  rw [current_representation, div_mul_eq_mul_div, div_le_iff₀ hZ]
  linarith [h]

/-! ### Bonferroni on the support of a source pair -/

open Classical in
/-- **Bonferroni:** if, whenever `x ↔ y`, both `P` and `Q` imply `R`, then
`Z^{xy,B}[P] + Z^{xy,B}[Q] - Z^{xy,B}[R] ≤ Z^{xy,B}[P ∧ Q]`
(`∂n₁ = {x,y}` forces `x ↔ y` on the support). -/
theorem dce_bonferroni_pairSrc {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x y : V) (B : Finset V)
    (P Q R : Current V → Prop)
    (hP : ∀ m, CurrentConnected G m x y → P m → R m)
    (hQ : ∀ m, CurrentConnected G m x y → Q m → R m) :
    doubleCurrentEventSum G β J (pairSrc x y) B P +
        doubleCurrentEventSum G β J (pairSrc x y) B Q -
        doubleCurrentEventSum G β J (pairSrc x y) B R ≤
      doubleCurrentEventSum G β J (pairSrc x y) B (fun m => P m ∧ Q m) := by
  unfold doubleCurrentEventSum
  have sP := summable_doubleCurrentEvent G β J (pairSrc x y) B P
  have sQ := summable_doubleCurrentEvent G β J (pairSrc x y) B Q
  have sR := summable_doubleCurrentEvent G β J (pairSrc x y) B R
  have sPQ := summable_doubleCurrentEvent G β J (pairSrc x y) B (fun m => P m ∧ Q m)
  rw [← sP.tsum_add sQ, ← (sP.add sQ).tsum_sub sR]
  refine ((sP.add sQ).sub sR).tsum_le_tsum (fun pq => ?_) sPQ
  have hW : 0 ≤ (if Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x y
        then weight G β J (ofEdgeFun G pq.1) else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B
        then weight G β J (ofEdgeFun G pq.2) else 0) := by
    refine mul_nonneg ?_ ?_ <;>
      (split_ifs <;> first | exact weight_nonneg_of_ferro G hβ hJ _ | exact le_rfl)
  by_cases hs : Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x y
  · have hc := currentConnected_of_sources_pairSrc G pq.1 pq.2 hs
    set W := (if Sharpness.sources G (ofEdgeFun G pq.1) = pairSrc x y
        then weight G β J (ofEdgeFun G pq.1) else 0) *
      (if Sharpness.sources G (ofEdgeFun G pq.2) = B
        then weight G β J (ofEdgeFun G pq.2) else 0) with hWdef
    by_cases p : P (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) <;>
      by_cases q : Q (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e)
    · simp [p, q, hP _ hc p]
    · simp [p, q, hP _ hc p]
    · simp [p, q, hQ _ hc q]
    · simp only [p, q, ite_false, and_false, mul_zero, zero_add]
      split_ifs <;> linarith
  · simp [hs]

/-! ### Splitting a double current into its parts inside and outside `S` -/

open Classical in
/-- The part of a double-current sum carried by the edges inside `S`. -/
noncomputable def inSum (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V) (F : Current V → Prop) :
    ℝ :=
  ∑' a : ({i : ↥G.edgeFinset // isIn G S i} → ℕ) × ({i : ↥G.edgeFinset // isIn G S i} → ℕ),
    (if Sharpness.sources G (ofEdgeFun G (aFull G S a.1)) = A
      then weight G β J (ofEdgeFun G (aFull G S a.1)) else 0) *
    (if Sharpness.sources G (ofEdgeFun G (aFull G S a.2)) = B
      then weight G β J (ofEdgeFun G (aFull G S a.2)) else 0) *
    (if F (fun e => ofEdgeFun G (aFull G S a.1) e + ofEdgeFun G (aFull G S a.2) e) then 1 else 0)

/-- The single-current sum over the edges not inside `S`, with sources `A`. -/
noncomputable def outSum (β : ℝ) (J : Sym2 V → ℝ) (S A : Finset V) : ℝ :=
  ∑' b : {i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ,
    if Sharpness.sources G (ofEdgeFun G (bFull G S b)) = A
      then weight G β J (ofEdgeFun G (bFull G S b)) else 0

lemma sum_ite_symmDiff_split (s t A : Finset V) (a b : ℝ) :
    ∑ X : Finset V, (if s = X then a else 0) * (if t = A ∆ X then b else 0) =
      if s ∆ t = A then a * b else 0 := by
  rw [Finset.sum_eq_single s (fun X _ hX => by rw [ite_eq_right (Ne.symm hX), zero_mul])
    (fun h => absurd (Finset.mem_univ s) h), ite_eq_left rfl]
  have : t = A ∆ s ↔ s ∆ t = A := by
    constructor
    · rintro rfl; rw [symmDiff_comm A s, symmDiff_symmDiff_cancel_left]
    · rintro rfl; rw [symmDiff_comm s t, symmDiff_symmDiff_cancel_right]
  by_cases h : s ∆ t = A
  · rw [ite_eq_left (this.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h, mul_zero]

private lemma norm_ite_le (P : Prop) [Decidable P] (w : ℝ) : ‖(if P then w else 0)‖ ≤ ‖w‖ := by
  split_ifs <;> simp

private lemma norm_ite_one_le (P : Prop) [Decidable P] : ‖(if P then (1 : ℝ) else 0)‖ ≤ 1 := by
  split_ifs <;> simp

private lemma summable_norm_mul_pair {ι κ : Type*} {f : ι → ℝ} {g : κ → ℝ}
    (hf : Summable fun i => ‖f i‖) (hg : Summable fun k => ‖g k‖) :
    Summable fun z : ι × κ => ‖f z.1‖ * ‖g z.2‖ :=
  summable_mul_of_summable_norm (f := fun i => ‖f i‖) (g := fun k => ‖g k‖)
    (by simpa using hf) (by simpa using hg)

/-- Inside currents (edges inside `S`). -/
abbrev InCur (S : Finset V) := {i : ↥G.edgeFinset // isIn G S i} → ℕ

/-- Outside currents (edges not inside `S`). -/
abbrev OutCur (S : Finset V) := {i : ↥G.edgeFinset // ¬ isIn G S i} → ℕ

open Classical in
/-- Summand of `inSum`. -/
noncomputable def inTerm (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop)
    (a : InCur G S × InCur G S) : ℝ :=
  (if Sharpness.sources G (ofEdgeFun G (aFull G S a.1)) = X
    then weight G β J (ofEdgeFun G (aFull G S a.1)) else 0) *
  (if Sharpness.sources G (ofEdgeFun G (aFull G S a.2)) = Y
    then weight G β J (ofEdgeFun G (aFull G S a.2)) else 0) *
  (if F (fun e => ofEdgeFun G (aFull G S a.1) e + ofEdgeFun G (aFull G S a.2) e) then 1 else 0)

/-- Summand of `outSum`. -/
noncomputable def outTerm (β : ℝ) (J : Sym2 V → ℝ) (S C : Finset V) (b : OutCur G S) : ℝ :=
  if Sharpness.sources G (ofEdgeFun G (bFull G S b)) = C
    then weight G β J (ofEdgeFun G (bFull G S b)) else 0

open Classical in
lemma inSum_eq_tsum_inTerm (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop) :
    inSum G β J S X Y F = ∑' a, inTerm G β J S X Y F a := rfl

lemma outSum_eq_tsum_outTerm (β : ℝ) (J : Sym2 V → ℝ) (S C : Finset V) :
    outSum G β J S C = ∑' b, outTerm G β J S C b := rfl

open Classical in
lemma norm_inTerm_le (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop)
    (a : InCur G S × InCur G S) :
    ‖inTerm G β J S X Y F a‖ ≤ ‖weight G β J (ofEdgeFun G (aFull G S a.1))‖ *
      ‖weight G β J (ofEdgeFun G (aFull G S a.2))‖ := by
  unfold inTerm
  rw [norm_mul, norm_mul]
  have h1 := norm_ite_le (Sharpness.sources G (ofEdgeFun G (aFull G S a.1)) = X)
    (weight G β J (ofEdgeFun G (aFull G S a.1)))
  have h2 := norm_ite_le (Sharpness.sources G (ofEdgeFun G (aFull G S a.2)) = Y)
    (weight G β J (ofEdgeFun G (aFull G S a.2)))
  have h3 := norm_ite_one_le
    (F (fun e => ofEdgeFun G (aFull G S a.1) e + ofEdgeFun G (aFull G S a.2) e))
  calc _ ≤ ‖weight G β J (ofEdgeFun G (aFull G S a.1))‖ *
        ‖weight G β J (ofEdgeFun G (aFull G S a.2))‖ * 1 := by gcongr
    _ = _ := mul_one _

lemma norm_outTerm_le (β : ℝ) (J : Sym2 V → ℝ) (S C : Finset V) (b : OutCur G S) :
    ‖outTerm G β J S C b‖ ≤ ‖weight G β J (ofEdgeFun G (bFull G S b))‖ :=
  norm_ite_le _ _

open Classical in
lemma summable_norm_inTerm (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop) :
    Summable fun a => ‖inTerm G β J S X Y F a‖ :=
  (summable_norm_mul_pair (summable_norm_weight_aFull G β J S)
    (summable_norm_weight_aFull G β J S)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_inTerm_le G β J S X Y F)

lemma summable_norm_outTerm (β : ℝ) (J : Sym2 V → ℝ) (S C : Finset V) :
    Summable fun b => ‖outTerm G β J S C b‖ :=
  (summable_norm_weight_bFull G β J S).of_nonneg_of_le (fun _ => norm_nonneg _)
    (norm_outTerm_le G β J S C)

lemma summable_norm_outTerm₂ (β : ℝ) (J : Sym2 V → ℝ) (S C D : Finset V) :
    Summable fun b : OutCur G S × OutCur G S =>
      ‖outTerm G β J S C b.1 * outTerm G β J S D b.2‖ := by
  simp_rw [norm_mul]
  exact summable_norm_mul_pair (summable_norm_outTerm G β J S C)
    (summable_norm_outTerm G β J S D) |>.congr fun _ => by simp

open Classical in
/-- The re-assembled current of an inside/outside quadruple. -/
lemma dce_summand_reEdge_eq (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (F : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m'))
    (a₁ a₂ : InCur G S) (b₁ b₂ : OutCur G S) :
    (if Sharpness.sources G (ofEdgeFun G (reEdge G S (a₁, b₁))) = A
        then weight G β J (ofEdgeFun G (reEdge G S (a₁, b₁))) else 0) *
      (if Sharpness.sources G (ofEdgeFun G (reEdge G S (a₂, b₂))) = B
        then weight G β J (ofEdgeFun G (reEdge G S (a₂, b₂))) else 0) *
      (if F (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
          ofEdgeFun G (reEdge G S (a₂, b₂)) e) then 1 else 0) =
    ∑ X : Finset V, ∑ Y : Finset V, inTerm G β J S X Y F (a₁, a₂) *
      (outTerm G β J S (A ∆ X) b₁ * outTerm G β J S (B ∆ Y) b₂) := by
  rw [sources_reEdge_split, sources_reEdge_split, weight_reEdge_split, weight_reEdge_split]
  have hF : F (fun e => ofEdgeFun G (reEdge G S (a₁, b₁)) e +
      ofEdgeFun G (reEdge G S (a₂, b₂)) e) ↔
      F (fun e => ofEdgeFun G (aFull G S a₁) e + ofEdgeFun G (aFull G S a₂) e) := by
    refine HF _ _ fun e he hin => ?_
    have hi : isIn G S ⟨e, he⟩ := hin
    simp only [ofEdgeFun, dite_eq_left he, reEdge_eq_add]
    unfold bFull; rw [dite_eq_left hi, dite_eq_left hi]; simp
  rw [if_congr hF rfl rfl, ← sum_ite_symmDiff_split, ← sum_ite_symmDiff_split,
    Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun Y _ => ?_
  unfold inTerm outTerm
  ring

open Classical in
/-- **Inside/outside split of a double-current sum:** if `F` only reads edges inside `S`,
`Z^{A,B}[F] = Σ_{X,Y} Z_in^{X,Y}[F] · Z_out(A ∆ X) · Z_out(B ∆ Y)`. -/
theorem dce_eq_sum_inSum_outSum (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (F : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m')) :
    doubleCurrentEventSum G β J A B F =
      ∑ X : Finset V, ∑ Y : Finset V, inSum G β J S X Y F *
        (outSum G β J S (A ∆ X) * outSum G β J S (B ∆ Y)) := by
  let e1 := Equiv.piEquivPiSubtypeProd (isIn G S) (fun _ : ↥G.edgeFinset => ℕ)
  let Φ : (InCur G S × InCur G S) × (OutCur G S × OutCur G S) ≃
      (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) :=
    (Equiv.prodProdProdComm (InCur G S) (InCur G S) (OutCur G S) (OutCur G S)).trans
      (e1.symm.prodCongr e1.symm)
  have hterm : ∀ X Y, Summable fun x : (InCur G S × InCur G S) × (OutCur G S × OutCur G S) =>
      inTerm G β J S X Y F x.1 * (outTerm G β J S (A ∆ X) x.2.1 * outTerm G β J S (B ∆ Y) x.2.2) :=
    fun X Y => summable_mul_of_summable_norm (f := inTerm G β J S X Y F)
      (g := fun b : OutCur G S × OutCur G S =>
        outTerm G β J S (A ∆ X) b.1 * outTerm G β J S (B ∆ Y) b.2)
      (summable_norm_inTerm G β J S X Y F) (summable_norm_outTerm₂ G β J S (A ∆ X) (B ∆ Y))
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
        (if F (fun e => ofEdgeFun G (Φ x).1 e + ofEdgeFun G (Φ x).2 e) then 1 else 0) =
      ∑ X : Finset V, ∑ Y : Finset V, inTerm G β J S X Y F x.1 *
        (outTerm G β J S (A ∆ X) x.2.1 * outTerm G β J S (B ∆ Y) x.2.2) := fun x => by
    obtain ⟨h1, h2⟩ := hc x
    rw [h1, h2]
    exact dce_summand_reEdge_eq G β J S A B F HF x.1.1 x.1.2 x.2.1 x.2.2
  rw [tsum_congr hpt]
  rw [Summable.tsum_finsetSum (fun X _ => summable_sum fun Y _ => hterm X Y)]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [Summable.tsum_finsetSum (fun Y _ => hterm X Y)]
  refine Finset.sum_congr rfl fun Y _ => ?_
  rw [← tsum_mul_tsum_of_summable_norm (f := inTerm G β J S X Y F)
    (g := fun b : OutCur G S × OutCur G S =>
        outTerm G β J S (A ∆ X) b.1 * outTerm G β J S (B ∆ Y) b.2)
    (summable_norm_inTerm G β J S X Y F)
    (summable_norm_outTerm₂ G β J S (A ∆ X) (B ∆ Y)), inSum_eq_tsum_inTerm,
    outSum_eq_tsum_outTerm, outSum_eq_tsum_outTerm,
    tsum_mul_tsum_of_summable_norm (summable_norm_outTerm G β J S (A ∆ X))
      (summable_norm_outTerm G β J S (B ∆ Y))]

/-! ### The split on `J|S` and the single-current split -/

lemma sources_zero_current : Sharpness.sources G (fun _ => 0 : Current V) = ∅ := by
  ext x; simp [Sharpness.incidentFlux]

lemma ofEdgeFun_bFull_zero (S : Finset V) :
    ofEdgeFun G (bFull G S (fun _ => 0)) = fun _ => 0 := by
  funext e; unfold ofEdgeFun bFull
  by_cases he : e ∈ G.edgeFinset
  · rw [dite_eq_left he]; split_ifs <;> rfl
  · rw [dite_eq_right he]

/-- Under `J|S`, a current with positive flux on an edge not inside `S` has weight `0`. -/
lemma weight_couplingIn_eq_zero (β : ℝ) (J : Sym2 V → ℝ) (S : Finset V)
    (p : ↥G.edgeFinset → ℕ) (i : ↥G.edgeFinset) (hi : ¬ isIn G S i) (hp : 1 ≤ p i) :
    weight G β (couplingIn J S) (ofEdgeFun G p) = 0 := by
  rw [weight_ofEdgeFun]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  have hcoup : couplingIn J S i.1 = 0 := ite_eq_right hi
  rw [hcoup, mul_zero, zero_pow (by omega), zero_div]

lemma outSum_couplingIn (β : ℝ) (J : Sym2 V → ℝ) (S C : Finset V) :
    outSum G β (couplingIn J S) S C = if C = ∅ then 1 else 0 := by
  unfold outSum
  rw [tsum_eq_single (fun _ => 0)]
  · rw [ofEdgeFun_bFull_zero, sources_zero_current, weight_zero]
    by_cases hC : C = ∅
    · simp [hC]
    · rw [ite_eq_right (Ne.symm hC), ite_eq_right hC]
  · intro b hb
    obtain ⟨j, hj⟩ : ∃ j, 1 ≤ b j := by
      by_contra hc; push Not at hc
      exact hb (funext fun j => by have := hc j; omega)
    have hi : ¬ isIn G S j.1 := j.2
    have hp : 1 ≤ bFull G S b j.1 := by unfold bFull; rw [dite_eq_right hi]; exact hj
    rw [weight_couplingIn_eq_zero G β J S _ j.1 hi hp]
    simp

lemma inSum_couplingIn (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V) (F : Current V → Prop) :
    inSum G β (couplingIn J S) S X Y F = inSum G β J S X Y F := by
  unfold inSum
  simp only [weight_couplingIn_aFull]

omit [Fintype V] in
lemma empty_symmDiff_sm (Y : Finset V) : ∅ ∆ Y = Y := by
  rw [← Finset.bot_eq_empty, bot_symmDiff]

omit [Fintype V] in
lemma symmDiff_eq_empty_iff (X Y : Finset V) : X ∆ Y = ∅ ↔ X = Y := by
  rw [← Finset.bot_eq_empty, symmDiff_eq_bot]

open Classical in
/-- Under `J|S`, a double-current sum of an event reading only the edges inside `S` is its
inside part. -/
theorem dce_couplingIn_eq_inSum (β : ℝ) (J : Sym2 V → ℝ) (S X Y : Finset V)
    (F : Current V → Prop)
    (HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (F m ↔ F m')) :
    doubleCurrentEventSum G β (couplingIn J S) X Y F = inSum G β J S X Y F := by
  rw [dce_eq_sum_inSum_outSum G β (couplingIn J S) S X Y F HF]
  simp_rw [outSum_couplingIn, inSum_couplingIn, symmDiff_eq_empty_iff]
  rw [Finset.sum_eq_single X (fun X' _ h => Finset.sum_eq_zero fun Y' _ => by
      rw [ite_eq_right (Ne.symm h)]; ring) (fun h => absurd (Finset.mem_univ X) h)]
  rw [Finset.sum_eq_single Y (fun Y' _ h => by rw [ite_eq_right (Ne.symm h)]; ring)
    (fun h => absurd (Finset.mem_univ Y) h)]
  simp

lemma couplingIn_nonneg_sm {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (S : Finset V) : ∀ e ∈ G.edgeFinset, 0 ≤ couplingIn J S e := fun e he => by
  unfold couplingIn
  split_ifs
  · exact hJ e he
  · exact le_rfl

lemma outSum_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S C : Finset V) : 0 ≤ outSum G β J S C := by
  unfold outSum
  exact tsum_nonneg fun b => by
    split_ifs
    · exact weight_nonneg_of_ferro G hβ hJ _
    · exact le_rfl

open Classical in
/-- **Single-current split:** `Z(A) = Σ_X Z_{J|S}(X) · Z_out(A ∆ X)`. -/
theorem currentSum_eq_sum_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) :
    currentSum G β J A =
      ∑ X : Finset V, currentSum G β (couplingIn J S) X * outSum G β J S (A ∆ X) := by
  set K : Finset V → ℝ := fun A =>
    ∑ X : Finset V, currentSum G β (couplingIn J S) X * outSum G β J S (A ∆ X) with hK
  have HT : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      ((fun _ => True) m ↔ (fun _ => True) m') := fun _ _ _ => Iff.rfl
  have key : ∀ A B, currentSum G β J A * currentSum G β J B = K A * K B := by
    intro A B
    have hs := dce_eq_sum_inSum_outSum G β J S A B (fun _ => True) HT
    have ht : currentSum G β J A * currentSum G β J B = ∑ X : Finset V, ∑ Y : Finset V,
        inSum G β J S X Y (fun _ => True) *
          (outSum G β J S (A ∆ X) * outSum G β J S (B ∆ Y)) := by
      rw [← hs]; convert (dce_true_ws G β J A B).symm
    rw [ht, hK, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    have hi := dce_couplingIn_eq_inSum G β J S X Y (fun _ => True) HT
    have hj : inSum G β J S X Y (fun _ => True) =
        currentSum G β (couplingIn J S) X * currentSum G β (couplingIn J S) Y := by
      rw [← hi]; convert dce_true_ws G β (couplingIn J S) X Y
    rw [hj]
    ring
  have hK0 : 0 ≤ K ∅ := Finset.sum_nonneg fun X _ => mul_nonneg
    (currentSum_nonneg_of_ferro G hβ (couplingIn_nonneg_sm G hJ S) X)
    (outSum_nonneg G hβ hJ S _)
  have hZ := currentSum_empty_pos G β J
  have h0 : currentSum G β J ∅ = K ∅ := by
    have := key ∅ ∅
    nlinarith [sq_nonneg (currentSum G β J ∅ - K ∅)]
  have hA := key A ∅
  rw [h0] at hA
  have hK0' : 0 < K ∅ := h0 ▸ hZ
  exact mul_right_cancel₀ hK0'.ne' hA

open Classical in
/-- Under `J|S`, events that agree on currents vanishing off `S` have the same sum. -/
lemma dce_couplingIn_congr (β : ℝ) (J : Sym2 V → ℝ) (S A B : Finset V)
    (P Q : Current V → Prop)
    (h : ∀ m : Current V, (∀ e ∈ G.edgeFinset, ¬ edgeInside S e → m e = 0) → (P m ↔ Q m)) :
    doubleCurrentEventSum G β (couplingIn J S) A B P =
      doubleCurrentEventSum G β (couplingIn J S) A B Q := by
  unfold doubleCurrentEventSum
  refine tsum_congr fun pq => ?_
  by_cases hz : ∀ i : ↥G.edgeFinset, ¬ isIn G S i → pq.1 i = 0 ∧ pq.2 i = 0
  · have hPQ := h (fun e => ofEdgeFun G pq.1 e + ofEdgeFun G pq.2 e) fun e he hin => by
      simp only [ofEdgeFun, dite_eq_left he]
      have := hz ⟨e, he⟩ hin
      omega
    rw [if_congr hPQ rfl rfl]
  · push Not at hz
    obtain ⟨i, hi, hne⟩ := hz
    by_cases h1 : pq.1 i = 0
    · have h2 : 1 ≤ pq.2 i := by have := hne h1; omega
      rw [weight_couplingIn_eq_zero G β J S pq.2 i hi h2]
      simp
    · rw [weight_couplingIn_eq_zero G β J S pq.1 i hi (by omega)]
      simp

/-! ### M2: connection inside a subgraph -/

open Classical in
/-- **(M2) from source monotonicity (any finite ferromagnetic graph, any `S`, `a`, `b`):**
`Z^{A,∅}[a ↔_S b] ≥ Z(A ∆ ab) Z(∅) G_S(a,b)`, where `G_S = ⟨σ_aσ_b⟩_{J|S}`. -/
theorem dce_connIn_ge (hSM : DoubleCurrentSourceMono) {β : ℝ} (hβ : 0 ≤ β)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S A : Finset V) (a b : V) :
    currentSum G β J (A ∆ pairSrc a b) * currentSum G β J ∅ * twoPt G β (couplingIn J S) a b ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G S m a b) := by
  have hJS := couplingIn_nonneg_sm G hJ S
  have HF : ∀ m m' : Current V, (∀ e ∈ G.edgeFinset, edgeInside S e → m e = m' e) →
      (ConnIn G S m a b ↔ ConnIn G S m' a b) := fun m m' h => by
    unfold ConnIn
    refine currentConnected_congr_edges G (fun e he => ?_) a b
    unfold restrictCurrent
    by_cases hin : edgeInside S e
    · rw [ite_eq_left hin, ite_eq_left hin]; exact h e he hin
    · rw [ite_eq_right hin, ite_eq_right hin]
  set ZS := currentSum G β (couplingIn J S) with hZS
  have hZS0 : 0 < ZS ∅ := currentSum_empty_pos G β _
  -- the conditional term `Z_{J|S}^{X,∅}[a ↔_S b] = Z_{J|S}(X ∆ ab) Z_{J|S}(ab)`
  have hconn : ∀ X, doubleCurrentEventSum G β (couplingIn J S) X ∅ (fun m => ConnIn G S m a b) =
      ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) := fun X => by
    rw [dce_couplingIn_congr G β J S X ∅ _ (fun m => CurrentConnected G m a b)
      (fun m hm => by
        unfold ConnIn
        refine currentConnected_congr_edges G (fun e he => ?_) a b
        unfold restrictCurrent
        by_cases hin : edgeInside S e
        · rw [ite_eq_left hin]
        · rw [ite_eq_right hin, hm e he hin])]
    exact dce_conn_eq_ws G β (couplingIn J S) X a b
  -- the split and source monotonicity on `J|S`
  have hsplit := dce_eq_sum_inSum_outSum G β J S A ∅ _ HF
  have hmono : ∀ X Y, doubleCurrentEventSum G β (couplingIn J S) X ∅
        (fun m => ConnIn G S m a b) * ZS Y ≤
      doubleCurrentEventSum G β (couplingIn J S) X Y (fun m => ConnIn G S m a b) * ZS ∅ :=
    fun X Y => hSM V G β (couplingIn J S) hβ hJS X Y _ (connIn_traceMonotone G S a b)
  have hout := outSum_nonneg G hβ hJ S
  have hlow : (∑ X : Finset V, ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) *
        outSum G β J S (A ∆ X)) * currentSum G β J ∅ ≤
      doubleCurrentEventSum G β J A ∅ (fun m => ConnIn G S m a b) * ZS ∅ := by
    rw [hsplit, currentSum_eq_sum_split G hβ hJ S ∅, Finset.sum_mul_sum]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun X _ => Finset.sum_le_sum fun Y _ => ?_
    rw [← dce_couplingIn_eq_inSum G β J S X Y _ HF, ← hconn X]
    have h1 := hmono X Y
    have h2 := mul_nonneg (hout (A ∆ X)) (hout (∅ ∆ Y))
    rw [empty_symmDiff_sm] at h2 ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h2]
  -- re-index `X ↦ X ∆ ab` and close with the single-current split
  have hre : ∑ X : Finset V, ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ X) =
      currentSum G β J (A ∆ pairSrc a b) := by
    rw [currentSum_eq_sum_split G hβ hJ S (A ∆ pairSrc a b)]
    let σ : Finset V ≃ Finset V :=
      (symmDiff_left_involutive (pairSrc a b)).toPerm _
    refine Fintype.sum_equiv σ _ _ fun X => ?_
    change ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ X) =
      ZS (X ∆ pairSrc a b) * outSum G β J S (A ∆ pairSrc a b ∆ (X ∆ pairSrc a b))
    congr 2
    rw [symmDiff_comm X, ← symmDiff_assoc, symmDiff_assoc A, symmDiff_self, symmDiff_bot]
  have hT : twoPt G β (couplingIn J S) a b = ZS (pairSrc a b) / ZS ∅ := by
    unfold twoPt; rw [current_representation]
  rw [hT]
  have e : (∑ X : Finset V, ZS (X ∆ pairSrc a b) * ZS (pairSrc a b) *
      outSum G β J S (A ∆ X)) = ZS (pairSrc a b) * currentSum G β J (A ∆ pairSrc a b) := by
    rw [← hre, Finset.mul_sum]
    exact Finset.sum_congr rfl fun X _ => by ring
  rw [e] at hlow
  rw [mul_div_assoc', div_le_iff₀ hZS0]
  linarith [hlow]

/-! ### (b) The exact finite-graph shell lower bound -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma traceMonotone_and {F₁ F₂ : Current V → Prop} (h₁ : TraceMonotone F₁)
    (h₂ : TraceMonotone F₂) : TraceMonotone (fun m => F₁ m ∧ F₂ m) :=
  fun m m' h hm => ⟨h₁ m m' h hm.1, h₂ m m' h hm.2⟩

lemma currentSum_pairSrc_eq_sm (β : ℝ) (J : Sym2 V → ℝ) (a b : V) :
    currentSum G β J (pairSrc a b) = currentSum G β J ∅ * twoPt G β J a b := by
  unfold twoPt
  rw [current_representation, mul_div_cancel₀ _ (currentSum_empty_pos G β J).ne']

open Classical in
/-- **Exact finite-graph shell lower bound (P35-C17b, (b)):** on any finite ferromagnetic graph,
for vertex sets `S, T` and vertices `x₁, u, v, x₂`, under `DoubleCurrentSourceMono`,

  `Z^{x₁u, ux₂}[u ↔_S v ∧ v ↔_T x₁]
    ≥ Z₀² G(u,x₂) (G(x₁,v)G(u,v) - G(x₁,v)(G - G_S)(u,v) - (G - G_T)(x₁,v) G(u,v))`.

Proof: (M1) drops the source pair `ux₂` at the price `G(u,x₂)`; Bonferroni (both events force
`u ↔ v` once `x₁ ↔ u`) and the exact `Z^{x₁u,∅}[u ↔ v] = Z₀² G(x₁,v)G(u,v)`; (M2) for each
restricted connection. -/
theorem dce_shell_lower (hSM : DoubleCurrentSourceMono) {β : ℝ} (hβ : 0 ≤ β)
    {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (S T : Finset V) (x₁ u v x₂ : V) :
    (currentSum G β J ∅) ^ 2 * twoPt G β J u x₂ *
        (twoPt G β J x₁ v * twoPt G β J u v -
          twoPt G β J x₁ v * (twoPt G β J u v - twoPt G β (couplingIn J S) u v) -
          (twoPt G β J x₁ v - twoPt G β (couplingIn J T) x₁ v) * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => ConnIn G S m u v ∧ ConnIn G T m v x₁) := by
  set Z := currentSum G β J ∅ with hZ
  have hM1 := dce_sourceMono_pairSrc G hSM hβ hJ (pairSrc x₁ u) u x₂
    (fun m => ConnIn G S m u v ∧ ConnIn G T m v x₁)
    (traceMonotone_and (connIn_traceMonotone G S u v) (connIn_traceMonotone G T v x₁))
  have hB := dce_bonferroni_pairSrc G hβ hJ x₁ u ∅ (fun m => ConnIn G S m u v)
    (fun m => ConnIn G T m v x₁) (fun m => CurrentConnected G m u v)
    (fun m _ h => connIn_imp_conn G h)
    (fun m hxu h => CurrentConnected.trans G (CurrentConnected.symm G hxu)
      (CurrentConnected.symm G (connIn_imp_conn G h)))
  have h1 := dce_connIn_ge G hSM hβ hJ S (pairSrc x₁ u) u v
  have h2 := dce_connIn_ge G hSM hβ hJ T (pairSrc x₁ u) v x₁
  have h3 := dce_conn_eq_ws G β J (pairSrc x₁ u) u v
  have e1 : pairSrc x₁ u ∆ pairSrc u v = pairSrc x₁ v := by
    rw [pairSrc_comm x₁ u, pairSrc_symmDiff_pairSrc]
  have e2 : pairSrc x₁ u ∆ pairSrc v x₁ = pairSrc u v := by
    rw [pairSrc_comm v x₁, pairSrc_symmDiff_pairSrc]
  rw [e1, currentSum_pairSrc_eq_sm] at h1
  rw [e2, currentSum_pairSrc_eq_sm, twoPt_comm_fm G β (couplingIn J T) v x₁] at h2
  rw [e1, currentSum_pairSrc_eq_sm, currentSum_pairSrc_eq_sm] at h3
  have hux := twoPt_nonneg_fm G hβ hJ u x₂
  have hlow : Z ^ 2 * (twoPt G β J x₁ v * twoPt G β (couplingIn J S) u v +
        twoPt G β J u v * twoPt G β (couplingIn J T) x₁ v -
        twoPt G β J x₁ v * twoPt G β J u v) ≤
      doubleCurrentEventSum G β J (pairSrc x₁ u) ∅
        (fun m => ConnIn G S m u v ∧ ConnIn G T m v x₁) := by
    nlinarith [hB, h1, h2, h3]
  calc _ = twoPt G β J u x₂ * (Z ^ 2 * (twoPt G β J x₁ v * twoPt G β (couplingIn J S) u v +
        twoPt G β J u v * twoPt G β (couplingIn J T) x₁ v -
        twoPt G β J x₁ v * twoPt G β J u v)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hlow hux).trans hM1

end FiniteGraph

/-! ### (c) The box shell first-moment lower bound -/

section BoxShell

/-- The critical two-point function of `B_n` at `β_c(4)`. -/
noncomputable abbrev ivG (n : ℕ) (a b : {v // v ∈ boxFinset 4 n}) : ℝ :=
  twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    a b

/-- **Shell pair event:** `u ↔ v` inside the ball `{‖· - u‖_∞ < r₂}` and `v ↔ x` outside the
ball `{‖· - u‖_∞ < r₁}`. -/
def ivShellPairEvent (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ)
    (x v : {v // v ∈ boxFinset 4 n}) (m : Current {v // v ∈ boxFinset 4 n}) : Prop :=
  ConnIn (graphS 4 (boxFinset 4 n)) (ivBallSet n u r₂) m u v ∧
    ConnIn (graphS 4 (boxFinset 4 n)) (ivOutSet n u r₁) m v x

lemma edgeInside_ivBallSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    edgeInside (ivBallSet n u r) = ivBallEdge n u r := by
  funext e
  apply propext
  simp [edgeInside, ivBallEdge, ivBallSet]

lemma edgeInside_ivOutSet (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ) :
    edgeInside (ivOutSet n u r) = ivExtEdge n u r := by
  funext e
  apply propext
  simp [edgeInside, ivExtEdge, ivOutSet]

/-- **The shell pair event forces a shell crossing:** if `u ↔ v` inside the ball of radius `r₂`,
`v ↔ x` outside the ball of radius `r₁`, `v` is in the shell `[r₁, r₂)` and
`‖x - u‖_∞ ≥ r₂ - 1`, then `v` is on a crossing cluster of the shell-restricted current. -/
theorem ivShellCrosses_of_pairEvent {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) {r₁ r₂ : ℕ}
    (m : Current {v // v ∈ boxFinset 4 n}) {x v : {v // v ∈ boxFinset 4 n}}
    (h : ivShellPairEvent n u r₁ r₂ x v m) (hx : r₂ ≤ supDist u.1 x.1 + 1)
    (h₁ : r₁ ≤ supDist u.1 v.1) (h₂ : supDist u.1 v.1 < r₂) :
    ivShellCrosses n u r₁ r₂ (restrictCurrent (ivShellEdge n u r₁ r₂) m) v := by
  obtain ⟨hb, he⟩ := h
  unfold ConnIn at hb he
  rw [edgeInside_ivBallSet] at hb
  rw [edgeInside_ivOutSet] at he
  exact ⟨ivShell_inner_of_ball u m hb h₁ h₂, ivShell_outer_of_ext u m he hx h₁ h₂⟩

open Classical in
/-- **Pointwise count comparison:** the number of `v ∈ W` with both shell pair events is at most
the wide shell count `N^{sh}_W`. -/
theorem pairEventCount_le_wideShell {n : ℕ} (u x₁ x₃ : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (hx₁ : r₂ ≤ supDist u.1 x₁.1 + 1) (hx₃ : r₂ ≤ supDist u.1 x₃.1 + 1)
    (q : FourCurrentConfig (graphS 4 (boxFinset 4 n))) :
    pairEventCount W (fun v => ivShellPairEvent n u r₁ r₂ x₁ v)
        (fun v => ivShellPairEvent n u r₁ r₂ x₃ v)
        (pairSum (graphS 4 (boxFinset 4 n)) q.1) (pairSum (graphS 4 (boxFinset 4 n)) q.2) ≤
      ivWideShellCount n u B r₁ r₂ q := by
  unfold pairEventCount ivWideShellCount
  rw [restrictConfig_sum₁_eq, restrictConfig_sum₂_eq]
  refine Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)
  rw [Finset.mem_filter] at hv ⊢
  obtain ⟨h₁, h₂⟩ := hWr v hv.1
  exact ⟨hWB hv.1, ivShellCrosses_of_pairEvent u _ hv.2.1 hx₁ h₁ h₂,
    ivShellCrosses_of_pairEvent u _ hv.2.2 hx₃ h₁ h₂⟩

open Classical in
/-- **Integrated count comparison:**
`Σ_{v ∈ W} Z^{x₁u,ux₂}[E(x₁,v)] Z^{x₃u,ux₄}[E(x₃,v)] ≤ Z_u[N^{sh}_W]`. -/
theorem wInt_ivRW_wideShell_ge_sum {n : ℕ} (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
    (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ)
    (hWB : W ⊆ B.biUnion fun k => ivAnnulus n u.1 k)
    (hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂)
    (hx₁ : r₂ ≤ supDist u.1 x₁.1 + 1) (hx₃ : r₂ ≤ supDist u.1 x₃.1 + 1) :
    ∑ v ∈ W, doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₁ u) (pairSrc u x₂)
          (ivShellPairEvent n u r₁ r₂ x₁ v) *
        doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x₃ u) (pairSrc u x₄)
          (ivShellPairEvent n u r₁ r₂ x₃ v) ≤
      wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw0 := reRootedWeight_nonneg G hβ hJ (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  have hw := summable_reRootedWeight G (Ising.betaC 4) (unitEdgeCoupling G)
    (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u
  rw [← wInt_reRooted_pairEventCount_eq G hβ hJ x₁ x₂ x₃ x₄ u W]
  refine wInt_mono hw0 ?_ ?_ fun q =>
    pairEventCount_le_wideShell u x₁ x₃ W B r₁ r₂ hWB hWr hx₁ hx₃ q
  · exact summable_mul_of_abs_le hw hw0 (C := W.card) fun q => by
      rw [abs_of_nonneg (pairEventCount_nonneg _ _ _ _ _)]
      exact pairEventCount_le_card _ _ _ _ _
  · exact summable_mul_of_abs_le hw hw0 fun q => by
      rw [abs_of_nonneg (ivWideShellCount_nonneg n u B r₁ r₂ q)]
      exact ivWideShellCount_le n u B r₁ r₂ q

open Classical in
/-- **Per-vertex box lower bound:** under `DoubleCurrentSourceMono`, if
`G(u,v) - G_{B(u,r₂)}(u,v) ≤ ε_S`, `G(v,x) - G_{B_n ∖ B(u,r₁)}(v,x) ≤ ε_T G(u,x)` and
`c_H G(u,x) ≤ G(v,x) ≤ M_H G(u,x)`, then
`Z^{xu,uy}[E(x,v)] ≥ Z₀² G(u,y) G(u,x) ((c_H - ε_T) G(u,v) - M_H ε_S)_+`. -/
theorem dce_ivShellPair_ge (hSM : DoubleCurrentSourceMono) {n : ℕ}
    (u x y v : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) {εS εT cH MH : ℝ} (hεS : 0 ≤ εS)
    (hS : ivG n u v - twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivBallSet n u r₂)) u v ≤ εS)
    (hT : ivG n v x - twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (couplingIn (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (ivOutSet n u r₁)) v x ≤
        εT * ivG n u x)
    (hH : cH * ivG n u x ≤ ivG n v x ∧ ivG n v x ≤ MH * ivG n u x) :
    (currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) ∅) ^ 2 * ivG n u y * ivG n u x *
        max ((cH - εT) * ivG n u v - MH * εS) 0 ≤
      doubleCurrentEventSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x u) (pairSrc u y)
        (ivShellPairEvent n u r₁ r₂ x v) := by
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have h := dce_shell_lower G hSM hβ hJ (ivBallSet n u r₂) (ivOutSet n u r₁) x u v y
  rw [twoPt_comm_fm G _ _ x v, twoPt_comm_fm G _ (couplingIn _ _) x v] at h
  have hD := doubleCurrentEventSum_nonneg_pz G hβ hJ (pairSrc x u) (pairSrc u y)
    (ivShellPairEvent n u r₁ r₂ x v)
  have hZ := sq_nonneg (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅)
  have huy : 0 ≤ ivG n u y := twoPt_nonneg_fm G hβ hJ u y
  have hux : 0 ≤ ivG n u x := twoPt_nonneg_fm G hβ hJ u x
  have huv : 0 ≤ ivG n u v := twoPt_nonneg_fm G hβ hJ u v
  have hvx : 0 ≤ ivG n v x := twoPt_nonneg_fm G hβ hJ v x
  rcases le_total ((cH - εT) * ivG n u v - MH * εS) 0 with hneg | hpos
  · rw [max_eq_right hneg, mul_zero]
    exact hD
  rw [max_eq_left hpos]
  have hbr : ivG n u x * ((cH - εT) * ivG n u v - MH * εS) ≤
      ivG n v x * ivG n u v -
        ivG n v x * (ivG n u v - twoPt G (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling G) (ivBallSet n u r₂)) u v) -
        (ivG n v x - twoPt G (Ising.betaC 4)
          (couplingIn (unitEdgeCoupling G) (ivOutSet n u r₁)) v x) * ivG n u v := by
    nlinarith [mul_le_mul_of_nonneg_right hH.1 huv, mul_le_mul_of_nonneg_left hS hvx,
      mul_le_mul_of_nonneg_right hT huv, mul_le_mul_of_nonneg_right hH.2 hεS]
  have hK := mul_nonneg hZ huy
  calc _ = (currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅) ^ 2 * ivG n u y *
        (ivG n u x * ((cH - εT) * ivG n u v - MH * εS)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr hK
    _ ≤ _ := h
    _ = _ := by unfold ivShellPairEvent; congr

/-- `a² g² - 2 a δ g ≤ ((a g - δ)_+)²` for `a, g ≥ 0`. -/
lemma sq_sub_le_max_sq {a δ g : ℝ} (ha : 0 ≤ a) (hg : 0 ≤ g) :
    a ^ 2 * g ^ 2 - 2 * a * δ * g ≤ max (a * g - δ) 0 ^ 2 := by
  rcases le_total (a * g - δ) 0 with h | h
  · rw [max_eq_right h]
    have hag := mul_nonneg ha hg
    nlinarith
  · rw [max_eq_left h]
    nlinarith [sq_nonneg δ]

open Classical in
/-- **Box shell first-moment lower bound (P35-C17b, (c), box form):** under
`DoubleCurrentSourceMono`, there are `C₁, C₂ ≥ 0` (those of `box4G_sub_ball_le_inv` and
`box4G_sub_outside_le_harnack`) such that at `β_c(4)` on every `B_n`: if `W` lies in the block
annuli `B`, `r₁² ≤ ‖v - u‖_∞ ≤ r₂ / 2` on `W`, the sources `x₁, x₃` are at distance
`≥ max r₁ (r₂ - 1)` from `u`, the ball Harnack `G(y,x) ≤ M G(u,x)` holds on `B(u,r₁)` and the
Harnack comparison `c_H G(u,x) ≤ G(v,x) ≤ M_H G(u,x)` holds on `W` (for `x = x₁, x₃`), then with
`a = c_H - C₂ M / r₁ ≥ 0` and `δ = M_H C₁ / r₂`,

  `(a² Σ_W G(u,v)² - 2 a δ Σ_W G(u,v)) Z_u[1] ≤ Z_u[N^{sh}_W]`. -/
theorem box_shellFirstMoment_ge (hSM : DoubleCurrentSourceMono) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ ∀ (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n})
      (W : Finset {v // v ∈ boxFinset 4 n}) (B : Finset ℕ) (r₁ r₂ : ℕ) (M cH MH : ℝ),
      2 ≤ r₁ → 2 ≤ r₂ → W ⊆ (B.biUnion fun k => ivAnnulus n u.1 k) →
      (∀ v ∈ W, r₁ ^ 2 ≤ supDist u.1 v.1 ∧ 2 * supDist u.1 v.1 ≤ r₂) →
      (∀ x, x = x₁ ∨ x = x₃ → r₁ ≤ supDist u.1 x.1 ∧ r₂ ≤ supDist u.1 x.1 + 1) →
      0 ≤ M → 0 ≤ MH →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ y : {v // v ∈ boxFinset 4 n}, supDist u.1 y.1 < r₁ →
        ivG n y x ≤ M * ivG n u x) →
      (∀ x, x = x₁ ∨ x = x₃ → ∀ v ∈ W, cH * ivG n u x ≤ ivG n v x ∧ ivG n v x ≤ MH * ivG n u x) →
      0 ≤ cH - C₂ * M / r₁ →
      ((cH - C₂ * M / r₁) ^ 2 * ∑ v ∈ W, ivG n u v ^ 2 -
          2 * (cH - C₂ * M / r₁) * (MH * C₁ / r₂) * ∑ v ∈ W, ivG n u v) *
          wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) ≤
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun q => ivWideShellCount n u B r₁ r₂ q) := by
  obtain ⟨C₁, hC₁, hball⟩ := box4G_sub_ball_le_inv
  obtain ⟨C₂, hC₂, hout⟩ := box4G_sub_outside_le_harnack
  refine ⟨C₁, C₂, hC₁, hC₂, fun n x₁ x₂ x₃ x₄ u W B r₁ r₂ M cH MH hr₁ hr₂ hWB hW hx hM hMH
    hHb hH ha => ?_⟩
  set G := graphS 4 (boxFinset 4 n)
  have hβ := betaC_four_pos.le
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set a := cH - C₂ * M / r₁ with ha_def
  set Z := currentSum G (Ising.betaC 4) (unitEdgeCoupling G) ∅
  have hWr : ∀ v ∈ W, r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂ := fun v hv => by
    obtain ⟨h1, h2⟩ := hW v hv
    have := Nat.le_self_pow two_ne_zero r₁
    constructor <;> omega
  have hεS : 0 ≤ C₁ / r₂ := by positivity
  -- the per-vertex bound for one source pair
  have hper : ∀ x y, (x = x₁ ∨ x = x₃) → ∀ v ∈ W,
      Z ^ 2 * ivG n u y * ivG n u x * max (a * ivG n u v - MH * C₁ / r₂) 0 ≤
        doubleCurrentEventSum G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc u y)
          (ivShellPairEvent n u r₁ r₂ x v) := by
    intro x y hxx v hv
    obtain ⟨h1, h2⟩ := hW v hv
    obtain ⟨hx1, _⟩ := hx x hxx
    have hS := (hball n u v r₂ hr₂ h2).2
    have hT := (hout n u v x r₁ M hr₁ h1 hx1 hM fun y hy => by
      simpa only [twoPt_eq_twoPointJ] using hHb x hxx y hy).2
    simp only [← twoPt_eq_twoPointJ] at hS hT
    have := dce_ivShellPair_ge hSM u x y v r₁ r₂ hεS hS (εT := C₂ * M / r₁)
      hT (hH x hxx v hv)
    rw [ha_def]
    simpa only [mul_div_assoc] using this
  have hone := wInt_reRooted_one_eq G hβ hJ x₁ x₂ x₃ x₄ u
  rw [twoPt_comm_fm G _ _ x₁ u, twoPt_comm_fm G _ _ x₃ u] at hone
  set K := Z ^ 2 * ivG n u x₂ * ivG n u x₁ * (Z ^ 2 * ivG n u x₄ * ivG n u x₃) with hK_def
  have hg : ∀ a b, 0 ≤ ivG n a b := fun a b => twoPt_nonneg_fm G hβ hJ a b
  have hK1 : 0 ≤ Z ^ 2 * ivG n u x₂ * ivG n u x₁ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hg _ _)) (hg _ _)
  have hK3 : 0 ≤ Z ^ 2 * ivG n u x₄ * ivG n u x₃ :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (hg _ _)) (hg _ _)
  have hK0 : 0 ≤ K := mul_nonneg hK1 hK3
  have hone' : wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) = K := by
    rw [hone, hK_def]; ring
  have hsum : ((a ^ 2 * ∑ v ∈ W, ivG n u v ^ 2 -
        2 * a * (MH * C₁ / r₂) * ∑ v ∈ W, ivG n u v)) * K =
      ∑ v ∈ W, K * (a ^ 2 * ivG n u v ^ 2 - 2 * a * (MH * C₁ / r₂) * ivG n u v) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [hone', hsum]
  refine le_trans (Finset.sum_le_sum fun v hv => ?_)
    (wInt_ivRW_wideShell_ge_sum x₁ x₂ x₃ x₄ u W B r₁ r₂ hWB hWr (hx x₁ (Or.inl rfl)).2
      (hx x₃ (Or.inr rfl)).2)
  have p1 := hper x₁ x₂ (Or.inl rfl) v hv
  have p3 := hper x₃ x₄ (Or.inr rfl) v hv
  have hmax := sq_sub_le_max_sq (δ := MH * C₁ / r₂) ha (twoPt_nonneg_fm G hβ hJ u v)
  have hm0 := le_max_right (a * ivG n u v - MH * C₁ / r₂) 0
  calc K * (a ^ 2 * ivG n u v ^ 2 - 2 * a * (MH * C₁ / r₂) * ivG n u v)
      ≤ K * max (a * ivG n u v - MH * C₁ / r₂) 0 ^ 2 := by
        exact mul_le_mul_of_nonneg_left hmax hK0
    _ = (Z ^ 2 * ivG n u x₂ * ivG n u x₁ * max (a * ivG n u v - MH * C₁ / r₂) 0) *
        (Z ^ 2 * ivG n u x₄ * ivG n u x₃ * max (a * ivG n u v - MH * C₁ / r₂) 0) := by
        rw [hK_def]; ring
    _ ≤ _ := mul_le_mul p1 p3 (mul_nonneg hK3 hm0)
        (le_trans (mul_nonneg hK1 hm0) p1)

end BoxShell

end Triviality
end Ising
end StatMech
