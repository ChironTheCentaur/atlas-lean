/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCCleanBlockBufferElim

/-!
# Nested sub-annuli: two far buffer crossings from a conditional merge bound (P35-C13b)

#130 named `InfVol4BufferTwoDisjointCrossings` (two disjoint crossings of the buffer
`[ρin, ρout)` by `n₁ + n₂` under `Z^{xu} ⊗ Z^{xu}`, source far from `u`), and #134 / #137 need it
with `ε → 0` on the growing buffers `[ρin, ρin^{m(R)})`. This file reduces it to a statement about
**one** sub-annulus at a time.

## 1. Deterministic restriction (proved, any finite graph)

`twoDisjointBufferCrossings_mono`: if `Pin ≤ Pin'` and `Pext ≤ Pext'` (a smaller buffer inside
the old one), two disjoint crossings of the old buffer give two disjoint crossings of the new
one. No lattice geometry is used. Along a walk of `m|_buf` from an inner vertex to an exterior
vertex, the last edge of type `Pin'` before the first edge of type `Pext'` bounds a stretch of
sub-buffer edges (`exists_subCrossing`); the two sub-crossings stay apart because the sub-buffer
current is a restriction of the buffer current, and restricting edges never merges clusters.

## 2. Sequential zero-hit bound (proved)

`wInt_noHit_le_deficit`: for `c₀ ≤ 1`,
`Z[no E_i, i ∈ I] ≤ (1 - c₀)^{#I} Z[1] + Σ_{k ∈ I} (1 - c₀)^{#{i ∈ I : i < k}} D_k`, with `D_k` the
conditional hitting deficit of #103 (`condHitDeficit`). It is the `t → ∞` limit of #103's
`wInt_exp_hitCount_le_deficit`, which is reused, not re-proved.

## 3. Reduction (proved)

`InfVol4SubAnnulusCondMerge T ρout M r c₀ η`, the new named Prop: summed over the sub-annuli
`[r_i, r_{i+1})`, `i < M`, the conditional deficit of the merge events
`E_i = {no two disjoint crossings of [r_i, r_{i+1})}` is at most `η (Z^{xu})²`.
`bufferTwoCrossings_of_subAnnulusCondMerge`: it gives `InfVol4BufferTwoDisjointCrossings` with
`ε = (1 - c₀)^M + η`, for any radii with `ρin ≤ r_i` and `r_{i+1} ≤ ρout`.

On #134's blocks, `r_i = ρin^{4^i}` and `M = ⌊log₄ m(R)⌋ → ∞` (`ivSubR`, `ivSubM`): for `c₀ > 0`
and `η → 0`, `ε → 0` (`tendsto_subMerge_eps`). Headline
`adc_4d_infinite_volume_block_wick_of_growingExponent_clean_subMerge`: #137's two-crossings
headline with the far crossing Prop replaced by `InfVol4SubAnnulusCondMerge`.

## Named Props

* `InfVol4SubAnnulusCondMerge` (`c₀`, `η`; `η ≡ c₀ · M` holds, `subAnnulusCondMerge_trivial`,
  so the content is `c₀ > 0` with `η → 0`).

## What stays open

`InfVol4SubAnnulusCondMerge` with `c₀ > 0`, `η → 0`: given what happens on the sub-annuli
outside `[r_i, r_{i+1})`, the two crossing clusters of `n₁ + n₂` merge inside it with conditional
probability at least `c₀`, up to a summed deficit `η → 0`. `M(R)` grows like
`log₄ log₂ log₄ R^{1/4}`, very slowly; only `M → ∞` is used.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset Topology

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

/-! ## A. Restriction to a smaller buffer -/

section Restriction

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Restricting to fewer edges lowers the current pointwise. -/
lemma ofEdgeFun_restrictCur_mono {Q Q' : Sym2 V → Prop} [DecidablePred Q] [DecidablePred Q']
    (hQ : ∀ e, Q' e → Q e) (m : ↥G.edgeFinset → ℕ) (e : Sym2 V) :
    ofEdgeFun G (restrictCur G Q' m) e ≤ ofEdgeFun G (restrictCur G Q m) e := by
  unfold ofEdgeFun restrictCur
  split_ifs with h h1 h2
  · exact le_rfl
  · exact absurd (hQ e h1) h2
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · exact le_rfl

/-- On an edge kept by both restrictions, the two restricted currents agree. -/
lemma ofEdgeFun_restrictCur_eq {Q Q' : Sym2 V → Prop} [DecidablePred Q] [DecidablePred Q']
    (m : ↥G.edgeFinset → ℕ) {e : Sym2 V} (hQ' : Q' e) (hQ : Q e) :
    ofEdgeFun G (restrictCur G Q' m) e = ofEdgeFun G (restrictCur G Q m) e := by
  unfold ofEdgeFun restrictCur
  split_ifs <;> simp_all

/-- Connectivity in a restricted current implies connectivity in a less restricted one. -/
lemma currentConnected_restrict_mono {Q Q' : Sym2 V → Prop} [DecidablePred Q] [DecidablePred Q']
    (hQ : ∀ e, Q' e → Q e) (m : ↥G.edgeFinset → ℕ) {x y : V}
    (h : CurrentConnected G (ofEdgeFun G (restrictCur G Q' m)) x y) :
    CurrentConnected G (ofEdgeFun G (restrictCur G Q m)) x y :=
  SimpleGraph.Reachable.mono (show currentSubgraph G (ofEdgeFun G (restrictCur G Q' m)) ≤
      currentSubgraph G (ofEdgeFun G (restrictCur G Q m)) from fun _ _ ha =>
    ⟨ha.1, ha.2.trans (ofEdgeFun_restrictCur_mono G hQ m _)⟩) h

omit [Fintype V] [DecidableEq V] in
/-- A sub-buffer is contained in the buffer when `Pin ≤ Pin'` and `Pext ≤ Pext'`. -/
lemma subBuf_le {Pin Pext Pin' Pext' : Sym2 V → Prop} (hin : ∀ e, Pin e → Pin' e)
    (hext : ∀ e, Pext e → Pext' e) (e : Sym2 V) :
    (¬ Pin' e ∧ ¬ Pext' e) → (¬ Pin e ∧ ¬ Pext e) :=
  fun h => ⟨fun h' => h.1 (hin e h'), fun h' => h.2 (hext e h')⟩

/-- Sub-buffer connectivity implies buffer connectivity. -/
lemma bufConn_mono {Pin Pext Pin' Pext' : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    [DecidablePred Pin'] [DecidablePred Pext'] (hin : ∀ e, Pin e → Pin' e)
    (hext : ∀ e, Pext e → Pext' e) (m : ↥G.edgeFinset → ℕ) {x y : V}
    (h : bufConn G Pin' Pext' m x y) : bufConn G Pin Pext m x y :=
  currentConnected_restrict_mono G (subBuf_le hin hext) m h

omit [DecidableEq V] in
lemma onEdges_mono {P P' : Sym2 V → Prop} (h : ∀ e, P e → P' e) {v : V} (hv : OnEdges G P v) :
    OnEdges G P' v := by
  obtain ⟨e, he, hP, hve⟩ := hv
  exact ⟨e, he, h e hP, hve⟩

/-- **Sub-crossing along a walk.** Let `p` be a walk of `m|_buf` from `x` to a vertex `b` on a
`Pext'` edge, and let `c` be on a `Pin'` edge with `c ↔ x` in the sub-buffer. Then some `c'` on a
`Pin'` edge, buffer-connected to `c`, is joined in the sub-buffer to some `d` on a `Pext'` edge. -/
theorem exists_subCrossing {Pin Pext Pin' Pext' : Sym2 V → Prop} [DecidablePred Pin]
    [DecidablePred Pext] [DecidablePred Pin'] [DecidablePred Pext']
    (hin : ∀ e, Pin e → Pin' e) (hext : ∀ e, Pext e → Pext' e) (m : ↥G.edgeFinset → ℕ)
    {x b : V}
    (p : (currentSubgraph G (ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m))).Walk
      x b)
    (hb : OnEdges G Pext' b) :
    ∀ c, OnEdges G Pin' c → bufConn G Pin' Pext' m c x →
      ∃ c' d, OnEdges G Pin' c' ∧ OnEdges G Pext' d ∧ bufConn G Pin' Pext' m c' d ∧
        bufConn G Pin Pext m c c' := by
  induction p with
  | nil => exact fun c hc hcx => ⟨c, _, hc, hb, hcx, SimpleGraph.Reachable.refl _⟩
  | @cons u v w hadj q ih =>
    intro c hc hcu
    have hG : s(u, v) ∈ G.edgeFinset := G.mem_edgeFinset.2 (G.mem_edgeSet.2 hadj.1)
    have hbuf : CurrentConnected G (ofEdgeFun G (restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m))
        u v := hadj.reachable
    by_cases hI : Pin' s(u, v)
    · obtain ⟨c', d, h1, h2, h3, h4⟩ :=
        ih hb v ⟨s(u, v), hG, hI, Sym2.mem_mk_right u v⟩ (SimpleGraph.Reachable.refl _)
      exact ⟨c', d, h1, h2, h3, SimpleGraph.Reachable.trans
        (SimpleGraph.Reachable.trans (bufConn_mono G hin hext m hcu) hbuf) h4⟩
    · by_cases hO : Pext' s(u, v)
      · exact ⟨c, u, hc, ⟨s(u, v), hG, hO, Sym2.mem_mk_left u v⟩, hcu,
          SimpleGraph.Reachable.refl _⟩
      · refine ih hb c hc (SimpleGraph.Reachable.trans hcu (SimpleGraph.Adj.reachable
          (show (currentSubgraph G (ofEdgeFun G
            (restrictCur G (fun e => ¬ Pin' e ∧ ¬ Pext' e) m))).Adj u v from ⟨hadj.1, ?_⟩)))
        rw [ofEdgeFun_restrictCur_eq G m (Q' := fun e => ¬ Pin' e ∧ ¬ Pext' e)
          (Q := fun e => ¬ Pin e ∧ ¬ Pext e) ⟨hI, hO⟩
          (subBuf_le hin hext _ ⟨hI, hO⟩)]
        exact hadj.2

/-- **Deterministic restriction (P35-C13b, step 1).** Two disjoint crossings of a buffer give
two disjoint crossings of every smaller buffer inside it (`Pin ≤ Pin'`, `Pext ≤ Pext'`). -/
theorem twoDisjointBufferCrossings_mono {Pin Pext Pin' Pext' : Sym2 V → Prop}
    [DecidablePred Pin] [DecidablePred Pext] [DecidablePred Pin'] [DecidablePred Pext']
    (hin : ∀ e, Pin e → Pin' e) (hext : ∀ e, Pext e → Pext' e) {m : ↥G.edgeFinset → ℕ}
    (h : TwoDisjointBufferCrossings G Pin Pext m) : TwoDisjointBufferCrossings G Pin' Pext' m := by
  obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, ⟨p₁⟩, ⟨p₂⟩, h₁₂⟩ := h
  obtain ⟨c₁, d₁, hc₁, hd₁, h₁, hac₁⟩ := exists_subCrossing G hin hext m p₁
    (onEdges_mono G hext hb₁) a₁ (onEdges_mono G hin ha₁) (SimpleGraph.Reachable.refl _)
  obtain ⟨c₂, d₂, hc₂, hd₂, h₂, hac₂⟩ := exists_subCrossing G hin hext m p₂
    (onEdges_mono G hext hb₂) a₂ (onEdges_mono G hin ha₂) (SimpleGraph.Reachable.refl _)
  refine ⟨c₁, c₂, d₁, d₂, hc₁, hc₂, hd₁, hd₂, h₁, h₂, fun hc => h₁₂ ?_⟩
  exact SimpleGraph.Reachable.trans
    (SimpleGraph.Reachable.trans hac₁ (bufConn_mono G hin hext m hc))
    (SimpleGraph.Reachable.symm hac₂)

/-- **All sub-annuli at once.** Two disjoint crossings of `[Pin, Pext]` give two disjoint
crossings of each smaller buffer of a family. -/
theorem twoDisjointBufferCrossings_forall {ι : Type*} {Pin Pext : Sym2 V → Prop}
    {Pin' Pext' : ι → Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    [∀ i, DecidablePred (Pin' i)] [∀ i, DecidablePred (Pext' i)] (I : Finset ι)
    (hin : ∀ i ∈ I, ∀ e, Pin e → Pin' i e) (hext : ∀ i ∈ I, ∀ e, Pext e → Pext' i e)
    {m : ↥G.edgeFinset → ℕ} (h : TwoDisjointBufferCrossings G Pin Pext m) :
    ∀ i ∈ I, TwoDisjointBufferCrossings G (Pin' i) (Pext' i) m :=
  fun i hi => twoDisjointBufferCrossings_mono G (hin i hi) (hext i hi) h

end Restriction

/-! ## B. Sequential zero-hit bound -/

section ZeroHit

variable {Ω : Type*}

open Classical in
/-- `1[no E_i, i ∈ I] ≤ e^{-t N_I}` for `t ≥ 0`. -/
lemma noHit_le_exp (E : ℕ → Ω → Prop) (I : Finset ℕ) {t : ℝ} (_ht : 0 ≤ t) (ω : Ω) :
    (if ∀ i ∈ I, ¬ E i ω then (1 : ℝ) else 0) ≤ Real.exp (-t * (hitPattern E I ω).card) := by
  split_ifs with h
  · have : hitPattern E I ω = ∅ := Finset.filter_false_of_mem h
    rw [this, Finset.card_empty, Nat.cast_zero, mul_zero, Real.exp_zero]
  · exact (Real.exp_pos _).le

open Classical in
/-- **Sequential zero-hit bound (P35-C13b, step 2).** For `c₀ ≤ 1`:
`Z[no E_i, i ∈ I] ≤ (1 - c₀)^{#I} Z[1] + Σ_{k ∈ I} (1 - c₀)^{#{i ∈ I : i < k}} D_k`, the
`t → ∞` limit of #103's `wInt_exp_hitCount_le_deficit`. -/
theorem wInt_noHit_le_deficit {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ : ℝ} (hc₀ : c₀ ≤ 1) (I : Finset ℕ) :
    wInt w (fun ω => if ∀ i ∈ I, ¬ E i ω then 1 else 0) ≤
      (1 - c₀) ^ I.card * wInt w (fun _ => 1) +
        ∑ k ∈ I, (1 - c₀) ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k := by
  set F : ℝ → ℝ := fun a => (1 - c₀ * a) ^ I.card * wInt w (fun _ => 1) +
    a * ∑ k ∈ I, (1 - c₀ * a) ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k with hF
  have hFc : Continuous F := by rw [hF]; fun_prop
  have ha : Tendsto (fun t : ℝ => 1 - Real.exp (-t)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hlim := (hFc.tendsto 1).comp ha
  have hF1 : F 1 = (1 - c₀) ^ I.card * wInt w (fun _ => 1) +
      ∑ k ∈ I, (1 - c₀) ^ (I.filter (· < k)).card * condHitDeficit w E I c₀ k := by
    simp only [hF, mul_one, one_mul]
  rw [hF1] at hlim
  refine ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht => ?_)
  refine le_trans ?_ (wInt_exp_hitCount_le_deficit hw hw0 E hc₀ ht I)
  exact wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun ω => abs_ite_one_zero_le _)
    (summable_mul_of_abs_le hw hw0 fun ω => abs_exp_neg_mul_card_le ht _)
    (noHit_le_exp E I ht)

open Classical in
/-- **Unweighted form.** For `0 ≤ c₀ ≤ 1`:
`Z[no E_i, i ∈ I] ≤ (1 - c₀)^{#I} Z[1] + Σ_{k ∈ I} D_k`. -/
theorem wInt_noHit_le_deficit_sum {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (E : ℕ → Ω → Prop) {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc₀ : c₀ ≤ 1) (I : Finset ℕ) :
    wInt w (fun ω => if ∀ i ∈ I, ¬ E i ω then 1 else 0) ≤
      (1 - c₀) ^ I.card * wInt w (fun _ => 1) + ∑ k ∈ I, condHitDeficit w E I c₀ k := by
  refine (wInt_noHit_le_deficit hw hw0 E hc₀ I).trans (add_le_add_right ?_ _)
  refine Finset.sum_le_sum fun k _ => ?_
  exact mul_le_of_le_one_left (condHitDeficit_nonneg w E I c₀ k)
    (pow_le_one₀ (by linarith) (by linarith))

end ZeroHit

/-! ## C. The single-sub-annulus merge Prop and the reduction -/

section InfiniteVolume

open Classical in
/-- **Merge event of sub-annulus `i`:** the summed current `n₁ + n₂` does **not** have two
disjoint crossings of `[r_i, r_{i+1})` around `u` (its crossing clusters, if any, merge). -/
def ivSubMerge (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ → ℕ) (i : ℕ)
    (p : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) ×
      (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) : Prop :=
  ¬ TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
    (ivOuterEdge n u (r (i + 1))) (pairSumE (graphS 4 (boxFinset 4 n)) p)

/-- The pair weight `Z^{xu} ⊗ Z^{xu}` of `B_n` at `β_c(4)`. -/
noncomputable abbrev ivPairW (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) :
    (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) × (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) →
      ℝ :=
  pairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    (pairSrc x u) (pairSrc x u)

/-- **Named Prop (P35-C13b): conditional merge on sub-annuli.** Eventually in `R` and `n`, for
every chosen block `j`, every `u` and every source `x` with `|x - u|_∞ ≥ ρout R j`: the merge
events `E_i` of the sub-annuli `[r_i, r_{i+1})`, `i < M R`, have summed conditional deficit
(#103's `condHitDeficit` at level `c₀`, under `Z^{xu} ⊗ Z^{xu}`) at most `η R (Z^{xu})²`.
`D_i = 0` says: whatever happens on the outer sub-annuli `i' > i`, the crossing clusters merge in
`[r_i, r_{i+1})` with conditional weight `≥ c₀`. -/
def InfVol4SubAnnulusCondMerge (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 →
      ∑ i ∈ range (M R), condHitDeficit (ivPairW n x u) (ivSubMerge n u (r R j)) (range (M R)) c₀ i
        ≤ η R * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

/-- `Z^{xu} ⊗ Z^{xu}[1] = (Z^{xu})²`. -/
lemma wInt_ivPairW_one (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) :
    wInt (ivPairW n x u) (fun _ => 1) = wInt (ivSingleW n x u) (fun _ => 1) ^ 2 := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hβ := betaC_four_pos.le
  have hs := summable_singleW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u)
  have h0 := singleW_nonneg G hβ hJ (pairSrc x u)
  rw [sq, ← wInt_one_prodW hs hs h0 h0, ← pairW_eq_prodW]

/-- **Sanity:** the Prop holds with `η R = c₀ · M R` for `c₀ ≥ 0` (each deficit is at most
`c₀ Z[1]`); its content is `η → 0` with `c₀ > 0`. -/
theorem subAnnulusCondMerge_trivial (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    InfVol4SubAnnulusCondMerge T ρout M r c₀ fun R => c₀ * M R := by
  refine Eventually.of_forall fun R => Eventually.of_forall fun n j _ u x _ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc x u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x u) (pairSrc x u)
  rw [← wInt_ivPairW_one]
  calc _ ≤ ∑ _i ∈ range (M R), c₀ * wInt (ivPairW n x u) (fun _ => 1) :=
        Finset.sum_le_sum fun i _ => condHitDeficit_le_self hw hw0 _ _ hc₀ i
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

open Classical in
/-- **Reduction (P35-C13b, step 3).** For `0 ≤ c₀ ≤ 1` and sub-radii inside the buffer
(`ρin ≤ r_i`, `r_{i+1} ≤ ρout` for `i < M`), the conditional merge Prop gives #130's far two
disjoint buffer crossings with `ε R = (1 - c₀)^{M R} + η R`. -/
theorem bufferTwoCrossings_of_subAnnulusCondMerge {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hrin : ∀ R j i, i < M R → ρin R j ≤ r R j i)
    (hrout : ∀ R j i, i < M R → r R j (i + 1) ≤ ρout R j)
    (h : InfVol4SubAnnulusCondMerge T ρout M r c₀ η) :
    InfVol4BufferTwoDisjointCrossings T ρin ρout fun R => (1 - c₀) ^ M R + η R := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc x u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x u) (pairSrc x u)
  set E := ivSubMerge n u (r R j)
  have hstep : wInt (ivPairW n x u) (fun p => if TwoDisjointBufferCrossings G
      (ivInnerEdge n u (ρin R j)) (ivOuterEdge n u (ρout R j)) (pairSumE G p) then 1 else 0) ≤
      wInt (ivPairW n x u) (fun p => if ∀ i ∈ range (M R), ¬ E i p then 1 else 0) := by
    refine wInt_mono hw0 (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _)
      (summable_mul_of_abs_le hw hw0 fun p => abs_ite_one_zero_le _) fun p => ?_
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd (fun i hi => ?_) h2
      have hi' := Finset.mem_range.1 hi
      exact not_not.2 (twoDisjointBufferCrossings_mono G
        (fun e he v hv => (he v hv).trans_le (hrin R j i hi'))
        (fun e he v hv => (hrout R j i hi').trans (he v hv)) h1)
    · exact zero_le_one
    · exact le_rfl
  refine hstep.trans ((wInt_noHit_le_deficit_sum hw hw0 E hc0 hc₁ _).trans ?_)
  rw [wInt_ivPairW_one, Finset.card_range, add_mul]
  exact (add_le_add_iff_left _).2 (hn j hj u x hux)

/-! ## D. #134's nested sub-annuli `r_i = ρin^{4^i}`, `i < ⌊log₄ m⌋` -/

/-- Sub-scale radii of block `j`: `r_i = ρin^{4^i}` with `ρin = 4^{m^{2j+1}}`. -/
def ivSubR (m : ℕ → ℕ) (R j i : ℕ) : ℕ := ivGeoHi (m R) j ^ 4 ^ i

/-- Number of sub-annuli: `M(R) = ⌊log₄ m(R)⌋`. -/
noncomputable def ivSubM (m : ℕ → ℕ) (R : ℕ) : ℕ := Nat.log 4 (m R)

lemma ivGeoHi_le_ivSubR (m : ℕ → ℕ) (R j i : ℕ) : ivGeoHi (m R) j ≤ ivSubR m R j i := by
  unfold ivSubR
  exact Nat.le_self_pow (pow_ne_zero _ (by norm_num)) _

lemma ivSubR_succ_le_out {m : ℕ → ℕ} (hm : ∀ R, 1 ≤ m R) (R j i : ℕ) (hi : i < ivSubM m R) :
    ivSubR m R j (i + 1) ≤ ivGeoOut (m R) j :=
  ivGeoHi_pow_four_pow_le (four_pow_le_of_le_log (by have := hm R; omega) hi) j

/-- **Reduction on #134's blocks.** -/
theorem bufferTwoCrossings_geo_of_subAnnulusCondMerge {m : ℕ → ℕ} (hm : ∀ R, 1 ≤ m R)
    {T : ℕ → Finset ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4SubAnnulusCondMerge T (fun R j => ivGeoOut (m R) j) (ivSubM m) (ivSubR m) c₀ η) :
    InfVol4BufferTwoDisjointCrossings T (fun R j => ivGeoHi (m R) j)
      (fun R j => ivGeoOut (m R) j) fun R => (1 - c₀) ^ ivSubM m R + η R :=
  bufferTwoCrossings_of_subAnnulusCondMerge hc0 hc₁
    (fun R j i _ => ivGeoHi_le_ivSubR m R j i) (fun R j i hi => ivSubR_succ_le_out hm R j i hi) h

/-- **`ε → 0`:** for `0 < c₀ ≤ 1`, `M → ∞` and `η → 0`, `(1 - c₀)^M + η → 0`. -/
theorem tendsto_subMerge_eps {M : ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (hc0 : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (hM : Tendsto M atTop atTop) (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun R => (1 - c₀) ^ M R + η R) atTop (𝓝 0) := by
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - c₀) (by linarith)
    (by linarith)).comp hM
  simpa using hp.add hη

/-- `M(R) = ⌊log₄ m(L R)⌋ → ∞` for #134's exponent. -/
theorem tendsto_ivSubM_grow {L : ℕ → ℕ} (hL : Tendsto L atTop atTop) :
    Tendsto (ivSubM fun R => ivGrowM (L R)) atTop atTop :=
  tendsto_log_four_ivGrowM hL

/-- **Headline (P35-C13b):** #137's clean two-crossings headline with #130's far two disjoint
buffer crossings replaced by the conditional merge Prop on the `⌊log₄ m(R)⌋` nested sub-annuli
`[ρin^{4^i}, ρin^{4^{i+1}})` (`0 < c₁ ≤ 1`, `η'' → 0`). -/
theorem adc_4d_infinite_volume_block_wick_of_growingExponent_clean_subMerge
    {Good : IvGoodPoint} {c₀ c₁ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hc₁ : 0 < c₁)
    (hc₁₁ : c₁ ≤ 1) {η η' η'' ε' : ℕ → ℝ} (hη : ∀ R, 0 ≤ η R) (hη' : ∀ R, 0 ≤ η' R)
    (hη'' : ∀ R, 0 ≤ η'' R) (hε' : ∀ R, 0 ≤ ε' R) (hηt : Tendsto η atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0)) (hη''t : Tendsto η'' atTop (𝓝 0))
    (hε't : Tendsto ε' atTop (𝓝 0))
    (hon : InfVol4WideMomentRatioOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good c₀ η)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hmerge : InfVol4SubAnnulusCondMerge
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (ivSubM fun R => ivGrowM (Nat.sqrt (Nat.sqrt R)))
      (ivSubR fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) c₁ η'')
    (hnear : InfVol4NearBufferTwoDisjointCrossings
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) ε') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have hm1 : ∀ R, 1 ≤ ivGrowM (Nat.sqrt (Nat.sqrt R)) := fun R =>
    le_trans (by norm_num) (four_le_ivGrowM _)
  exact adc_4d_infinite_volume_block_wick_of_growingExponent_clean_twoCrossings hc₀ hc₀₁ hη hη'
    (fun R => add_nonneg (pow_nonneg (by linarith) _) (hη'' R)) hε' hηt hη't
    (tendsto_subMerge_eps hc₁ hc₁₁ (tendsto_ivSubM_grow hL) hη''t) hε't hon hbad
    (bufferTwoCrossings_geo_of_subAnnulusCondMerge hm1 hc₁.le hc₁₁ hmerge) hnear

end InfiniteVolume

end Triviality
end Ising
end StatMech
