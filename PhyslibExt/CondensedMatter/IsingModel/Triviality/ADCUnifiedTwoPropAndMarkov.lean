/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCNearBufferUncond
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSubAnnulusMergeReduction
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCWideMomentRatioSplit

/-!
# Unified two-Prop ADC headline and a domain-Markov reduction of the merge Prop (P35-C14a)

## 1. Unified headline (proved)

`adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMerge`: the 4D critical block-spin Wick
limit and `m₂ → ∞` on #134's growing-exponent blocks, resting only on

* #132's wide moment split (`InfVol4WideFirstMomentLowerOn`, `InfVol4WideSecondMomentUpperOn`),
* #125's `InfVol4BadSourceWeight`,
* #140's `InfVol4SubAnnulusCondMerge`.

The near-source crossings are #139's unconditional bound, the glue is #128 / #134's, and #137
removed the buffer weight.

## 2. Domain-Markov reduction (proved, any finite graph)

`condHitDeficit_le_of_split`: if `Ω ≃ A × B`, the events above `k` read only `A` and `E_k`
reads only `B`, the conditional deficit of #103 is at most
`Σ_a max 0 (c₀ Z[a, ·] - Z[a, E_k])`. The positive part of a sum is at most the sum of the
positive parts, and each `a` has exactly one hit pattern.

`condHitDeficit_crossing_le`: for pairs of currents with sources `(A, A)`, split the edges into
`Q` (exterior) and `¬Q` (interior). If every buffer of the events above `k` lies in `Q` and the
buffer of `E_k` lies in `¬Q`, then

`condHitDeficit ≤ Σ_{(a₁, a₂) on Q} w(a₁) w(a₂) max 0 (c₀ Z_{¬Q}^{B₁,B₂}[1] - Z_{¬Q}^{B₁,B₂}[E_k])`

with `B_l = ∂a_l ∆ A`: the weight factorises over the two edge sets (`pairW_pairSplit_symm`), and
the sources of `a + b` are `∂a ∆ ∂b`.

## 3. Finding: #140's sub-buffers overlap, so the split needs half-open sub-buffers

The packet asked to split at `E_ext = ivOuterEdge n u r_{i+1}`. #140's event `E_i` uses the
buffer `[r_i, r_{i+1})` with exterior `ivOuterEdge n u r_{i+1}`, so its buffer is the edges with
an endpoint at distance `≥ r_i` and one at distance `< r_{i+1}`. That buffer **contains the edges
straddling the sphere at `r_{i+1}`**, and so does the buffer of `E_{i+1}`. Those edges lie in
neither `E_ext` (one endpoint is at distance `r_{i+1} - 1`) nor can be moved out of `E_i`. So the
claim "every edge of `E_{i'}`, `i' > i`, lies in `E_ext`" fails at `i' = i + 1`, and no edge
split makes `E_i` and the pattern above `i` independent.

Fix: `ivSubMergeD` uses the exterior `¬ ivInnerEdge n u r_{i+1}` (some endpoint at distance
`≥ r_{i+1}`). Its buffer is the edges inside `B(u, r_{i+1})` with an endpoint at distance
`≥ r_i`; consecutive buffers are disjoint. #140's restriction lemma still applies
(`bufferTwoCrossings_of_subAnnulusCondMergeD`), so the variant Prop
`InfVol4SubAnnulusCondMergeD` gives the same headline
(`adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMergeD`). With `Q = ¬ ivInnerEdge r_{i+1}`
the split is exact (`ivSubMergeD_condHitDeficit_le`).

## 4. Corollary (proved)

`subAnnulusCondMergeD_zero_of_ball`: a uniform finite-ball bound
`c₀ Z_{B(u, r_{i+1})}^{B₁, B₂}[1] ≤ Z_{B(u, r_{i+1})}^{B₁, B₂}[E_i]` for every exterior pair gives
`InfVol4SubAnnulusCondMergeD` with `η ≡ 0`, and
`adc_4d_infinite_volume_block_wick_of_momentSplit_of_ballMerge` is the headline on it.

The deficit is normalised as #103 and #140 (`c₀ Z[T] - Z[E, T]`), so the ball condition is the
conditional probability bound `P[E_i] ≥ c₀` with no rescaling of `c₀`.

## What stays open

The finite-ball merge bound itself (uniform in the exterior pair, i.e. in the boundary sources
`∂a_l` on the edges meeting the sphere), the two moment Props and `BadSourceWeight`.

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
open scoped symmDiff

/-! ## A. Abstract domain-Markov bound for the conditional deficit -/

section Markov

variable {Ω A B : Type*}

open Classical in
/-- **Domain-Markov bound (abstract).** If `Ω ≃ A × B`, the hit pattern above `k` depends only
on the `A` part and `E_k` only on the `B` part, then
`condHitDeficit ≤ Σ_a max 0 (c₀ Z[a, ·] - Z[a, E_k])`. -/
theorem condHitDeficit_le_of_split {w : Ω → ℝ} (hw : Summable w) (hw0 : ∀ ω, 0 ≤ w ω)
    (e : Ω ≃ A × B) (E : ℕ → Ω → Prop) (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ)
    (Hx : A → Finset ℕ) (hH : ∀ a b, hitPattern E (I.filter (k < ·)) (e.symm (a, b)) = Hx a)
    (Ein : B → Prop) (hEk : ∀ a b, E k (e.symm (a, b)) ↔ Ein b) :
    condHitDeficit w E I c₀ k ≤
      ∑' a, max 0 (c₀ * ∑' b, w (e.symm (a, b)) -
        ∑' b, w (e.symm (a, b)) * (if Ein b then 1 else 0)) := by
  have hW : Summable fun p : A × B => w (e.symm p) := (e.symm.summable_iff).2 hw
  have hW0 : ∀ p : A × B, 0 ≤ w (e.symm p) := fun p => hw0 _
  have hfib : ∀ a, Summable fun b => w (e.symm (a, b)) := fun a => hW.prod_factor a
  have hfibE : ∀ a, Summable fun b => w (e.symm (a, b)) * (if Ein b then (1 : ℝ) else 0) :=
    fun a => summable_mul_of_abs_le (hfib a) (fun b => hW0 _) fun b => abs_ite_one_zero_le _
  have hS : Summable fun a => ∑' b, w (e.symm (a, b)) := hW.prod
  have hS0 : ∀ a, 0 ≤ ∑' b, w (e.symm (a, b)) := fun a => tsum_nonneg fun b => hW0 _
  have hSE0 : ∀ a, 0 ≤ ∑' b, w (e.symm (a, b)) * (if Ein b then (1 : ℝ) else 0) := fun a =>
    tsum_nonneg fun b => mul_nonneg (hW0 _) (by split_ifs <;> norm_num)
  have hSEle : ∀ a, ∑' b, w (e.symm (a, b)) * (if Ein b then (1 : ℝ) else 0) ≤
      ∑' b, w (e.symm (a, b)) := fun a =>
    (hfibE a).tsum_le_tsum (fun b => by
      have := hW0 (a, b)
      split_ifs <;> simp [this]) (hfib a)
  have hSE : Summable fun a => ∑' b, w (e.symm (a, b)) * (if Ein b then (1 : ℝ) else 0) :=
    Summable.of_nonneg_of_le hSE0 hSEle hS
  -- integrals over `Ω` as iterated sums over `A × B`
  have key : ∀ F : Ω → ℝ, (∀ ω, |F ω| ≤ 1) →
      wInt w F = ∑' a, ∑' b, w (e.symm (a, b)) * F (e.symm (a, b)) := by
    intro F hF
    have hs : Summable fun p : A × B => w (e.symm p) * F (e.symm p) :=
      summable_mul_of_abs_le hW hW0 fun p => hF _
    unfold wInt
    rw [← e.symm.tsum_eq (fun ω => w ω * F ω)]
    exact hs.tsum_prod' fun a => hs.prod_factor a
  set s := I.filter (k < ·) with hs
  set D : A → ℝ := fun a => c₀ * ∑' b, w (e.symm (a, b)) -
    ∑' b, w (e.symm (a, b)) * (if Ein b then 1 else 0) with hD
  have hDsum : ∀ T : Finset ℕ, Summable fun a => D a * (if Hx a = T then (1 : ℝ) else 0) := by
    intro T
    have h1 := (summable_mul_of_abs_le hS hS0 fun a => abs_ite_one_zero_le (Hx a = T)).mul_left c₀
    have h2 := summable_mul_of_abs_le hSE hSE0 fun a => abs_ite_one_zero_le (Hx a = T)
    refine (h1.sub h2).congr fun a => ?_
    simp only [hD]
    ring
  have hDp0 : ∀ a, 0 ≤ max 0 (D a) := fun a => le_max_left _ _
  have hDple : ∀ a, max 0 (D a) ≤ c₀ * ∑' b, w (e.symm (a, b)) := fun a =>
    max_le (mul_nonneg hc₀ (hS0 a)) (by simp only [hD]; linarith [hSE0 a])
  have hDp : Summable fun a => max 0 (D a) :=
    Summable.of_nonneg_of_le hDp0 hDple (hS.mul_left c₀)
  have hDpT : ∀ T : Finset ℕ,
      Summable fun a => max 0 (D a) * (if Hx a = T then (1 : ℝ) else 0) := fun T =>
    summable_mul_of_abs_le hDp hDp0 fun a => abs_ite_one_zero_le _
  have hT : ∀ T : Finset ℕ,
      c₀ * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
        wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T then 1 else 0) =
      ∑' a, D a * (if Hx a = T then 1 else 0) := by
    intro T
    rw [key _ (fun ω => abs_ite_one_zero_le _), key _ (fun ω => abs_ite_one_zero_le _)]
    have h1 : ∀ a, ∑' b, w (e.symm (a, b)) *
        (if hitPattern E s (e.symm (a, b)) = T then (1 : ℝ) else 0) =
        (∑' b, w (e.symm (a, b))) * (if Hx a = T then 1 else 0) := by
      intro a
      simp_rw [hH a]
      exact tsum_mul_right
    have h2 : ∀ a, ∑' b, w (e.symm (a, b)) *
        (if E k (e.symm (a, b)) ∧ hitPattern E s (e.symm (a, b)) = T then (1 : ℝ) else 0) =
        (∑' b, w (e.symm (a, b)) * (if Ein b then 1 else 0)) * (if Hx a = T then 1 else 0) := by
      intro a
      rw [← tsum_mul_right]
      refine tsum_congr fun b => ?_
      rw [hH a, propext (hEk a b)]
      split_ifs <;> simp_all
    simp_rw [h1, h2]
    rw [← tsum_mul_left, ← (summable_mul_of_abs_le hS hS0 fun a =>
        abs_ite_one_zero_le (Hx a = T)).mul_left c₀ |>.tsum_sub
      (summable_mul_of_abs_le hSE hSE0 fun a => abs_ite_one_zero_le (Hx a = T))]
    refine tsum_congr fun a => ?_
    simp only [hD]
    ring
  unfold condHitDeficit
  rw [← hs]
  calc ∑ T ∈ s.powerset, max 0 (c₀ * wInt w (fun ω => if hitPattern E s ω = T then 1 else 0) -
          wInt w (fun ω => if E k ω ∧ hitPattern E s ω = T then 1 else 0))
      = ∑ T ∈ s.powerset, max 0 (∑' a, D a * (if Hx a = T then 1 else 0)) :=
        Finset.sum_congr rfl fun T _ => by rw [hT T]
    _ ≤ ∑ T ∈ s.powerset, ∑' a, max 0 (D a) * (if Hx a = T then 1 else 0) := by
        refine Finset.sum_le_sum fun T _ => max_le (tsum_nonneg fun a =>
          mul_nonneg (hDp0 a) (by split_ifs <;> norm_num)) ?_
        refine (hDsum T).tsum_le_tsum (fun a => ?_) (hDpT T)
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by split_ifs <;> norm_num)
    _ = ∑' a, ∑ T ∈ s.powerset, max 0 (D a) * (if Hx a = T then 1 else 0) :=
        (Summable.tsum_finsetSum fun T _ => hDpT T).symm
    _ ≤ ∑' a, max 0 (D a) := by
        refine (summable_sum fun T _ => hDpT T).tsum_le_tsum (fun a => ?_) hDp
        rw [← Finset.mul_sum, Finset.sum_ite_eq]
        split_ifs <;> simp [hDp0 a]

end Markov

/-! ## B. Splitting currents along an edge set -/

section Split

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Edge functions supported on the edges in `Q`. -/
abbrev CurOn (Q : Sym2 V → Prop) : Type _ := {m : ↥G.edgeFinset → ℕ // ∀ e, ¬ Q e.1 → m e = 0}

open Classical in
/-- `m ↦ (m|_Q, m|_{¬Q})`, inverse `(a, b) ↦ a + b`. -/
noncomputable def curSplit (Q : Sym2 V → Prop) :
    (↥G.edgeFinset → ℕ) ≃ CurOn G Q × CurOn G (fun e => ¬ Q e) where
  toFun m := (⟨restrictCur G Q m, fun e he => by simp [restrictCur, he]⟩,
    ⟨restrictCur G (fun e => ¬ Q e) m, fun e he => by simp [restrictCur, he]⟩)
  invFun p := fun e => p.1.1 e + p.2.1 e
  left_inv m := by
    funext e
    simp only [restrictCur]
    split_ifs <;> omega
  right_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    refine Prod.ext (Subtype.ext (funext fun e => ?_)) (Subtype.ext (funext fun e => ?_))
    · simp only [restrictCur]
      by_cases h : Q e.1
      · rw [ite_eq_left h, hb e (not_not.2 h), add_zero]
      · rw [ite_eq_right h, ha e h]
    · simp only [restrictCur]
      by_cases h : Q e.1
      · rw [ite_eq_right (not_not.2 h), hb e (not_not.2 h)]
      · rw [ite_eq_left h, ha e h, zero_add]

/-- The pair split: `((n₁, n₂)) ↦ ((n₁|_Q, n₂|_Q), (n₁|_{¬Q}, n₂|_{¬Q}))`. -/
noncomputable def pairSplit (Q : Sym2 V → Prop) :
    (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) ≃
      (CurOn G Q × CurOn G Q) × (CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :=
  ((curSplit G Q).prodCongr (curSplit G Q)).trans (Equiv.prodProdProdComm _ _ _ _)

omit [DecidableEq V] in
lemma pairSplit_symm_apply (Q : Sym2 V → Prop) (a₁ a₂ : CurOn G Q)
    (b₁ b₂ : CurOn G (fun e => ¬ Q e)) :
    (pairSplit G Q).symm ((a₁, a₂), (b₁, b₂)) =
      (fun e => a₁.1 e + b₁.1 e, fun e => a₂.1 e + b₂.1 e) := rfl

omit [DecidableEq V] in
lemma curOn_disjoint {Q : Sym2 V → Prop} (a : CurOn G Q) (b : CurOn G (fun e => ¬ Q e))
    (e : ↥G.edgeFinset) : a.1 e = 0 ∨ b.1 e = 0 := by
  by_cases h : Q e.1
  · exact Or.inr (b.2 e (not_not.2 h))
  · exact Or.inl (a.2 e h)

/-- The current weight factorises over disjoint supports. -/
lemma weight_ofEdgeFun_add_of_disjoint (β : ℝ) (J : Sym2 V → ℝ) (a b : ↥G.edgeFinset → ℕ)
    (h : ∀ e, a e = 0 ∨ b e = 0) :
    weight G β J (ofEdgeFun G fun e => a e + b e) =
      weight G β J (ofEdgeFun G a) * weight G β J (ofEdgeFun G b) := by
  rw [weight_ofEdgeFun, weight_ofEdgeFun, weight_ofEdgeFun, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rcases h e with h | h <;> simp [h]

/-- `∂(a + b) = ∂a ∆ ∂b`. -/
lemma sources_ofEdgeFun_add_symmDiff (a b : ↥G.edgeFinset → ℕ) :
    Sharpness.sources G (ofEdgeFun G fun e => a e + b e) =
      Sharpness.sources G (ofEdgeFun G a) ∆ Sharpness.sources G (ofEdgeFun G b) := by
  rw [← ofEdgeFun_add, Sharpness.sources_add]

/-- **Single-current split:** `w_A(a + b) = w(a) · w_{∂a ∆ A}(b)` on disjoint supports. -/
lemma singleW_add_of_disjoint (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V) (a b : ↥G.edgeFinset → ℕ)
    (h : ∀ e, a e = 0 ∨ b e = 0) :
    singleW G β J A (fun e => a e + b e) =
      weight G β J (ofEdgeFun G a) *
        singleW G β J (Sharpness.sources G (ofEdgeFun G a) ∆ A) b := by
  unfold singleW
  rw [sources_ofEdgeFun_add_symmDiff, weight_ofEdgeFun_add_of_disjoint G β J a b h]
  have hiff : Sharpness.sources G (ofEdgeFun G a) ∆ Sharpness.sources G (ofEdgeFun G b) = A ↔
      Sharpness.sources G (ofEdgeFun G b) = Sharpness.sources G (ofEdgeFun G a) ∆ A :=
    ⟨fun h => by rw [← h, symmDiff_symmDiff_cancel_left],
      fun h => by rw [h, symmDiff_symmDiff_cancel_left]⟩
  by_cases hb : Sharpness.sources G (ofEdgeFun G b) = Sharpness.sources G (ofEdgeFun G a) ∆ A
  · rw [ite_eq_left (hiff.2 hb), ite_eq_left hb]
  · rw [ite_eq_right (mt hiff.1 hb), ite_eq_right hb, mul_zero]

/-- Exterior weight `w(a₁) w(a₂)` of an exterior pair. -/
noncomputable def extW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop)
    (a : CurOn G Q × CurOn G Q) : ℝ :=
  weight G β J (ofEdgeFun G a.1.1) * weight G β J (ofEdgeFun G a.2.1)

/-- Interior pair weight with the sources `B_l = ∂a_l ∆ A` left by the exterior pair `a`. -/
noncomputable def inPairW (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    (a : CurOn G Q × CurOn G Q) (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    ℝ :=
  pairW G β J (Sharpness.sources G (ofEdgeFun G a.1.1) ∆ A)
    (Sharpness.sources G (ofEdgeFun G a.2.1) ∆ A) (b.1.1, b.2.1)

/-- **Pair weight split:** `w_{A,A}(a + b) = w(a₁) w(a₂) · w_{B₁,B₂}(b)`. -/
lemma pairW_pairSplit_symm (β : ℝ) (J : Sym2 V → ℝ) (Q : Sym2 V → Prop) (A : Finset V)
    (a : CurOn G Q × CurOn G Q) (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    pairW G β J A A ((pairSplit G Q).symm (a, b)) = extW G β J Q a * inPairW G β J Q A a b := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  rw [pairSplit_symm_apply, pairW_eq_prodW]
  unfold prodW extW inPairW
  rw [pairW_eq_prodW]
  unfold prodW
  rw [singleW_add_of_disjoint G β J A _ _ (curOn_disjoint G a₁ b₁),
    singleW_add_of_disjoint G β J A _ _ (curOn_disjoint G a₂ b₂)]
  ring

lemma extW_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (Q : Sym2 V → Prop) (a : CurOn G Q × CurOn G Q) : 0 ≤ extW G β J Q a := by
  have h : ∀ m : ↥G.edgeFinset → ℕ, 0 ≤ weight G β J (ofEdgeFun G m) := fun m => by
    rw [weight_ofEdgeFun]
    exact Finset.prod_nonneg fun e _ =>
      div_nonneg (pow_nonneg (mul_nonneg hβ (hJ e.1 e.2)) _) (by positivity)
  exact mul_nonneg (h _) (h _)

/-- Two disjoint crossings only read the current on their buffer. -/
lemma twoCross_congr {Pin Pext S : Sym2 V → Prop} [DecidablePred Pin] [DecidablePred Pext]
    [DecidablePred S] (hS : ∀ e, ¬ Pin e ∧ ¬ Pext e → S e) {m m' : ↥G.edgeFinset → ℕ}
    (h : restrictCur G S m = restrictCur G S m') :
    TwoDisjointBufferCrossings G Pin Pext m ↔ TwoDisjointBufferCrossings G Pin Pext m' := by
  have hb : restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m =
      restrictCur G (fun e => ¬ Pin e ∧ ¬ Pext e) m' := by
    funext e
    have he := congrFun h e
    simp only [restrictCur] at he ⊢
    split_ifs with h1
    · rwa [ite_eq_left (hS _ h1), ite_eq_left (hS _ h1)] at he
    · rfl
  unfold TwoDisjointBufferCrossings
  simp only [bufConn, hb]

open Classical in
omit [DecidableEq V] in
lemma restrictCur_pairSumE_split_in (Q : Sym2 V → Prop) (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    restrictCur G (fun e => ¬ Q e) (pairSumE G ((pairSplit G Q).symm (a, b))) =
      restrictCur G (fun e => ¬ Q e) (pairSumE G (b.1.1, b.2.1)) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  funext e
  rw [pairSplit_symm_apply]
  by_cases h : Q e.1
  · simp [restrictCur, h]
  · simp [restrictCur, pairSumE, h, a₁.2 e h, a₂.2 e h]

open Classical in
omit [DecidableEq V] in
lemma restrictCur_pairSumE_split_ext (Q : Sym2 V → Prop) (a : CurOn G Q × CurOn G Q)
    (b : CurOn G (fun e => ¬ Q e) × CurOn G (fun e => ¬ Q e)) :
    restrictCur G Q (pairSumE G ((pairSplit G Q).symm (a, b))) =
      restrictCur G Q (pairSumE G (a.1.1, a.2.1)) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  funext e
  rw [pairSplit_symm_apply]
  by_cases h : Q e.1
  · simp [restrictCur, pairSumE, h, b₁.2 e (not_not.2 h), b₂.2 e (not_not.2 h)]
  · simp [restrictCur, h]

open Classical in
/-- **Domain-Markov bound for crossing events (P35-C14a, part 2).** Pairs of currents with
sources `(A, A)`; edges split into the exterior `Q` and the interior `¬Q`; `E_j` = no two
disjoint crossings of the buffer `(Pin j, Pext j)`. If the buffers of the events above `k` lie
in `Q` and the buffer of `E_k` lies in `¬Q`:
`condHitDeficit ≤ Σ_{a on Q} w(a₁) w(a₂) max 0 (c₀ Z_{¬Q}^{B₁,B₂}[1] - Z_{¬Q}^{B₁,B₂}[E_k])`,
`B_l = ∂a_l ∆ A`. -/
theorem condHitDeficit_crossing_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (Q : Sym2 V → Prop)
    (E : ℕ → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop)
    (Pin Pext : ℕ → Sym2 V → Prop) [∀ j, DecidablePred (Pin j)] [∀ j, DecidablePred (Pext j)]
    (hE : ∀ j p, E j p ↔ ¬ TwoDisjointBufferCrossings G (Pin j) (Pext j) (pairSumE G p))
    (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (k : ℕ)
    (hin : ∀ e, ¬ Pin k e ∧ ¬ Pext k e → ¬ Q e)
    (hext : ∀ j ∈ I, k < j → ∀ e, ¬ Pin j e ∧ ¬ Pext j e → Q e) :
    condHitDeficit (pairW G β J A A) E I c₀ k ≤
      ∑' a, extW G β J Q a * max 0 (c₀ * wInt (inPairW G β J Q A a) (fun _ => 1) -
        wInt (inPairW G β J Q A a) (fun b => if E k (b.1.1, b.2.1) then 1 else 0)) := by
  have hw := summable_pairW G β J A A
  have hw0 := pairW_nonneg G hβ hJ A A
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
  simp_rw [pairW_pairSplit_symm]
  unfold wInt
  simp_rw [mul_one, mul_assoc]
  rw [tsum_mul_left, tsum_mul_left]
  have hx := extW_nonneg G hβ hJ Q a
  rw [show ∀ S SE : ℝ, c₀ * (extW G β J Q a * S) - extW G β J Q a * SE =
      extW G β J Q a * (c₀ * S - SE) from fun S SE => by ring, mul_max_of_nonneg _ _ hx,
    mul_zero]

end Split

/-! ## C. Infinite volume: half-open sub-buffers -/

section InfiniteVolume

open Classical in
/-- **Merge event of the half-open sub-annulus `i`:** `n₁ + n₂` has no two disjoint crossings
of the buffer from `B(u, r_i)` to the edges leaving `B(u, r_{i+1})` (exterior
`¬ ivInnerEdge n u r_{i+1}`). Unlike #140's `ivSubMerge`, consecutive buffers are disjoint. -/
def ivSubMergeD (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r : ℕ → ℕ) (i : ℕ)
    (p : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) ×
      (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) : Prop :=
  ¬ TwoDisjointBufferCrossings (graphS 4 (boxFinset 4 n)) (ivInnerEdge n u (r i))
    (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSumE (graphS 4 (boxFinset 4 n)) p)

/-- **Named Prop (P35-C14a): conditional merge on half-open sub-annuli.** #140's
`InfVol4SubAnnulusCondMerge` with `ivSubMergeD` in place of `ivSubMerge`. -/
def InfVol4SubAnnulusCondMergeD (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) (c₀ : ℝ) (η : ℕ → ℝ) : Prop :=
  ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
    ρout R j ≤ supDist u.1 x.1 →
      ∑ i ∈ range (M R), condHitDeficit (ivPairW n x u) (ivSubMergeD n u (r R j)) (range (M R)) c₀ i
        ≤ η R * wInt (ivSingleW n x u) (fun _ => 1) ^ 2

/-- **Sanity:** the half-open Prop holds with `η R = c₀ · M R` for `c₀ ≥ 0`; its content is
`η → 0` with `c₀ > 0`. -/
theorem subAnnulusCondMergeD_trivial (T : ℕ → Finset ℕ) (ρout : ℕ → ℕ → ℕ) (M : ℕ → ℕ)
    (r : ℕ → ℕ → ℕ → ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    InfVol4SubAnnulusCondMergeD T ρout M r c₀ fun R => c₀ * M R := by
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

/-- Every edge leaving `B(u, ρout)` leaves `B(u, r)` for `r ≤ ρout`. -/
lemma not_ivInnerEdge_of_ivOuterEdge {n : ℕ} {u : {v // v ∈ boxFinset 4 n}} {r ρ : ℕ}
    (hr : r ≤ ρ) (e : Sym2 {v // v ∈ boxFinset 4 n}) (he : ivOuterEdge n u ρ e) :
    ¬ ivInnerEdge n u r e := by
  revert he
  refine Sym2.ind (fun a b => ?_) e
  intro he hin
  have h1 := he a (Sym2.mem_mk_left a b)
  have h2 := hin a (Sym2.mem_mk_left a b)
  omega

open Classical in
/-- **Reduction (P35-C14a):** the half-open merge Prop gives #130's far two disjoint buffer
crossings with `ε R = (1 - c₀)^{M R} + η R`, for sub-radii inside the buffer. -/
theorem bufferTwoCrossings_of_subAnnulusCondMergeD {T : ℕ → Finset ℕ} {ρin ρout : ℕ → ℕ → ℕ}
    {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (hrin : ∀ R j i, i < M R → ρin R j ≤ r R j i)
    (hrout : ∀ R j i, i < M R → r R j (i + 1) ≤ ρout R j)
    (h : InfVol4SubAnnulusCondMergeD T ρout M r c₀ η) :
    InfVol4BufferTwoDisjointCrossings T ρin ρout fun R => (1 - c₀) ^ M R + η R := by
  filter_upwards [h] with R hR
  filter_upwards [hR] with n hn j hj u x hux
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  have hw := summable_pairW G (Ising.betaC 4) (unitEdgeCoupling G) (pairSrc x u) (pairSrc x u)
  have hw0 := pairW_nonneg G betaC_four_pos.le hJ (pairSrc x u) (pairSrc x u)
  set E := ivSubMergeD n u (r R j)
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
        (fun e he => not_ivInnerEdge_of_ivOuterEdge (hrout R j i hi') e he) h1)
    · exact zero_le_one
    · exact le_rfl
  refine hstep.trans ((wInt_noHit_le_deficit_sum hw hw0 E hc0 hc₁ _).trans ?_)
  rw [wInt_ivPairW_one, Finset.card_range, add_mul]
  exact (add_le_add_iff_left _).2 (hn j hj u x hux)

/-- `i ↦ ρin^{4^i}` is monotone. -/
lemma ivSubR_mono (m : ℕ → ℕ) (R j : ℕ) : Monotone (ivSubR m R j) := by
  intro i i' h
  unfold ivSubR
  exact Nat.pow_le_pow_right (by unfold ivGeoHi; positivity)
    (Nat.pow_le_pow_right (by norm_num) h)

/-- **Reduction on #134's blocks** (half-open sub-annuli). -/
theorem bufferTwoCrossings_geo_of_subAnnulusCondMergeD {m : ℕ → ℕ} (hm : ∀ R, 1 ≤ m R)
    {T : ℕ → Finset ℕ} {c₀ : ℝ} {η : ℕ → ℝ} (hc0 : 0 ≤ c₀) (hc₁ : c₀ ≤ 1)
    (h : InfVol4SubAnnulusCondMergeD T (fun R j => ivGeoOut (m R) j) (ivSubM m) (ivSubR m) c₀
      η) :
    InfVol4BufferTwoDisjointCrossings T (fun R j => ivGeoHi (m R) j)
      (fun R j => ivGeoOut (m R) j) fun R => (1 - c₀) ^ ivSubM m R + η R :=
  bufferTwoCrossings_of_subAnnulusCondMergeD hc0 hc₁
    (fun R j i _ => ivGeoHi_le_ivSubR m R j i) (fun R j i hi => ivSubR_succ_le_out hm R j i hi) h

open Classical in
/-- **Exact domain-Markov reduction (P35-C14a, part 2).** For monotone radii, split at
`Q = ¬ ivInnerEdge n u r_{i+1}` (edges leaving `B(u, r_{i+1})`). Every buffer of `E_{i'}`,
`i' > i`, lies in `Q` and the buffer of `E_i` lies in `¬Q`, so
`condHitDeficit ≤ Σ_{(a₁, a₂) on Q} w(a₁) w(a₂) max 0 (c₀ Z^{B₁,B₂}[1] - Z^{B₁,B₂}[E_i])` with the
interior pair weight on the edges inside `B(u, r_{i+1})` and `B_l = ∂a_l ∆ {x, u}`. -/
theorem ivSubMergeD_condHitDeficit_le (n : ℕ) (x u : {v // v ∈ boxFinset 4 n}) {r : ℕ → ℕ}
    (hr : Monotone r) (I : Finset ℕ) {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (i : ℕ) :
    condHitDeficit (ivPairW n x u) (ivSubMergeD n u r) I c₀ i ≤
      ∑' a, extW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (fun e => ¬ ivInnerEdge n u (r (i + 1)) e)
          a *
        max 0 (c₀ * wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSrc x u) a) (fun _ => 1) -
          wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (pairSrc x u) a)
            (fun b => if ivSubMergeD n u r i (b.1.1, b.2.1) then 1 else 0)) := by
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  refine condHitDeficit_crossing_le G betaC_four_pos.le hJ (pairSrc x u)
    (fun e => ¬ ivInnerEdge n u (r (i + 1)) e) (ivSubMergeD n u r) (fun j => ivInnerEdge n u (r j))
    (fun j e => ¬ ivInnerEdge n u (r (j + 1)) e) (fun _ _ => Iff.rfl) I hc₀ i (fun e h => h.2) ?_
  intro j _ hij e he hin
  refine he.1 fun v hv => lt_of_lt_of_le (hin v hv) (hr (Nat.succ_le_of_lt hij))

open Classical in
/-- **Corollary: a uniform finite-ball merge bound gives `η ≡ 0`.** If for every exterior pair
`a` on the edges leaving `B(u, r_{i+1})` the interior pair weight with sources
`B_l = ∂a_l ∆ {x, u}` satisfies `c₀ Z^{B₁,B₂}[1] ≤ Z^{B₁,B₂}[E_i]`, then
`InfVol4SubAnnulusCondMergeD` holds with `η = 0`. -/
theorem subAnnulusCondMergeD_zero_of_ball {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hr : ∀ R j, Monotone (r R j))
    (hball : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R, ∀ a,
        c₀ * wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) (pairSrc x u) a) (fun _ => 1) ≤
          wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u (r R j (i + 1)) e) (pairSrc x u) a)
            (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0)) :
    InfVol4SubAnnulusCondMergeD T ρout M r c₀ fun _ => 0 := by
  filter_upwards [hball] with R hR
  filter_upwards [hR] with n hn j hj u x hux
  rw [zero_mul]
  refine Finset.sum_nonpos fun i hi => ?_
  refine (ivSubMergeD_condHitDeficit_le n x u (hr R j) _ hc₀ i).trans (le_of_eq ?_)
  refine (tsum_congr fun a => ?_).trans tsum_zero
  rw [max_eq_left (sub_nonpos.2 (hn j hj u x hux i (Finset.mem_range.1 hi) a)), mul_zero]

/-! ## D. Headlines -/

/-- **Unified headline (P35-C14a, part 1).** The 4D critical block-spin Wick limit and
`m₂ → ∞` on #134's growing-exponent blocks from #132's two wide moment Props (`ηL, ηU → 0`,
block scale `β > 0`, `c, C > 0`), #125's bad-source weight (`η' → 0`) and #140's sub-annulus
conditional merge (`0 < c₁ ≤ 1`, `η'' → 0`). Glue (#128 / #134), buffer weight (#137) and near
crossings (#139) are unconditional. -/
theorem adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMerge
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' η'' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hη'' : ∀ R, 0 ≤ η'' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0)) (hη''t : Tendsto η'' atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hmerge : InfVol4SubAnnulusCondMerge
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (ivSubM fun R => ivGrowM (Nat.sqrt (Nat.sqrt R)))
      (ivSubR fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) c₁ η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have hm1 : ∀ R, 1 ≤ ivGrowM (Nat.sqrt (Nat.sqrt R)) := fun R =>
    le_trans (by norm_num) (four_le_ivGrowM _)
  have hc₀ : 0 < min (c ^ 2 / C) 1 := lt_min (by positivity) one_pos
  exact adc_4d_infinite_volume_block_wick_of_growingExponent_nearUncond hc₀ (min_le_right _ _)
    (fun R => add_nonneg (hηL R) (hηU R)) hη'
    (fun R => add_nonneg (pow_nonneg (by linarith) _) (hη'' R))
    (by simpa using hηLt.add hηUt) hη't
    (tendsto_subMerge_eps hc₁ hc₁₁ (tendsto_ivSubM_grow hL) hη''t)
    (wideMomentRatioOn_of_first_second hβ hc hC (min_le_left _ _) hlow hup) hbad
    (bufferTwoCrossings_geo_of_subAnnulusCondMerge hm1 hc₁.le hc₁₁ hmerge)

/-- **Unified headline, half-open sub-annuli.** As
`adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMerge` with
`InfVol4SubAnnulusCondMergeD`, the form the domain-Markov reduction applies to. -/
theorem adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMergeD
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' η'' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hη'' : ∀ R, 0 ≤ η'' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0)) (hη''t : Tendsto η'' atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hmerge : InfVol4SubAnnulusCondMergeD
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (ivSubM fun R => ivGrowM (Nat.sqrt (Nat.sqrt R)))
      (ivSubR fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) c₁ η'') :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  have hL : Tendsto (fun R => Nat.sqrt (Nat.sqrt R)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_sqrt_atTop
  have hm1 : ∀ R, 1 ≤ ivGrowM (Nat.sqrt (Nat.sqrt R)) := fun R =>
    le_trans (by norm_num) (four_le_ivGrowM _)
  have hc₀ : 0 < min (c ^ 2 / C) 1 := lt_min (by positivity) one_pos
  exact adc_4d_infinite_volume_block_wick_of_growingExponent_nearUncond hc₀ (min_le_right _ _)
    (fun R => add_nonneg (hηL R) (hηU R)) hη'
    (fun R => add_nonneg (pow_nonneg (by linarith) _) (hη'' R))
    (by simpa using hηLt.add hηUt) hη't
    (tendsto_subMerge_eps hc₁ hc₁₁ (tendsto_ivSubM_grow hL) hη''t)
    (wideMomentRatioOn_of_first_second hβ hc hC (min_le_left _ _) hlow hup) hbad
    (bufferTwoCrossings_geo_of_subAnnulusCondMergeD hm1 hc₁.le hc₁₁ hmerge)

open Classical in
/-- **Headline on the finite-ball merge bound.** The two moment Props, the bad-source weight
and a uniform finite-ball merge bound at level `c₁ ∈ (0, 1]` on the half-open sub-annuli of
#134's blocks give the 4D block-spin Wick limit and `m₂ → ∞` (merge deficit `η'' ≡ 0`). -/
theorem adc_4d_infinite_volume_block_wick_of_momentSplit_of_ballMerge
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      (fun R j => ivGeoBlock (Nat.sqrt (Nat.sqrt R)) (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoLo (ivGrowM (Nat.sqrt (Nat.sqrt R))) j)
      (fun R j => ivGeoHi (ivGrowM (Nat.sqrt (Nat.sqrt R))) j) Good β C ηU)
    (hbad : InfVol4BadSourceWeight (fun R => Nat.sqrt (Nat.sqrt R))
      (fun R => ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)))
      Good η')
    (hball : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ j ∈ ivGeoIndexTrim (ivGrowM (Nat.sqrt (Nat.sqrt R))) (Nat.sqrt (Nat.sqrt R)),
      ∀ u x : {v // v ∈ boxFinset 4 n},
      ivGeoOut (ivGrowM (Nat.sqrt (Nat.sqrt R))) j ≤ supDist u.1 x.1 →
      ∀ i < ivSubM (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R, ∀ a,
        c₁ * wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u
              (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) e)
            (pairSrc x u) a) (fun _ => 1) ≤
          wInt (inPairW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
            (fun e => ¬ ivInnerEdge n u
              (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j (i + 1)) e)
            (pairSrc x u) a)
            (fun b => if ivSubMergeD n u (ivSubR (fun R => ivGrowM (Nat.sqrt (Nat.sqrt R))) R j)
              i (b.1.1, b.2.1) then 1 else 0)) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_infinite_volume_block_wick_of_momentSplit_of_subMergeD hβ hc hC hc₁ hc₁₁ hηL hηU hη'
    (fun _ => le_rfl) hηLt hηUt hη't tendsto_const_nhds hlow hup hbad
    (subAnnulusCondMergeD_zero_of_ball hc₁.le (fun R j => ivSubR_mono _ R j) hball)

end InfiniteVolume

end Triviality
end Ising
end StatMech
