/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCAnnulusSwapMixing
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCDoubleRegular4D
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCOneCoreMasterGlue

/-!
# Single-current box mixing on tower 2 (P35-C24d)

`InfVol4SingleCurrentBoxMixingGood t2T t2Rhi t2Out t2Good1 ε` with an explicit `ε → 0`, at
0 named Props (`exists_infVol4SingleCurrentBoxMixingGood_t2`). The proof is ADC §6's two-step
`L²` argument on the box graph `B_n`, with #172's annulus swap and #174's double-regular scales.

## Main results

* `finite_mix` (any finite graph): with weights `l_i` on points `v_i`,
  `|P^{x₀t}[A, B] - Σ l_i P^{x₀v_i}[A] P^{v_i t}[B]| ≤ √η + Σ l_i (crossing probabilities)`.
  The swap is #172's general `pairEventSum_annulusSwap` with `(A₁, A₂, C) = (x₀w, wt, wt)`;
  the `_pair` wrapper reads the event on the sourceless current and is not used.
* `mixEta_slabs_le`: on `N` slabs at double-regular scales with gaps, `η ≤ 20 s + 4 C_dg / N`.
* `sprob_cross_*_le`, `sum_*_le`: the four crossing events, bounded through #172's cluster
  bounds and the box infrared bound.
* `step1_le`, `step2_le`, `defect_fixed`: the fixed-box defect is at most
  `(4 √(20 s + 4 C_dg / N) + 14 s) Z`.
* `eventually_box4G_ge`: `(1 - s) G ≤ G_n` on a fixed box, eventually in `n`.
* `defect_t2`, `exists_infVol4SingleCurrentBoxMixingGood_t2`: tower-2 wiring with
  `s(R) = C_b / 4^{J(R)/2}` and `N(R) = t2DRN R`.

## References

- M. Aizenman and H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D
  Ising and φ⁴_4 models*, Ann. of Math. (2) 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset
open scoped symmDiff

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Ising.Infrared StatMech.Ising.Criticality

section FiniteMixing

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ## A. Pair event sums: swap, product, monotonicity -/

open Classical in
/-- Swapping the two currents of a pair event sum. -/
lemma pairEventSum_swap (β : ℝ) (J : Sym2 V → ℝ) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A₁ A₂ F = pairEventSum G β J A₂ A₁ (fun p q => F q p) := by
  unfold pairEventSum wInt
  rw [← (Equiv.prodComm _ _).tsum_eq]
  refine tsum_congr fun pq => ?_
  have hw : pairW G β J A₁ A₂ ((Equiv.prodComm _ _) pq) = pairW G β J A₂ A₁ pq := by
    unfold pairW
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact mul_comm _ _
  rw [hw]
  rfl

open Classical in
/-- A pair event sum of a product event is the product of the single event sums. -/
lemma pairEventSum_prod {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V) (E₁ E₂ : (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A₁ A₂ (fun p q => E₁ p ∧ E₂ q) =
      wInt (singleW G β J A₁) (fun m => if E₁ m then 1 else 0) *
        wInt (singleW G β J A₂) (fun m => if E₂ m then 1 else 0) := by
  unfold pairEventSum
  rw [pairW_eq_prodW, ← wInt_prodW_mul (summable_singleW G β J A₁) (summable_singleW G β J A₂)
    (singleW_nonneg G hβ hJ _) (singleW_nonneg G hβ hJ _) (C := 1) (D := 1)
    (fun _ => abs_ite_one_zero_le _) (fun _ => abs_ite_one_zero_le _)]
  congr 1
  funext p
  by_cases h1 : E₁ p.1 <;> by_cases h2 : E₂ p.2 <;> simp [h1, h2]

open Classical in
lemma summable_pairEventSum_ind (β : ℝ) (J : Sym2 V → ℝ) {hβ : 0 ≤ β}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → Prop) :
    Summable fun p => pairW G β J A₁ A₂ p * (if F p then 1 else 0) :=
  summable_mul_of_abs_le (summable_pairW G β J A₁ A₂) (pairW_nonneg G hβ hJ A₁ A₂)
    fun _ => abs_ite_one_zero_le _

open Classical in
/-- Monotonicity of pair event sums. -/
lemma pairEventSum_mono {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    {F F' : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop}
    (h : ∀ p q, F p q → F' p q) :
    pairEventSum G β J A₁ A₂ F ≤ pairEventSum G β J A₁ A₂ F' := by
  unfold pairEventSum
  refine wInt_mono (pairW_nonneg G hβ hJ A₁ A₂)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _) fun p => ?_
  by_cases hF : F p.1 p.2
  · simp [hF, h _ _ hF]
  · simp only [hF, ↓reduceIte]
    split_ifs <;> norm_num

lemma pairEventSum_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    0 ≤ pairEventSum G β J A₁ A₂ F := by
  classical
  unfold pairEventSum
  exact wInt_nonneg (pairW_nonneg G hβ hJ A₁ A₂) fun _ => by split_ifs <;> norm_num

open Classical in
/-- Splitting a pair event sum along an event `Q`. -/
lemma pairEventSum_split {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    (F Q : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A₁ A₂ F =
      pairEventSum G β J A₁ A₂ (fun p q => F p q ∧ Q p q) +
        pairEventSum G β J A₁ A₂ (fun p q => F p q ∧ ¬ Q p q) := by
  unfold pairEventSum
  rw [← wInt_add_eq (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)]
  congr 1
  funext p
  by_cases hF : F p.1 p.2 <;> by_cases hQ : Q p.1 p.2 <;> simp [hF, hQ]

open Classical in
/-- Union bound for pair event sums. -/
lemma pairEventSum_le_add {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    {F F₁ F₂ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop}
    (h : ∀ p q, F p q → F₁ p q ∨ F₂ p q) :
    pairEventSum G β J A₁ A₂ F ≤ pairEventSum G β J A₁ A₂ F₁ + pairEventSum G β J A₁ A₂ F₂ := by
  unfold pairEventSum
  rw [← wInt_add_eq (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)]
  refine wInt_mono (pairW_nonneg G hβ hJ A₁ A₂)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_mul_of_abs_le (summable_pairW G β J A₁ A₂) (pairW_nonneg G hβ hJ A₁ A₂) (C := 2)
      fun p => abs_le.2 ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩) fun p => ?_
  by_cases hF : F p.1 p.2
  · rcases h _ _ hF with h1 | h1
    · simp only [hF, h1, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hF, h1, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hF, ↓reduceIte]; split_ifs <;> norm_num

/-- `Z^{A₁,A₂}[F] ≤ Z^{A₁} Z^{A₂}`. -/
lemma pairEventSum_le_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    (F : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A₁ A₂ F ≤ currentSum G β J A₁ * currentSum G β J A₂ := by
  classical
  have h := pairEventSum_mono G hβ hJ A₁ A₂ (F := F) (F' := fun _ _ => True ∧ True)
    fun _ _ _ => ⟨trivial, trivial⟩
  rw [pairEventSum_prod G hβ hJ] at h
  simpa [wInt_singleW_one] using h


lemma mix_currentSum_empty_pos (β : ℝ) (J : Sym2 V → ℝ) : 0 < currentSum G β J ∅ := by
  have h := Sharpness.partitionJ_eq_currentSum G β J
  have hpos := Sharpness.partitionJ_pos G β J
  rw [h] at hpos
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (Fintype.card V) := by positivity
  nlinarith [hpos, h2]

lemma pairW_sources_of_ne_zero {β : ℝ} {J : Sym2 V → ℝ} {A₁ A₂ : Finset V}
    {p : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ)} (h : pairW G β J A₁ A₂ p ≠ 0) :
    Sharpness.sources G (ofEdgeFun G p.1) = A₁ ∧ Sharpness.sources G (ofEdgeFun G p.2) = A₂ := by
  unfold pairW at h
  by_contra hc
  apply h
  by_cases h1 : Sharpness.sources G (ofEdgeFun G p.1) = A₁
  · have h2 : ¬ Sharpness.sources G (ofEdgeFun G p.2) = A₂ := fun h2 => hc ⟨h1, h2⟩
    simp [h2]
  · simp [h1]

open Classical in
/-- Union bound for pair event sums, needed only on the support. -/
lemma pairEventSum_le_add_on {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A₁ A₂ : Finset V)
    {F F₁ F₂ : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop}
    (h : ∀ p q, Sharpness.sources G (ofEdgeFun G p) = A₁ →
      Sharpness.sources G (ofEdgeFun G q) = A₂ → F p q → F₁ p q ∨ F₂ p q) :
    pairEventSum G β J A₁ A₂ F ≤ pairEventSum G β J A₁ A₂ F₁ + pairEventSum G β J A₁ A₂ F₂ := by
  unfold pairEventSum
  rw [← wInt_add_eq (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)]
  refine wInt_mono_of_ne_zero (pairW_nonneg G hβ hJ A₁ A₂)
    (summable_pairEventSum_ind G β J (hβ := hβ) hJ A₁ A₂ _)
    (summable_mul_of_abs_le (summable_pairW G β J A₁ A₂) (pairW_nonneg G hβ hJ A₁ A₂) (C := 2)
      fun p => abs_le.2 ⟨by split_ifs <;> norm_num, by split_ifs <;> norm_num⟩) fun p hp => ?_
  obtain ⟨hs1, hs2⟩ := pairW_sources_of_ne_zero G hp
  by_cases hF : F p.1 p.2
  · rcases h _ _ hs1 hs2 hF with h1 | h1
    · simp only [hF, h1, ↓reduceIte]; split_ifs <;> norm_num
    · simp only [hF, h1, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [hF, ↓reduceIte]; split_ifs <;> norm_num

/-! ## B. One point: the annulus swap with crossing errors -/

/-- The `D`-cluster of `m` reaches `Far`. -/
def MixCross (D Far : Finset V) (m : ↥G.edgeFinset → ℕ) : Prop :=
  ∃ a ∈ Far, ∃ b ∈ D, CurrentConnected G (ofEdgeFun G m) b a

open Classical in
/-- **Off a swap witness the currents cross** (orientation `(x₀w, wt)`):
`Z^{x₀w,wt}[no witness] ≤ Z^{x₀w}[D ↔ Far] Z^{wt} + Z^{x₀w} Z^{wt}[Far ↔ D]`. -/
lemma pairEventSum_not_witness_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pout : Sym2 V → Prop) (D Far : Finset V)
    (hPin : ∀ e, Pin e → ∃ v ∈ e, v ∈ D) (hPout : ∀ e, Pout e → ∃ v ∈ e, v ∈ Far)
    {x₀ w t : V} (hx₀ : x₀ ∈ D) (ht : t ∈ Far) :
    pairEventSum G β J (pairSrc x₀ w) (pairSrc w t)
        (fun p q => ¬ SwapWitness G Pin Pout (pairSrc w t) (fun e => p e + q e)) ≤
      wInt (singleW G β J (pairSrc x₀ w)) (fun m => if MixCross G D Far m then 1 else 0) *
          currentSum G β J (pairSrc w t) +
        currentSum G β J (pairSrc x₀ w) *
          wInt (singleW G β J (pairSrc w t)) (fun m => if MixCross G Far D m then 1 else 0) := by
  have h := pairEventSum_le_add_on G hβ hJ (pairSrc x₀ w) (pairSrc w t)
    (F := fun p q => ¬ SwapWitness G Pin Pout (pairSrc w t) (fun e => p e + q e))
    (F₁ := fun p _ => MixCross G D Far p ∧ True) (F₂ := fun _ q => True ∧ MixCross G Far D q)
    (fun p q hp hq hn => by
      by_contra hc
      simp only [true_and, and_true, not_or] at hc
      apply hn
      have hw := swapWitness_of_not_crossing G Pin Pout D Far hPin hPout hx₀ ht (m₁ := q)
        (m₂ := p) hq hp (fun a ha b hb hab => hc.2 ⟨a, ha, b, hb, hab⟩)
        (fun a ha b hb hab => hc.1 ⟨a, ha, b, hb, hab⟩)
      have hfun : (fun e => q e + p e) = fun e => p e + q e := funext fun e => add_comm _ _
      rw [hfun] at hw
      exact hw)
  rw [pairEventSum_prod G hβ hJ, pairEventSum_prod G hβ hJ] at h
  simpa [wInt_singleW_one] using h

open Classical in
/-- **One point of the annulus swap (Lemmas A + B).** For `A` read on `Pin` and `B` on `Pout`
of the first current, `|Z^{x₀t,∅}[A, B, x₀ ↔ w] - Z^{x₀w}[A] Z^{wt}[B]|` is at most the crossing
error of `pairEventSum_not_witness_le`. -/
theorem pairEventSum_conn_AB_approx {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pout : Sym2 V → Prop) (D Far : Finset V)
    (hPin : ∀ e, Pin e → ∃ v ∈ e, v ∈ D) (hPout : ∀ e, Pout e → ∃ v ∈ e, v ∈ Far)
    {x₀ w t : V} (hx₀ : x₀ ∈ D) (ht : t ∈ Far) (EA EB : (↥G.edgeFinset → ℕ) → Prop) :
    |pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => EA (restrictCur G Pin p) ∧
          EB (restrictCur G Pout p) ∧
            CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) -
        wInt (singleW G β J (pairSrc x₀ w)) (fun m => if EA (restrictCur G Pin m) then 1 else 0) *
          wInt (singleW G β J (pairSrc w t)) (fun m => if EB (restrictCur G Pout m) then 1 else 0)|
      ≤ wInt (singleW G β J (pairSrc x₀ w)) (fun m => if MixCross G D Far m then 1 else 0) *
          currentSum G β J (pairSrc w t) +
        currentSum G β J (pairSrc x₀ w) *
          wInt (singleW G β J (pairSrc w t)) (fun m => if MixCross G Far D m then 1 else 0) := by
  set err := wInt (singleW G β J (pairSrc x₀ w)) (fun m => if MixCross G D Far m then 1 else 0) *
          currentSum G β J (pairSrc w t) +
        currentSum G β J (pairSrc x₀ w) *
          wInt (singleW G β J (pairSrc w t)) (fun m => if MixCross G Far D m then 1 else 0)
  set Q : (↥G.edgeFinset → ℕ) → Prop := fun M => SwapWitness G Pin Pout (pairSrc w t) M
  have hbad := pairEventSum_not_witness_le G hβ hJ Pin Pout D Far hPin hPout (w := w) hx₀ ht
  -- the swap of the sources
  have hC1 : pairSrc x₀ w ∆ pairSrc w t = pairSrc x₀ t := by
    rw [pairSrc_comm x₀ w, pairSrc_symmDiff_pairSrc]
  have hC2 : pairSrc w t ∆ pairSrc w t = ∅ := symmDiff_self _
  have hC3 : pairSrc x₀ t ∆ pairSrc w t = pairSrc x₀ w := by
    rw [pairSrc_comm x₀ t, pairSrc_comm w t, pairSrc_symmDiff_pairSrc]
  -- X = X_Q + X_¬Q
  have hX := pairEventSum_split G hβ hJ (pairSrc x₀ t) ∅ (fun p q => EA (restrictCur G Pin p) ∧
      EB (restrictCur G Pout p) ∧ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w)
    (fun p q => Q (fun e => p e + q e))
  have hXQ : pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => (EA (restrictCur G Pin p) ∧
      EB (restrictCur G Pout p) ∧ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) ∧
        Q (fun e => p e + q e)) =
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => EA (restrictCur G Pin p) ∧
        EB (restrictCur G Pout p) ∧ Q (fun e => p e + q e)) := by
    refine pairEventSum_congr_on G β J _ _ _ _ fun p q hp hq => ?_
    have hsrc : Sharpness.sources G (ofEdgeFun G (fun e => p e + q e)) ∆ pairSrc w t =
        pairSrc x₀ w := by
      rw [sources_ofEdgeFun_add_symmDiff, hp, hq,
        show pairSrc x₀ t ∆ (∅ : Finset V) = pairSrc x₀ t from symmDiff_bot _, hC3]
    constructor
    · rintro ⟨⟨ha, hb, -⟩, hQ⟩
      exact ⟨ha, hb, hQ⟩
    · rintro ⟨ha, hb, hQ⟩
      exact ⟨⟨ha, hb, connected_of_swapWitness G hQ hsrc⟩, hQ⟩
  -- Lemma A: X_Q = Y_Q
  have hA := pairEventSum_annulusSwap G hβ hJ Pin Pout (pairSrc x₀ w) (pairSrc w t) (pairSrc w t)
    EA EB Q (fun M hM => hM)
  rw [hC1, hC2] at hA
  -- Y = Y_Q + Y_¬Q
  have hY := pairEventSum_split G hβ hJ (pairSrc x₀ w) (pairSrc w t)
    (fun p q => EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout q))
    (fun p q => Q (fun e => p e + q e))
  rw [pairEventSum_prod G hβ hJ] at hY
  have hYQ : pairEventSum G β J (pairSrc x₀ w) (pairSrc w t)
      (fun p q => (EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout q)) ∧
        Q (fun e => p e + q e)) =
      pairEventSum G β J (pairSrc x₀ w) (pairSrc w t)
        (fun p q => EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout q) ∧
          Q (fun e => p e + q e)) :=
    pairEventSum_congr_on G β J _ _ _ _ fun p q _ _ => and_assoc
  -- the two bad parts lie in [0, err]
  have hYbad : pairEventSum G β J (pairSrc x₀ w) (pairSrc w t)
      (fun p q => (EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout q)) ∧
        ¬ Q (fun e => p e + q e)) ≤ err :=
    (pairEventSum_mono G hβ hJ _ _ fun p q h => h.2).trans hbad
  have hXbad : pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => (EA (restrictCur G Pin p) ∧
      EB (restrictCur G Pout p) ∧ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) ∧
        ¬ Q (fun e => p e + q e)) ≤ err := by
    have h1 := pairEventSum_mono G hβ hJ (pairSrc x₀ t) ∅
      (F := fun p q => (EA (restrictCur G Pin p) ∧
        EB (restrictCur G Pout p) ∧ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) ∧
          ¬ Q (fun e => p e + q e))
      (F' := fun p q => (fun _ => True) (restrictCur G (fun _ => False) p) ∧
        (fun M => CurrentConnected G (ofEdgeFun G M) x₀ w ∧ ¬ Q M) (fun e => p e + q e))
      fun p q h => ⟨trivial, h.1.2.2, h.2⟩
    have h2 := pairEventSum_innerSwap G hβ hJ (fun _ => False) (pairSrc x₀ t) ∅ (pairSrc x₀ w)
      (fun _ => True) (fun M => CurrentConnected G (ofEdgeFun G M) x₀ w ∧ ¬ Q M)
      (fun M hM => swapWitness_of_connected G M hM.1)
    have hC4 : pairSrc x₀ t ∆ pairSrc x₀ w = pairSrc w t := by
      rw [pairSrc_symmDiff_pairSrc, pairSrc_comm]
    rw [hC4, show (∅ : Finset V) ∆ pairSrc x₀ w = pairSrc x₀ w from bot_symmDiff _] at h2
    rw [h2] at h1
    refine h1.trans ?_
    rw [pairEventSum_swap G β J (pairSrc w t) (pairSrc x₀ w)]
    refine (pairEventSum_mono G hβ hJ _ _ fun p q h => ?_).trans hbad
    have hfun : (fun e => q e + p e) = fun e => p e + q e := funext fun e => add_comm _ _
    have h' := h.2.2
    rw [hfun] at h'
    exact h'
  have hXn := pairEventSum_nonneg G hβ hJ (pairSrc x₀ t) ∅ (fun p q => (EA (restrictCur G Pin p) ∧
      EB (restrictCur G Pout p) ∧ CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) ∧
        ¬ Q (fun e => p e + q e))
  have hYn := pairEventSum_nonneg G hβ hJ (pairSrc x₀ w) (pairSrc w t)
      (fun p q => (EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout q)) ∧
        ¬ Q (fun e => p e + q e))
  rw [hX, hXQ, ← hA, ← hYQ, hY]
  rw [abs_le]
  constructor <;> linarith


/-! ## C. The `L²` step -/

open Classical in
/-- `Z^{x₀t,∅}[x₀ ↔ w] = Z^{x₀w} Z^{wt}` (one switch). -/
lemma pairEventSum_conn_eq (β : ℝ) (J : Sym2 V → ℝ) (x₀ t w : V) :
    pairEventSum G β J (pairSrc x₀ t) ∅
        (fun p q => CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ w) =
      currentSum G β J (pairSrc x₀ w) * currentSum G β J (pairSrc w t) := by
  have h := sourcePairConnSum_pairSrc_eq_mul_currentSum G β J (pairSrc x₀ t) x₀ w
  rw [pairSrc_symmDiff_pairSrc, pairSrc_comm t w, mul_comm] at h
  rw [← h]
  rfl

open Classical in
/-- `Z^{x₀t,∅}[x₀ ↔ a, x₀ ↔ b] ≤ Z(∅)² (G(x₀,a)G(a,b)G(b,t) + G(x₀,b)G(b,a)G(a,t))`. -/
lemma pairEventSum_conn_conn_le {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (x₀ t a b : V) :
    pairEventSum G β J (pairSrc x₀ t) ∅
        (fun p q => CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ a ∧
          CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ b) ≤
      currentSum G β J ∅ ^ 2 * (twoPt G β J x₀ a * twoPt G β J a b * twoPt G β J b t +
        twoPt G β J x₀ b * twoPt G β J b a * twoPt G β J a t) := by
  rw [pairEventSum_swap]
  refine le_trans (pairEventSum_mono G hβ hJ _ _ fun p q h => ?_)
    (pairEventSum_conn_two_le G hβ hJ x₀ a t b)
  have hfun : (fun e => q e + p e) = fun e => p e + q e := funext fun e => add_comm _ _
  obtain ⟨h1, h2⟩ := h
  rw [hfun] at h1 h2
  exact ⟨h1, aswap_conn_trans G (aswap_conn_symm G h1) h2⟩

/-- The switching weight `α_a = l G(x₀,t) / (G(x₀,a) G(a,t))`. -/
noncomputable def mixAlpha (β : ℝ) (J : Sym2 V → ℝ) (x₀ t a : V) (l : ℝ) : ℝ :=
  l * twoPt G β J x₀ t / (twoPt G β J x₀ a * twoPt G β J a t)

/-- The second-moment ratio `r(a,b) = G(x₀,t) G(a,b) / (G(a,t) G(x₀,b))`. -/
noncomputable def mixR (β : ℝ) (J : Sym2 V → ℝ) (x₀ t a b : V) : ℝ :=
  twoPt G β J x₀ t * twoPt G β J a b / (twoPt G β J a t * twoPt G β J x₀ b)

/-- The variance budget `η = Σ_{i,j} l_i l_j (r(i,j) + r(j,i)) - 1`. -/
noncomputable def mixEta {ι : Type*} (β : ℝ) (J : Sym2 V → ℝ) (x₀ t : V) (I : Finset ι)
    (v : ι → V) (l : ι → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ j ∈ I, l i * l j * (mixR G β J x₀ t (v i) (v j) + mixR G β J x₀ t (v j) (v i)) - 1

open Classical in
/-- **The `L²` step.** With `Z = Σ_i α_i 1[x₀ ↔ v_i]` (`Σ l_i = 1`), `Z^{x₀t,∅}[Z] = Z^{x₀t} Z^∅`
exactly and `Z^{x₀t,∅}[(Z - 1)²] ≤ Z^{x₀t} Z^∅ η`, so for every event `E`,
`|Z^{x₀t,∅}[E] - Σ_i α_i Z^{x₀t,∅}[E, x₀ ↔ v_i]| ≤ Z^{x₀t} Z^∅ √η`. -/
theorem pairEventSum_L2 {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) {ι : Type*} (I : Finset ι) (v : ι → V) (l : ι → ℝ)
    (hl0 : ∀ i ∈ I, 0 ≤ l i) (hl1 : ∑ i ∈ I, l i = 1) (x₀ t : V)
    (hxt : 0 < twoPt G β J x₀ t)
    (hpos : ∀ i ∈ I, 0 < twoPt G β J x₀ (v i) ∧ 0 < twoPt G β J (v i) t)
    (E : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop) :
    |pairEventSum G β J (pairSrc x₀ t) ∅ E -
        ∑ i ∈ I, mixAlpha G β J x₀ t (v i) (l i) *
          pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E p q ∧
            CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i))| ≤
      currentSum G β J (pairSrc x₀ t) * currentSum G β J ∅ *
        Real.sqrt (mixEta G β J x₀ t I v l) := by
  set w := pairW G β J (pairSrc x₀ t) ∅ with hwdef
  have hw0 : ∀ p, 0 ≤ w p := pairW_nonneg G hβ hJ _ _
  have hws : Summable w := summable_pairW G β J _ _
  set α : ι → ℝ := fun i => mixAlpha G β J x₀ t (v i) (l i) with hαdef
  have hα0 : ∀ i ∈ I, 0 ≤ α i := fun i hi => by
    have := hpos i hi
    exact div_nonneg (mul_nonneg (hl0 i hi) hxt.le) (mul_pos this.1 this.2).le
  set c : ι → (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun i pq =>
    if CurrentConnected G (ofEdgeFun G (fun e => pq.1 e + pq.2 e)) x₀ (v i) then 1 else 0
  have hc01 : ∀ i pq, 0 ≤ c i pq ∧ c i pq ≤ 1 := fun i pq => by
    simp only [c]; split_ifs <;> norm_num
  set Zf : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq => ∑ i ∈ I, α i * c i pq
  set Y : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ := fun pq =>
    if E pq.1 pq.2 then 1 else 0
  have hY01 : ∀ pq, 0 ≤ Y pq ∧ Y pq ≤ 1 := fun pq => by simp only [Y]; split_ifs <;> norm_num
  set B := ∑ i ∈ I, α i
  have hZ0 : ∀ pq, 0 ≤ Zf pq := fun pq =>
    Finset.sum_nonneg fun i hi => mul_nonneg (hα0 i hi) (hc01 i pq).1
  have hZB : ∀ pq, Zf pq ≤ B := fun pq =>
    Finset.sum_le_sum fun i hi => mul_le_of_le_one_right (hα0 i hi) (hc01 i pq).2
  have hB0 : 0 ≤ B := Finset.sum_nonneg hα0
  have sm : ∀ (f : (↥G.edgeFinset → ℕ) × (↥G.edgeFinset → ℕ) → ℝ) (C : ℝ),
      (∀ pq, |f pq| ≤ C) → Summable fun pq => w pq * f pq :=
    fun f C hf => summable_mul_of_abs_le hws hw0 hf
  have absZ : ∀ pq, |Zf pq| ≤ B := fun pq => by rw [abs_of_nonneg (hZ0 pq)]; exact hZB pq
  have absY : ∀ pq, |Y pq| ≤ 1 := fun pq => by rw [abs_of_nonneg (hY01 pq).1]; exact (hY01 pq).2
  have key := abs_wInt_mul_sub_le_sqrt hw0 (Z := Zf) (Y := Y)
    (sm _ ((B + 1) ^ 2) fun pq => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hZ0 pq; have := hZB pq
      nlinarith)
    (sm _ 1 fun pq => by
      rw [abs_of_nonneg (sq_nonneg _)]
      have := hY01 pq
      nlinarith)
    (sm _ B fun pq => by
      rw [abs_mul]
      exact (mul_le_mul (absZ pq) (absY pq) (abs_nonneg _) hB0).trans (by rw [mul_one]))
    (sm _ 1 absY)
  -- the event sums
  set Zt := currentSum G β J (pairSrc x₀ t) * currentSum G β J ∅ with hZt
  have hz0 := mix_currentSum_empty_pos G β J
  set z0 := currentSum G β J ∅
  have hcs : ∀ a b : V, currentSum G β J (pairSrc a b) = twoPt G β J a b * z0 :=
    fun a b => currentSum_pairSrc_eq G β J a b
  have hci : ∀ i, wInt w (c i) = currentSum G β J (pairSrc x₀ (v i)) *
      currentSum G β J (pairSrc (v i) t) := fun i => pairEventSum_conn_eq G β J x₀ t (v i)
  have hcij : ∀ i j, wInt w (fun pq => c i pq * c j pq) ≤ z0 ^ 2 *
      (twoPt G β J x₀ (v i) * twoPt G β J (v i) (v j) * twoPt G β J (v j) t +
        twoPt G β J x₀ (v j) * twoPt G β J (v j) (v i) * twoPt G β J (v i) t) := by
    intro i j
    refine le_trans (le_of_eq ?_) (pairEventSum_conn_conn_le G hβ hJ x₀ t (v i) (v j))
    unfold pairEventSum
    congr 1
    funext pq
    simp only [c]
    split_ifs <;> simp_all
  have hciY : ∀ i, wInt w (fun pq => c i pq * Y pq) =
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) := by
    intro i
    unfold pairEventSum
    congr 1
    funext pq
    simp only [c, Y]
    split_ifs <;> simp_all
  have hsc : ∀ i, Summable fun pq => w pq * c i pq := fun i =>
    sm _ 1 fun pq => by rw [abs_of_nonneg (hc01 i pq).1]; exact (hc01 i pq).2
  have hscc : ∀ i j, Summable fun pq => w pq * (c i pq * c j pq) := fun i j =>
    sm _ 1 fun pq => by
      rw [abs_of_nonneg (mul_nonneg (hc01 i pq).1 (hc01 j pq).1)]
      have := hc01 i pq; have := hc01 j pq
      nlinarith
  -- Z·Y
  have hZY : wInt w (fun pq => Zf pq * Y pq) = ∑ i ∈ I, α i *
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) := by
    have : (fun pq => Zf pq * Y pq) = fun pq => ∑ i ∈ I, α i * (c i pq * Y pq) := by
      funext pq; simp only [Zf, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, wInt_finset_sum]
    · exact Finset.sum_congr rfl fun i _ => by rw [wInt_const_mul_eq, hciY]
    · intro i _
      exact sm _ (|α i|) fun pq => by
        rw [abs_mul, abs_mul]
        have h1 : |c i pq| ≤ 1 := by rw [abs_of_nonneg (hc01 i pq).1]; exact (hc01 i pq).2
        have h2 := absY pq
        calc |α i| * (|c i pq| * |Y pq|) ≤ |α i| * (1 * 1) := by gcongr
          _ = |α i| := by ring
  have hYw : wInt w Y = pairEventSum G β J (pairSrc x₀ t) ∅ E := rfl
  have hYY : wInt w (fun pq => Y pq ^ 2) ≤ Zt := by
    have : (fun pq => Y pq ^ 2) = Y := by funext pq; simp only [Y]; split_ifs <;> norm_num
    rw [this, hYw]
    exact pairEventSum_le_one G hβ hJ _ _ _
  -- (Z - 1)²
  have hexp : (fun pq => (Zf pq - 1) ^ 2) = fun pq =>
      (∑ i ∈ I, ∑ j ∈ I, α i * α j * (c i pq * c j pq)) -
        (2 * ∑ i ∈ I, α i * c i pq - 1) := by
    funext pq
    have : ∀ i j, α i * c i pq * (α j * c j pq) = α i * α j * (c i pq * c j pq) :=
      fun i j => by ring
    have hsq : Zf pq ^ 2 = ∑ i ∈ I, ∑ j ∈ I, α i * α j * (c i pq * c j pq) := by
      simp only [Zf]
      rw [sq, Finset.sum_mul_sum]
      simp_rw [this]
    rw [show (Zf pq - 1) ^ 2 = Zf pq ^ 2 - (2 * Zf pq - 1) by ring, hsq]
  have hZZ : wInt w (fun pq => (Zf pq - 1) ^ 2) ≤ Zt * mixEta G β J x₀ t I v l := by
    rw [hexp]
    have hcc : ∀ pq, |∑ i ∈ I, ∑ j ∈ I, α i * α j * (c i pq * c j pq)| ≤ B * B := by
      intro pq
      have h0 : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ α i * α j * (c i pq * c j pq) := fun i hi j hj =>
        mul_nonneg (mul_nonneg (hα0 i hi) (hα0 j hj)) (mul_nonneg (hc01 i pq).1 (hc01 j pq).1)
      rw [abs_of_nonneg (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj => h0 i hi j hj),
        Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      have := hc01 i pq; have := hc01 j pq
      have := mul_nonneg (hα0 i hi) (hα0 j hj)
      calc α i * α j * (c i pq * c j pq) ≤ α i * α j * (1 * 1) := by gcongr <;> linarith
        _ = α i * α j := by ring
    have s1 : Summable fun pq => w pq * (∑ i ∈ I, ∑ j ∈ I, α i * α j * (c i pq * c j pq)) :=
      sm _ _ hcc
    have hs2 : ∀ pq, |2 * ∑ i ∈ I, α i * c i pq| ≤ 2 * B := fun pq => by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      have := absZ pq
      linarith
    have s2a : Summable fun pq => w pq * (2 * ∑ i ∈ I, α i * c i pq) := sm _ _ hs2
    have s1' : Summable fun pq => w pq * (1 : ℝ) := sm _ 1 fun _ => by norm_num
    have s2 : Summable fun pq => w pq * (2 * ∑ i ∈ I, α i * c i pq - 1) :=
      sm _ (2 * B + 1) fun pq => by
        have := hs2 pq
        exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    rw [wInt_sub_eq s1 s2]
    have e1 : wInt w (fun pq => ∑ i ∈ I, ∑ j ∈ I, α i * α j * (c i pq * c j pq)) =
        ∑ i ∈ I, ∑ j ∈ I, α i * α j * wInt w (fun pq => c i pq * c j pq) := by
      have hsij : ∀ i j, Summable fun pq => w pq * (α i * α j * (c i pq * c j pq)) :=
        fun i j => ((hscc i j).mul_left (α i * α j)).congr fun pq => by ring
      rw [wInt_finset_sum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [wInt_finset_sum]
        · exact Finset.sum_congr rfl fun j _ => wInt_const_mul_eq _ _ _
        · exact fun j _ => hsij i j
      · intro i _
        simp_rw [Finset.mul_sum]
        exact summable_sum fun j _ => hsij i j
    have e2 : wInt w (fun pq => 2 * ∑ i ∈ I, α i * c i pq - 1) =
        2 * ∑ i ∈ I, α i * wInt w (c i) - Zt := by
      rw [wInt_sub_eq s2a s1', wInt_const_mul_eq, wInt_finset_sum _ _
          (fun i _ => ((hsc i).mul_left (α i)).congr fun pq => by ring)]
      have h1 : wInt w (fun _ => (1 : ℝ)) = Zt := wInt_pairW_one G hβ hJ _ _
      rw [h1]
      congr 2
      exact Finset.sum_congr rfl fun i _ => wInt_const_mul_eq _ _ _
    rw [e1, e2]
    -- evaluate the one-point sums
    have e3 : ∑ i ∈ I, α i * wInt w (c i) = Zt := by
      rw [hZt, ← mul_one (currentSum G β J (pairSrc x₀ t) * z0), ← hl1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hci, hcs, hcs, hcs]
      have h1 := (hpos i hi).1.ne'
      have h2 := (hpos i hi).2.ne'
      simp only [α, mixAlpha]
      field_simp
    rw [e3]
    -- bound the two-point sums
    have e4 : ∑ i ∈ I, ∑ j ∈ I, α i * α j * wInt w (fun pq => c i pq * c j pq) ≤
        ∑ i ∈ I, ∑ j ∈ I, Zt * (l i * l j *
          (mixR G β J x₀ t (v i) (v j) + mixR G β J x₀ t (v j) (v i))) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      refine (mul_le_mul_of_nonneg_left (hcij i j)
        (mul_nonneg (hα0 i hi) (hα0 j hj))).trans (le_of_eq ?_)
      have h1 := (hpos i hi).1.ne'
      have h2 := (hpos i hi).2.ne'
      have h3 := (hpos j hj).1.ne'
      have h4 := (hpos j hj).2.ne'
      have h5 := hxt.ne'
      simp only [α, mixAlpha, mixR, hZt, hcs]
      rw [twoPt_comm G β J (v j) (v i)]
      field_simp
    have e5 : ∑ i ∈ I, ∑ j ∈ I, Zt * (l i * l j *
        (mixR G β J x₀ t (v i) (v j) + mixR G β J x₀ t (v j) (v i))) =
        Zt * (mixEta G β J x₀ t I v l + 1) := by
      simp only [mixEta, sub_add_cancel, Finset.mul_sum]
    rw [e5] at e4
    linarith
  -- conclude
  have hZt0 : 0 ≤ Zt := by
    rw [hZt, hcs]; exact mul_nonneg (mul_nonneg hxt.le hz0.le) hz0.le
  have hA0 : 0 ≤ wInt w (fun pq => (Zf pq - 1) ^ 2) := wInt_nonneg hw0 fun _ => sq_nonneg _
  have hB0' : 0 ≤ wInt w (fun pq => Y pq ^ 2) := wInt_nonneg hw0 fun _ => sq_nonneg _
  have hη : 0 ≤ Zt * mixEta G β J x₀ t I v l := hA0.trans hZZ
  have hsq : Real.sqrt (wInt w (fun pq => (Zf pq - 1) ^ 2) * wInt w (fun pq => Y pq ^ 2)) ≤
      Zt * Real.sqrt (mixEta G β J x₀ t I v l) := by
    calc Real.sqrt (wInt w (fun pq => (Zf pq - 1) ^ 2) * wInt w (fun pq => Y pq ^ 2))
        ≤ Real.sqrt (Zt * mixEta G β J x₀ t I v l * Zt) :=
          Real.sqrt_le_sqrt (mul_le_mul hZZ hYY hB0' hη)
      _ = Zt * Real.sqrt (mixEta G β J x₀ t I v l) := by
          rw [show Zt * mixEta G β J x₀ t I v l * Zt = Zt ^ 2 * mixEta G β J x₀ t I v l by ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hZt0]
  rw [hZY, hYw] at key
  rw [abs_sub_comm]
  exact key.trans hsq


/-! ## D. The finite mixing theorem -/

open Classical in
/-- `P^A[E] = Z^A[E] / Z^A`. -/
noncomputable def sprob (β : ℝ) (J : Sym2 V → ℝ) (A : Finset V)
    (E : (↥G.edgeFinset → ℕ) → Prop) : ℝ :=
  wInt (singleW G β J A) (fun m => if E m then 1 else 0) / currentSum G β J A

open Classical in
lemma pairEventSum_left {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (E : (↥G.edgeFinset → ℕ) → Prop) :
    pairEventSum G β J A ∅ (fun p _ => E p) =
      wInt (singleW G β J A) (fun m => if E m then 1 else 0) * currentSum G β J ∅ := by
  have h := pairEventSum_prod G hβ hJ A ∅ E (fun _ => True)
  simp only [and_true, ↓reduceIte, wInt_singleW_one] at h
  exact h

lemma sprob_nonneg {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (E : (↥G.edgeFinset → ℕ) → Prop) :
    0 ≤ sprob G β J A E := by
  classical
  unfold sprob
  rw [← wInt_singleW_one]
  exact div_nonneg (wInt_nonneg (singleW_nonneg G hβ hJ A) fun _ => by split_ifs <;> norm_num)
    (wInt_nonneg (singleW_nonneg G hβ hJ A) fun _ => zero_le_one)

lemma sprob_le_one {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (A : Finset V) (E : (↥G.edgeFinset → ℕ) → Prop) :
    sprob G β J A E ≤ 1 := by
  classical
  unfold sprob
  rw [← wInt_singleW_one]
  refine div_le_one_of_le₀ (wInt_mono (singleW_nonneg G hβ hJ A)
    (summable_mul_of_abs_le (summable_singleW G β J A) (singleW_nonneg G hβ hJ A)
      fun _ => abs_ite_one_zero_le _)
    (summable_mul_of_abs_le (summable_singleW G β J A) (singleW_nonneg G hβ hJ A) (C := 1)
      fun _ => by norm_num) fun _ => by split_ifs <;> norm_num)
    (wInt_nonneg (singleW_nonneg G hβ hJ A) fun _ => zero_le_one)

open Classical in
/-- **The finite mixing theorem.** For a weight family `l` on points `v_i` (`Σ l_i = 1`):
`|P^{x₀t}[A, B] - Σ_i l_i P^{x₀v_i}[A] P^{v_i t}[B]| ≤ √η + Σ_i l_i ε_i`, with `A` read on
`Pin`, `B` on `Pout`, and `ε_i` the two crossing probabilities `P^{x₀v_i}[D ↔ Far]`,
`P^{v_i t}[Far ↔ D]`. -/
theorem finite_mix {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ}
    (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e) (Pin Pout : Sym2 V → Prop) (D Far : Finset V)
    (hPin : ∀ e, Pin e → ∃ v ∈ e, v ∈ D) (hPout : ∀ e, Pout e → ∃ v ∈ e, v ∈ Far)
    {x₀ t : V} (hx₀ : x₀ ∈ D) (ht : t ∈ Far) {ι : Type*} (I : Finset ι) (v : ι → V)
    (l : ι → ℝ) (hl0 : ∀ i ∈ I, 0 ≤ l i) (hl1 : ∑ i ∈ I, l i = 1)
    (hxt : 0 < twoPt G β J x₀ t)
    (hpos : ∀ i ∈ I, 0 < twoPt G β J x₀ (v i) ∧ 0 < twoPt G β J (v i) t)
    (EA EB : (↥G.edgeFinset → ℕ) → Prop) :
    |sprob G β J (pairSrc x₀ t) (fun m => EA (restrictCur G Pin m) ∧ EB (restrictCur G Pout m)) -
        ∑ i ∈ I, l i * (sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m)) *
          sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m)))| ≤
      Real.sqrt (mixEta G β J x₀ t I v l) + ∑ i ∈ I, l i *
        (sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far) +
          sprob G β J (pairSrc (v i) t) (MixCross G Far D)) := by
  have hz0 := mix_currentSum_empty_pos G β J
  set z0 := currentSum G β J ∅
  have hcs : ∀ a b : V, currentSum G β J (pairSrc a b) = twoPt G β J a b * z0 :=
    fun a b => currentSum_pairSrc_eq G β J a b
  set Zt := currentSum G β J (pairSrc x₀ t) * z0 with hZt
  have hZt0 : 0 < Zt := by rw [hZt, hcs]; positivity
  set E0 : (↥G.edgeFinset → ℕ) → (↥G.edgeFinset → ℕ) → Prop :=
    fun p _ => EA (restrictCur G Pin p) ∧ EB (restrictCur G Pout p)
  have hL2 := pairEventSum_L2 G hβ hJ I v l hl0 hl1 x₀ t hxt hpos E0
  have hE0 : pairEventSum G β J (pairSrc x₀ t) ∅ E0 = Zt *
      sprob G β J (pairSrc x₀ t)
        (fun m => EA (restrictCur G Pin m) ∧ EB (restrictCur G Pout m)) := by
    rw [pairEventSum_left G hβ hJ (pairSrc x₀ t)
      (fun m => EA (restrictCur G Pin m) ∧ EB (restrictCur G Pout m)), sprob, hZt]
    have : currentSum G β J (pairSrc x₀ t) ≠ 0 := by rw [hcs]; positivity
    field_simp
    rfl
  -- each point
  have hpt : ∀ i ∈ I, |mixAlpha G β J x₀ t (v i) (l i) *
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E0 p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) -
      Zt * (l i * (sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m)) *
          sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m))))| ≤
      Zt * (l i * (sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far) +
          sprob G β J (pairSrc (v i) t) (MixCross G Far D))) := by
    intro i hi
    have h1 := (hpos i hi).1
    have h2 := (hpos i hi).2
    have hS1 : currentSum G β J (pairSrc x₀ (v i)) ≠ 0 := by rw [hcs]; positivity
    have hS2 : currentSum G β J (pairSrc (v i) t) ≠ 0 := by rw [hcs]; positivity
    have hp := pairEventSum_conn_AB_approx G hβ hJ Pin Pout D Far hPin hPout (w := v i) hx₀ ht
      EA EB
    have hshape : pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E0 p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) =
        pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => EA (restrictCur G Pin p) ∧
          EB (restrictCur G Pout p) ∧
            CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) :=
      pairEventSum_congr_on G β J _ _ _ _ fun p q _ _ => and_assoc
    rw [hshape]
    have hα0 : 0 ≤ mixAlpha G β J x₀ t (v i) (l i) :=
      div_nonneg (mul_nonneg (hl0 i hi) hxt.le) (mul_pos h1 h2).le
    have hαS : mixAlpha G β J x₀ t (v i) (l i) *
        (currentSum G β J (pairSrc x₀ (v i)) * currentSum G β J (pairSrc (v i) t)) =
        Zt * l i := by
      simp only [mixAlpha, hZt, hcs]
      field_simp
    set X := pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => EA (restrictCur G Pin p) ∧
          EB (restrictCur G Pout p) ∧
            CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i))
    set S1 := currentSum G β J (pairSrc x₀ (v i))
    set S2 := currentSum G β J (pairSrc (v i) t)
    have eA : wInt (singleW G β J (pairSrc x₀ (v i))) (fun m => if EA (restrictCur G Pin m)
        then 1 else 0) = sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m)) * S1 :=
      by rw [sprob, div_mul_cancel₀ _ hS1]
    have eB : wInt (singleW G β J (pairSrc (v i) t)) (fun m => if EB (restrictCur G Pout m)
        then 1 else 0) = sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m)) * S2 :=
      by rw [sprob, div_mul_cancel₀ _ hS2]
    have eF : wInt (singleW G β J (pairSrc x₀ (v i))) (fun m => if MixCross G D Far m
        then 1 else 0) = sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far) * S1 :=
      by rw [sprob, div_mul_cancel₀ _ hS1]
    have eH : wInt (singleW G β J (pairSrc (v i) t)) (fun m => if MixCross G Far D m
        then 1 else 0) = sprob G β J (pairSrc (v i) t) (MixCross G Far D) * S2 :=
      by rw [sprob, div_mul_cancel₀ _ hS2]
    rw [eA, eB, eF, eH] at hp
    set a := sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m))
    set b := sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m))
    set f := sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far)
    set h := sprob G β J (pairSrc (v i) t) (MixCross G Far D)
    set α := mixAlpha G β J x₀ t (v i) (l i)
    have e1 : α * X - Zt * (l i * (a * b)) = α * (X - a * S1 * (b * S2)) := by
      have : Zt * (l i * (a * b)) = α * (S1 * S2) * (a * b) := by rw [hαS]; ring
      rw [this]; ring
    have e2 : Zt * (l i * (f + h)) = α * (f * S1 * S2 + S1 * (h * S2)) := by
      have : Zt * (l i * (f + h)) = α * (S1 * S2) * (f + h) := by rw [hαS]; ring
      rw [this]; ring
    rw [e1, e2, abs_mul, abs_of_nonneg hα0]
    exact mul_le_mul_of_nonneg_left hp hα0
  -- sum
  have hsum : |∑ i ∈ I, mixAlpha G β J x₀ t (v i) (l i) *
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E0 p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i)) -
      Zt * ∑ i ∈ I, l i * (sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m)) *
          sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m)))| ≤
      Zt * ∑ i ∈ I, l i * (sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far) +
          sprob G β J (pairSrc (v i) t) (MixCross G Far D)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
  rw [hE0] at hL2
  set P := sprob G β J (pairSrc x₀ t) (fun m => EA (restrictCur G Pin m) ∧
    EB (restrictCur G Pout m))
  set M := ∑ i ∈ I, mixAlpha G β J x₀ t (v i) (l i) *
      pairEventSum G β J (pairSrc x₀ t) ∅ (fun p q => E0 p q ∧
        CurrentConnected G (ofEdgeFun G (fun e => p e + q e)) x₀ (v i))
  set S := ∑ i ∈ I, l i * (sprob G β J (pairSrc x₀ (v i)) (fun m => EA (restrictCur G Pin m)) *
          sprob G β J (pairSrc (v i) t) (fun m => EB (restrictCur G Pout m)))
  set Er := ∑ i ∈ I, l i * (sprob G β J (pairSrc x₀ (v i)) (MixCross G D Far) +
          sprob G β J (pairSrc (v i) t) (MixCross G Far D))
  have htot : |Zt * (P - S)| ≤ Zt * (Real.sqrt (mixEta G β J x₀ t I v l) + Er) := by
    have : Zt * (P - S) = (Zt * P - M) + (M - Zt * S) := by ring
    rw [this, mul_add]
    exact (abs_add_le _ _).trans (add_le_add hL2 hsum)
  rw [abs_mul, abs_of_pos hZt0] at htot
  exact le_of_mul_le_mul_left htot hZt0


/-! ## E. Block weights and the variance budget -/

/-- Uniform weights on `N` blocks `S m`: `l(m, w) = 1 / (N #S_m)`. -/
noncomputable def blockW (N : ℕ) (S : ℕ → Finset V) (i : Σ _ : ℕ, V) : ℝ :=
  1 / ((N : ℝ) * (S i.1).card)

omit [Fintype V] [DecidableEq V] in
lemma blockW_nonneg (N : ℕ) (S : ℕ → Finset V) (i : Σ _ : ℕ, V) : 0 ≤ blockW N S i := by
  unfold blockW; positivity

omit [Fintype V] [DecidableEq V] in
lemma sum_blockW {N : ℕ} (hN : 0 < N) {S : ℕ → Finset V} (hS : ∀ m < N, (S m).Nonempty) :
    ∑ i ∈ (Finset.range N).sigma S, blockW N S i = 1 := by
  rw [Finset.sum_sigma]
  have : ∀ m ∈ Finset.range N, ∑ w ∈ S m, blockW N S ⟨m, w⟩ = 1 / N := by
    intro m hm
    have hc : (0 : ℝ) < (S m).card := by
      exact_mod_cast (hS m (Finset.mem_range.1 hm)).card_pos
    simp only [blockW, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp

/-- **Variance budget on blocks.** If off-diagonal block pairs have `r + r' ≤ 1 + 2δ` and each
diagonal block has `Σ_{w,w'} (r + r') ≤ 2 C_d (#S_m)²`, then `η ≤ 2δ + 2 C_d / N`. -/
theorem mixEta_block_le (β : ℝ) (J : Sym2 V → ℝ) (x₀ t : V) {N : ℕ} (hN : 0 < N)
    {S : ℕ → Finset V} (hS : ∀ m < N, (S m).Nonempty) {δ Cd : ℝ} (hδ : 0 ≤ δ)
    (hoff : ∀ m < N, ∀ m' < N, m ≠ m' → ∀ w ∈ S m, ∀ w' ∈ S m',
      mixR G β J x₀ t w w' + mixR G β J x₀ t w' w ≤ 1 + 2 * δ)
    (hdiag : ∀ m < N, ∑ w ∈ S m, ∑ w' ∈ S m,
      (mixR G β J x₀ t w w' + mixR G β J x₀ t w' w) ≤ 2 * Cd * ((S m).card : ℝ) ^ 2) :
    mixEta G β J x₀ t ((Finset.range N).sigma S) (fun i => i.2) (blockW N S) ≤
      2 * δ + 2 * Cd / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  set r := fun w w' => mixR G β J x₀ t w w' + mixR G β J x₀ t w' w with hr
  have hblock : ∀ m ∈ Finset.range N, ∀ m' ∈ Finset.range N,
      ∑ w ∈ S m, ∑ w' ∈ S m', blockW N S ⟨m, w⟩ * blockW N S ⟨m', w'⟩ * r w w' ≤
        (1 + 2 * δ) / (N : ℝ) ^ 2 + (if m = m' then 2 * Cd / (N : ℝ) ^ 2 else 0) := by
    intro m hm m' hm'
    have hm1 := Finset.mem_range.1 hm
    have hm1' := Finset.mem_range.1 hm'
    have hc : (0 : ℝ) < (S m).card := by exact_mod_cast (hS m hm1).card_pos
    have hc' : (0 : ℝ) < (S m').card := by exact_mod_cast (hS m' hm1').card_pos
    have hfac : ∀ w w', blockW N S ⟨m, w⟩ * blockW N S ⟨m', w'⟩ * r w w' =
        (1 / ((N : ℝ) ^ 2 * (S m).card * (S m').card)) * r w w' := by
      intro w w'; simp only [blockW]; field_simp
    simp_rw [hfac, ← Finset.mul_sum]
    have hk : (0 : ℝ) ≤ 1 / ((N : ℝ) ^ 2 * (S m).card * (S m').card) := by positivity
    by_cases hmm : m = m'
    · subst hmm
      simp only [↓reduceIte]
      calc 1 / ((N : ℝ) ^ 2 * (S m).card * (S m).card) * ∑ w ∈ S m, ∑ w' ∈ S m, r w w'
          ≤ 1 / ((N : ℝ) ^ 2 * (S m).card * (S m).card) * (2 * Cd * ((S m).card : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (hdiag m hm1) hk
        _ = 2 * Cd / (N : ℝ) ^ 2 := by field_simp
        _ ≤ (1 + 2 * δ) / (N : ℝ) ^ 2 + 2 * Cd / (N : ℝ) ^ 2 := by
            have : 0 ≤ (1 + 2 * δ) / (N : ℝ) ^ 2 := by positivity
            linarith
    · simp only [hmm, ↓reduceIte, add_zero]
      have hsum : ∑ w ∈ S m, ∑ w' ∈ S m', r w w' ≤
          ∑ _w ∈ S m, ∑ _w' ∈ S m', (1 + 2 * δ) :=
        Finset.sum_le_sum fun w hw => Finset.sum_le_sum fun w' hw' =>
          hoff m hm1 m' hm1' hmm w hw w' hw'
      calc 1 / ((N : ℝ) ^ 2 * (S m).card * (S m').card) * ∑ w ∈ S m, ∑ w' ∈ S m', r w w'
          ≤ 1 / ((N : ℝ) ^ 2 * (S m).card * (S m').card) *
              ∑ _w ∈ S m, ∑ _w' ∈ S m', (1 + 2 * δ) := mul_le_mul_of_nonneg_left hsum hk
        _ = (1 + 2 * δ) / (N : ℝ) ^ 2 := by
            simp only [Finset.sum_const, nsmul_eq_mul]; field_simp
  have hE : mixEta G β J x₀ t ((Finset.range N).sigma S) (fun i => i.2) (blockW N S) =
      ∑ m ∈ Finset.range N, ∑ w ∈ S m, ∑ m' ∈ Finset.range N,
        ∑ w' ∈ S m', blockW N S ⟨m, w⟩ * blockW N S ⟨m', w'⟩ * r w w' - 1 := by
    unfold mixEta
    congr 1
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_sigma]
  have hE' : ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
        ∑ w ∈ S m, ∑ w' ∈ S m', blockW N S ⟨m, w⟩ * blockW N S ⟨m', w'⟩ * r w w' =
      ∑ m ∈ Finset.range N, ∑ w ∈ S m, ∑ m' ∈ Finset.range N,
        ∑ w' ∈ S m', blockW N S ⟨m, w⟩ * blockW N S ⟨m', w'⟩ * r w w' := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_comm]
  rw [hE, ← hE']
  have hT : ∑ m ∈ Finset.range N, ∑ m' ∈ Finset.range N,
        ((1 + 2 * δ) / (N : ℝ) ^ 2 + (if m = m' then 2 * Cd / (N : ℝ) ^ 2 else 0)) =
      (1 + 2 * δ) + 2 * Cd / N := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_ite_eq, Finset.mem_range]
    rw [Finset.sum_congr rfl (fun m hm => ite_eq_left_iff.2 (fun h =>
      absurd (Finset.mem_range.1 hm) h))]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have := Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun m' hm' => hblock m hm m' hm'
  linarith

/-! ## F. Crossing probabilities in `sprob` form -/

section SprobBounds

variable {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
include hβ hJ

open Classical in
lemma sprob_summable (A : Finset V) (E : (↥G.edgeFinset → ℕ) → Prop) :
    Summable fun m => singleW G β J A m * (if E m then (1 : ℝ) else 0) :=
  summable_mul_of_abs_le (summable_singleW G β J A) (singleW_nonneg G hβ hJ A)
    fun _ => abs_ite_one_zero_le _

lemma sprob_den_nonneg (A : Finset V) : 0 ≤ currentSum G β J A := by
  rw [← wInt_singleW_one]
  exact wInt_nonneg (singleW_nonneg G hβ hJ A) fun _ => zero_le_one

open Classical in
lemma sprob_mono (A : Finset V) {E E' : (↥G.edgeFinset → ℕ) → Prop}
    (h : ∀ m, E m → E' m) : sprob G β J A E ≤ sprob G β J A E' := by
  unfold sprob
  refine div_le_div_of_nonneg_right ?_ (sprob_den_nonneg G hβ hJ A)
  refine wInt_mono (singleW_nonneg G hβ hJ A) (sprob_summable G hβ hJ A E)
    (sprob_summable G hβ hJ A E') fun m => ?_
  by_cases hE : E m
  · simp [hE, h m hE]
  · simp only [hE, ↓reduceIte]; split_ifs <;> norm_num

open Classical in
lemma sprob_or_le (A : Finset V) {E E₁ E₂ : (↥G.edgeFinset → ℕ) → Prop}
    (h : ∀ m, E m → E₁ m ∨ E₂ m) :
    sprob G β J A E ≤ sprob G β J A E₁ + sprob G β J A E₂ := by
  unfold sprob
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (sprob_den_nonneg G hβ hJ A)
  exact wInt_ind_or_le (summable_singleW G β J A) (singleW_nonneg G hβ hJ A) E E₁ E₂ h

open Classical in
/-- **In-cluster crossing:** `P^{ab}[a ↔ Z] ≤ Σ_{z ∈ Z} G(a, z) G(z, b) / G(a, b)`. -/
theorem sprob_conn_le (a b : V) (Z : Finset V) (hab : 0 < twoPt G β J a b) :
    sprob G β J (pairSrc a b) (fun m => ∃ z ∈ Z, CurrentConnected G (ofEdgeFun G m) a z) ≤
      ∑ z ∈ Z, twoPt G β J a z * twoPt G β J z b / twoPt G β J a b := by
  have hz0 := mix_currentSum_empty_pos G β J
  have hcs : ∀ a b : V, currentSum G β J (pairSrc a b) = twoPt G β J a b *
      currentSum G β J ∅ := fun a b => currentSum_pairSrc_eq G β J a b
  have hw0 := singleW_nonneg G hβ hJ (pairSrc a b)
  have hsum : wInt (singleW G β J (pairSrc a b)) (fun m => ∑ z ∈ Z,
        (if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0)) =
      ∑ z ∈ Z, wInt (singleW G β J (pairSrc a b))
        (fun m => if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0) :=
    wInt_finset_sum Z (fun z m => if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0)
      (fun z _ => sprob_summable G hβ hJ (pairSrc a b) _)
  have hS2 : Summable fun m => singleW G β J (pairSrc a b) m * ∑ z ∈ Z,
      (if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0) := by
    refine summable_mul_of_abs_le (summable_singleW G β J _) hw0 (C := Z.card) fun m => ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)]
    calc ∑ z ∈ Z, (if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0)
        ≤ ∑ _z ∈ Z, (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
      _ = Z.card := by simp
  have key : ∀ E : (↥G.edgeFinset → ℕ) → Prop,
      (∀ m, E m → ∃ z ∈ Z, CurrentConnected G (ofEdgeFun G m) a z) →
      wInt (singleW G β J (pairSrc a b)) (fun m => if E m then 1 else 0) ≤
        ∑ z ∈ Z, wInt (singleW G β J (pairSrc a b))
          (fun m => if CurrentConnected G (ofEdgeFun G m) a z then 1 else 0) := by
    intro E hE
    have hpt : ∀ m, (if E m then (1 : ℝ) else 0) ≤
        ∑ z ∈ Z, (if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0) := by
      intro m
      split_ifs with hEm
      · obtain ⟨z, hz, hc⟩ := hE m hEm
        calc (1 : ℝ) = if CurrentConnected G (ofEdgeFun G m) a z then 1 else 0 := by simp [hc]
          _ ≤ _ := Finset.single_le_sum (f := fun z =>
              if CurrentConnected G (ofEdgeFun G m) a z then (1 : ℝ) else 0)
              (fun _ _ => by split_ifs <;> norm_num) hz
      · exact Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    exact (wInt_mono hw0 (sprob_summable G hβ hJ _ _) hS2 hpt).trans hsum.le
  have h1 := key (fun m => ∃ z ∈ Z, CurrentConnected G (ofEdgeFun G m) a z) fun m h => h
  have h2 : ∀ z ∈ Z, wInt (singleW G β J (pairSrc a b))
      (fun m => if CurrentConnected G (ofEdgeFun G m) a z then 1 else 0)
      ≤ twoPt G β J a z * twoPt G β J z b * currentSum G β J ∅ := by
    intro z _
    have h := wInt_singleW_conn_mul_le G hβ hJ a b z
    rw [hcs, hcs] at h
    have e : twoPt G β J z b * currentSum G β J ∅ * (twoPt G β J a z * currentSum G β J ∅) =
        (twoPt G β J a z * twoPt G β J z b * currentSum G β J ∅) * currentSum G β J ∅ := by ring
    rw [e] at h
    exact le_of_mul_le_mul_right h hz0
  unfold sprob
  rw [hcs, div_le_iff₀ (by positivity), Finset.sum_mul]
  refine h1.trans ((Finset.sum_le_sum h2).trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_)))
  field_simp

open Classical in
/-- **Off-cluster crossing** (#172's cluster bound in `sprob` form). -/
theorem sprob_offCluster_le (A : Finset V) (u : V)
    (hA : ∀ m, Sharpness.sources G (ofEdgeFun G m) = A → A ⊆ curCluster G m u)
    (S : Finset (V × V)) (E : (↥G.edgeFinset → ℕ) → Prop)
    (hE : ∀ m, E m → ∃ p ∈ S, ¬ CurrentConnected G (ofEdgeFun G m) u p.1 ∧
      CurrentConnected G (ofEdgeFun G m) p.1 p.2) (hA0 : 0 < currentSum G β J A) :
    sprob G β J A E ≤ ∑ p ∈ S, twoPt G β J p.1 p.2 ^ 2 := by
  have h := wInt_singleW_offCluster_le G hβ hJ A u hA S E hE
  rw [wInt_singleW_one] at h
  unfold sprob
  rw [div_le_iff₀ hA0]
  convert h using 2

end SprobBounds

end FiniteMixing

/-! ## G. Slabs at a scale -/

section Slabs

/-- The slab map `a ↦ u + (4^K + a₀, a₁, a₂, a₃)`. -/
def slabMap (u : Site 4) (K : ℕ) (a : Fin 4 → ℕ) : Site 4 :=
  fun k => u k + ((if k = 0 then (4 ^ K : ℤ) else 0) + (a k : ℤ))

lemma slabMap_injective (u : Site 4) (K : ℕ) : Function.Injective (slabMap u K) := by
  intro a b h
  funext k
  have := congrFun h k
  simp only [slabMap, add_right_inj] at this
  exact_mod_cast this

/-- The slab `S_K(u) = u + ([4^K, 2·4^K) × [0, 4^K)³)`, `4^{4K}` points. -/
noncomputable def slabPts (u : Site 4) (K : ℕ) : Finset (Site 4) :=
  (Fintype.piFinset fun _ : Fin 4 => Finset.range (4 ^ K)).image (slabMap u K)

lemma card_slabPts (u : Site 4) (K : ℕ) : (slabPts u K).card = 4 ^ (4 * K) := by
  rw [slabPts, Finset.card_image_of_injective _ (slabMap_injective u K), Fintype.card_piFinset]
  simp only [Finset.card_range, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm]

lemma slabPts_supDist {u w : Site 4} {K : ℕ} (hw : w ∈ slabPts u K) :
    4 ^ K ≤ supDist u w ∧ supDist u w ≤ 2 * 4 ^ K := by
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hw
  have ha' : ∀ k, a k < 4 ^ K := fun k => Finset.mem_range.1 (Fintype.mem_piFinset.1 ha k)
  have hk : ∀ k, (slabMap u K a k - u k).natAbs =
      (if k = 0 then 4 ^ K else 0) + a k := by
    intro k
    simp only [slabMap, add_sub_cancel_left]
    split_ifs
    · rw [show (4 : ℤ) ^ K + (a k : ℤ) = ((4 ^ K + a k : ℕ) : ℤ) by push_cast; ring]
      exact Int.natAbs_natCast _
    · simp
  constructor
  · have := bf_natAbs_sub_le_supDist u (slabMap u K a) 0
    rw [hk] at this
    simp only [↓reduceIte] at this
    omega
  · refine Finset.sup_le fun k _ => ?_
    change (slabMap u K a k - u k).natAbs ≤ _
    rw [hk]
    have := ha' k
    split_ifs <;> omega

lemma slabPts_sub_mem {u w w' : Site 4} {K : ℕ} (hw : w ∈ slabPts u K)
    (hw' : w' ∈ slabPts u K) : w' - w ∈ boxFinset 4 (4 ^ (K + 1)) := by
  have h := bf_sub_mem_box_of_supDist (slabPts_supDist hw).2 (slabPts_supDist hw').2
  have e : 2 * (2 * 4 ^ K) = 4 ^ (K + 1) := by rw [pow_succ]; ring
  rwa [e] at h

lemma slabPts_abs_le {u w : Site 4} {K : ℕ} (hw : w ∈ slabPts u K) (k : Fin 4) :
    |(w - u) k| ≤ ((2 * 4 ^ K : ℕ) : ℤ) := by
  rw [Pi.sub_apply, Int.abs_eq_natAbs]
  exact_mod_cast (bf_natAbs_sub_le_supDist u w k).trans (slabPts_supDist hw).2

lemma slabPts_mem_box {u : Site 4} {a n K : ℕ} (hu : u ∈ boxFinset 4 a) (h : a + 2 * 4 ^ K ≤ n)
    {w : Site 4} (hw : w ∈ slabPts u K) : w ∈ boxFinset 4 n := by
  have := tc2_mem_box_of_supDist hu ((slabPts_supDist hw).2.trans (Nat.le_sub_of_add_le' h))
  rwa [Nat.add_sub_cancel' (le_of_add_le_left h)] at this

/-- The slab inside the box graph `B_n`. -/
noncomputable def slabSub (n : ℕ) (u : Site 4) (K : ℕ) : Finset {v // v ∈ boxFinset 4 n} :=
  (slabPts u K).subtype (· ∈ boxFinset 4 n)

lemma mem_slabSub {n : ℕ} {u : Site 4} {K : ℕ} {w : {v // v ∈ boxFinset 4 n}} :
    w ∈ slabSub n u K ↔ w.1 ∈ slabPts u K := Finset.mem_subtype

lemma card_slabSub {n : ℕ} {u : Site 4} {K : ℕ} (h : ∀ w ∈ slabPts u K, w ∈ boxFinset 4 n) :
    (slabSub n u K).card = 4 ^ (4 * K) := by
  rw [slabSub, Finset.card_subtype, Finset.filter_true_of_mem h, card_slabPts]

end Slabs

/-! ## H. The variance budget on 4D slabs -/

section Slab4

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- The Harnack output of a double-regular scale (`doubleRegular4_harnack_supDist`), with
constant `CH`. -/
def DRHarn (CH : ℝ) (K : ℕ) : Prop :=
  ∀ (x v v' : Site 4) (wd : ℕ), 4 ^ K ≤ supDist x v → supDist x v ≤ 2 * 4 ^ K →
    supDist v v' ≤ wd → 2 * wd ≤ supDist x v →
      |Gc (v' - x) - Gc (v - x)| ≤ CH * ((wd : ℝ) / (4 : ℝ) ^ K) * Gc (v - x)

/-- The diagonal box-sum output of a double-regular scale (`doubleRegular4_box_sum_le`). -/
def DRBox (Cdg : ℝ) (K : ℕ) : Prop :=
  ∀ z : Site 4, (∀ k, |z k| ≤ ((2 * 4 ^ K : ℕ) : ℤ)) →
    ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y ≤ Cdg * (4 : ℝ) ^ (4 * K) * Gc z

lemma doubleRegular4_DRHarn {K : ℕ} (hK : DoubleRegular4 K) :
    DRHarn (16 * (4 : ℝ) ^ 288) K :=
  fun _ _ _ _ h1 h2 hv hw => doubleRegular4_harnack_supDist hK h1 h2 hv hw

lemma doubleRegular4_DRBox {K : ℕ} (hK : DoubleRegular4 K) :
    DRBox (20736 * 256 * (4 : ℝ) ^ 192) K :=
  fun z hz => doubleRegular4_box_sum_le hK z hz

lemma one_le_box_sum_Gc (r : ℕ) : 1 ≤ ∑ y ∈ boxFinset 4 r, Gc y := by
  rw [← Gc_origin]
  exact Finset.single_le_sum (f := Gc) (fun y _ => Gc_nonneg y) (origin_mem_boxFinset 4 r)

/-- A slab point has `1 ≤ C_dg 4^{4K} G(w - u)`. -/
lemma one_le_slab_Gc {Cdg : ℝ} {K : ℕ} (hB : DRBox Cdg K) {u w : Site 4}
    (hw : w ∈ slabPts u K) : 1 ≤ Cdg * (4 : ℝ) ^ (4 * K) * Gc (w - u) :=
  (one_le_box_sum_Gc _).trans (hB _ (slabPts_abs_le hw))

lemma Gc_slab_pos {Cdg : ℝ} {K : ℕ} (hB : DRBox Cdg K) {u w : Site 4}
    (hw : w ∈ slabPts u K) : 0 < Gc (w - u) := by
  rcases (Gc_nonneg (w - u)).lt_or_eq with h | h
  · exact h
  · have := one_le_slab_Gc hB hw; rw [← h, mul_zero] at this; norm_num at this

variable {n : ℕ}

/-- The `r` ratio on the box graph. -/
noncomputable abbrev mixR4 (n : ℕ) (u t a b : {v // v ∈ boxFinset 4 n}) : ℝ :=
  mixR (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
    u t a b

lemma mixR4_eq (u t a b : {v // v ∈ boxFinset 4 n}) :
    mixR4 n u t a b = box4G n u t * box4G n a b / (box4G n a t * box4G n u b) := rfl

/-- `r(a, b) ≤ G_n(a, b) / ((1 - s)² G_n(u, b))` when `a` is Harnack-close to `u` seen from
`t`. -/
lemma mixR4_le_ratio {u t a b : {v // v ∈ boxFinset 4 n}} {s : ℝ} (hs1 : s < 1)
    (hGt : 0 < Gc (t.1 - u.1)) (hHt : (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - a.1))
    (hat : (1 - s) * Gc (t.1 - a.1) ≤ box4G n a t) (hub : 0 < box4G n u b) :
    mixR4 n u t a b ≤ box4G n a b / ((1 - s) ^ 2 * box4G n u b) := by
  have hut := box4G_le_Gc n u t
  have hab0 := box4G_nonneg n a b
  have hs0 : 0 < 1 - s := by linarith
  have hat0 : 0 < box4G n a t :=
    lt_of_lt_of_le (by positivity : (0 : ℝ) < (1 - s) * ((1 - s) * Gc (t.1 - u.1)))
      ((mul_le_mul_of_nonneg_left hHt hs0.le).trans hat)
  rw [mixR4_eq, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : box4G n u t * (1 - s) ^ 2 ≤ box4G n a t := by
    calc box4G n u t * (1 - s) ^ 2 ≤ Gc (t.1 - u.1) * (1 - s) ^ 2 :=
          mul_le_mul_of_nonneg_right hut (by positivity)
      _ = (1 - s) * ((1 - s) * Gc (t.1 - u.1)) := by ring
      _ ≤ (1 - s) * Gc (t.1 - a.1) := mul_le_mul_of_nonneg_left hHt hs0.le
      _ ≤ _ := hat
  calc box4G n u t * box4G n a b * ((1 - s) ^ 2 * box4G n u b)
      = (box4G n u t * (1 - s) ^ 2) * (box4G n a b * box4G n u b) := by ring
    _ ≤ box4G n a t * (box4G n a b * box4G n u b) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = box4G n a b * (box4G n a t * box4G n u b) := by ring

lemma four_mul_le_of_gap {K K' : ℕ} (hK1 : 1 ≤ K) (hgap : (4 ^ K) ^ 8 ≤ 4 ^ K') :
    4 * 4 ^ K ≤ 4 ^ K' ∧ 4 ^ K * 4 ^ K ≤ 4 ^ K' := by
  have hX : 4 ≤ 4 ^ K := by
    calc 4 = 4 ^ 1 := (pow_one 4).symm
      _ ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hK1
  have h2 : (4 ^ K) ^ 2 ≤ (4 ^ K) ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  rw [sq] at h2
  constructor
  · nlinarith
  · omega

/-- **Near point seen from a far point:** `G_n(w, w') ≤ (1 + s)/(1 - s) · G_n(u, w')` for `w` at
scale `K` and `w'` at a double-regular scale `K' ≫ K`. -/
lemma box4G_near_far_le {u w w' : {v // v ∈ boxFinset 4 n}} {K K' : ℕ} {s CH : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hCH : 0 ≤ CH) (hK1 : 1 ≤ K) (hH : DRHarn CH K')
    (hw : w.1 ∈ slabPts u.1 K) (hw' : w'.1 ∈ slabPts u.1 K') (hgap : (4 ^ K) ^ 8 ≤ 4 ^ K')
    (hbig : 2 * CH ≤ s * (4 : ℝ) ^ K)
    (hLB : (1 - s) * Gc (w'.1 - u.1) ≤ box4G n u w') :
    box4G n w w' ≤ (1 + s) / (1 - s) * box4G n u w' := by
  obtain ⟨h4, hXX⟩ := four_mul_le_of_gap hK1 hgap
  have hd := slabPts_supDist hw'
  have hsym : supDist w'.1 u.1 = supDist u.1 w'.1 := supDist_comm_k2 _ _
  have hHar := hH w'.1 u.1 w.1 (2 * 4 ^ K) (by rw [hsym]; exact hd.1) (by rw [hsym]; exact hd.2)
    (slabPts_supDist hw).2 (by rw [hsym]; omega)
  have hs0' : 0 < 1 - s := by linarith
  set X : ℝ := (4 : ℝ) ^ K with hXdef
  set Y : ℝ := (4 : ℝ) ^ K' with hYdef
  have hX0 : 0 < X := by positivity
  have hXY : X * X ≤ Y := by
    have : ((4 ^ K * 4 ^ K : ℕ) : ℝ) ≤ ((4 ^ K' : ℕ) : ℝ) := by exact_mod_cast hXX
    push_cast at this; exact this
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hXY
  have hcast : (((2 * 4 ^ K : ℕ) : ℝ)) = 2 * X := by push_cast; rfl
  rw [hcast] at hHar
  have hrat : CH * (2 * X / Y) ≤ s := by
    have e1 : CH * (2 * X / Y) ≤ CH * (2 * X / (X * X)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hXY)
        hCH
    have e2 : CH * (2 * X / (X * X)) = 2 * CH / X := by field_simp
    have e3 : 2 * CH / X ≤ s := by rw [div_le_iff₀ hX0]; linarith
    linarith
  have hG0 := Gc_nonneg (u.1 - w'.1)
  have hG1 : Gc (w.1 - w'.1) ≤ (1 + s) * Gc (u.1 - w'.1) := by
    have := (abs_le.1 hHar).2
    have : CH * (2 * X / Y) * Gc (u.1 - w'.1) ≤ s * Gc (u.1 - w'.1) :=
      mul_le_mul_of_nonneg_right hrat hG0
    linarith
  have hb := box4G_le_Gc n w w'
  rw [Gc_sub_comm] at hb
  rw [Gc_sub_comm u.1] at hG1
  have hGb : Gc (w'.1 - u.1) ≤ box4G n u w' / (1 - s) := by
    rw [le_div_iff₀ hs0']; linarith
  calc box4G n w w' ≤ (1 + s) * Gc (w'.1 - u.1) := hb.trans hG1
    _ ≤ (1 + s) * (box4G n u w' / (1 - s)) :=
        mul_le_mul_of_nonneg_left hGb (by linarith)
    _ = (1 + s) / (1 - s) * box4G n u w' := by ring

/-- **Far point seen from a near point:** `G_n(w', w) ≤ s/(1 - s) · G_n(u, w)`. -/
lemma box4G_far_near_le {u w w' : {v // v ∈ boxFinset 4 n}} {K K' : ℕ} {s C Cdg : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1) (hC : 0 ≤ C) (hIR : Box4IR C) (hK1 : 1 ≤ K) (hB : DRBox Cdg K)
    (hw : w.1 ∈ slabPts u.1 K) (hw' : w'.1 ∈ slabPts u.1 K') (hgap : (4 ^ K) ^ 8 ≤ 4 ^ K')
    (hbig : 4 * C * Cdg ≤ s * (4 : ℝ) ^ K)
    (hLB : (1 - s) * Gc (w.1 - u.1) ≤ box4G n u w) :
    box4G n w' w ≤ s / (1 - s) * box4G n u w := by
  obtain ⟨h4, hXX⟩ := four_mul_le_of_gap hK1 hgap
  have hd := (slabPts_supDist hw).2
  have hd' := (slabPts_supDist hw').1
  have htri := supDist_le_add u.1 w.1 w'.1
  have hsym : supDist w'.1 w.1 = supDist w.1 w'.1 := supDist_comm_k2 _ _
  have hdd : 4 ^ K' ≤ 2 * supDist w'.1 w.1 := by rw [hsym]; omega
  have hpos : 0 < 4 ^ K := by positivity
  have hne : w ≠ w' := by
    rintro rfl; omega
  have hIRw := hIR n w' w hne
  have hs0' : 0 < 1 - s := by linarith
  set X : ℝ := (4 : ℝ) ^ K with hXdef
  set Y : ℝ := (4 : ℝ) ^ K' with hYdef
  set d : ℝ := (supDist w'.1 w.1 : ℝ)
  have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hXY8 : X ^ 8 ≤ Y := by
    have : (((4 ^ K) ^ 8 : ℕ) : ℝ) ≤ ((4 ^ K' : ℕ) : ℝ) := by exact_mod_cast hgap
    push_cast at this; exact this
  have hY0 : 0 < Y := by positivity
  have hdY : Y ≤ 2 * d := by
    have : ((4 ^ K' : ℕ) : ℝ) ≤ ((2 * supDist w'.1 w.1 : ℕ) : ℝ) := by exact_mod_cast hdd
    push_cast at this; exact this
  have hd0 : 0 < d := by linarith
  have h1 : box4G n w' w ≤ 4 * C / Y ^ 2 := by
    refine hIRw.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : Y ^ 2 ≤ 4 * d ^ 2 := by nlinarith
    nlinarith
  have hone := one_le_slab_Gc hB hw
  have hG0 := Gc_nonneg (w.1 - u.1)
  set g := Gc (w.1 - u.1)
  have hX4 : (4 : ℝ) ^ (4 * K) = X ^ 4 := by rw [pow_mul']
  rw [hX4] at hone
  have h2 : 4 * C / Y ^ 2 ≤ s * g := by
    rw [div_le_iff₀ (by positivity)]
    have hX5 : X ^ 4 * X ≤ Y ^ 2 := by
      have : X ^ 4 * X ≤ X ^ 16 := by
        rw [← pow_succ]; exact pow_le_pow_right₀ hX1 (by norm_num)
      have h16 : X ^ 16 = (X ^ 8) ^ 2 := by ring
      rw [h16] at this
      exact this.trans (pow_le_pow_left₀ (by positivity) hXY8 2)
    calc 4 * C ≤ 4 * C * (Cdg * X ^ 4 * g) := le_mul_of_one_le_right (by positivity) hone
      _ = (4 * C * Cdg) * (X ^ 4 * g) := by ring
      _ ≤ (s * X) * (X ^ 4 * g) := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = s * g * (X ^ 4 * X) := by ring
      _ ≤ s * g * Y ^ 2 := mul_le_mul_of_nonneg_left hX5 (by positivity)
  have h3 : s * g ≤ s / (1 - s) * box4G n u w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs0']
    nlinarith
  linarith

/-- `Σ_{w ∈ S_K} G_n(w, w') ≤ C_dg 4^{4K} G(w' - u)` for `w'` in the slab. -/
lemma sum_box4G_slab_le {u w' : {v // v ∈ boxFinset 4 n}} {K : ℕ} {Cdg : ℝ} (hB : DRBox Cdg K)
    (hw' : w'.1 ∈ slabPts u.1 K) :
    ∑ w ∈ slabSub n u.1 K, box4G n w w' ≤ Cdg * (4 : ℝ) ^ (4 * K) * Gc (w'.1 - u.1) := by
  have hinj : Set.InjOn (fun w : {v // v ∈ boxFinset 4 n} => w'.1 - w.1) (slabSub n u.1 K) := by
    intro a _ b _ h
    exact Subtype.ext (by simpa using h)
  calc ∑ w ∈ slabSub n u.1 K, box4G n w w' ≤ ∑ w ∈ slabSub n u.1 K, Gc (w'.1 - w.1) :=
        Finset.sum_le_sum fun w _ => box4G_le_Gc n w w'
    _ = ∑ y ∈ (slabSub n u.1 K).image (fun w => w'.1 - w.1), Gc y :=
        (Finset.sum_image hinj).symm
    _ ≤ ∑ y ∈ boxFinset 4 (4 ^ (K + 1)), Gc y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => Gc_nonneg y
        intro y hy
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hy
        exact slabPts_sub_mem (mem_slabSub.1 hw) hw'
    _ ≤ _ := hB _ (slabPts_abs_le hw')

lemma one_add_two_div_cube_le {s : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) :
    (1 + s) / (1 - s) ^ 3 + s / (1 - s) ^ 3 ≤ 1 + 2 * (10 * s) := by
  have hc : 1 - 3 * s ≤ (1 - s) ^ 3 := by nlinarith [sq_nonneg s, mul_nonneg hs0 (sq_nonneg s)]
  have hpos : 0 < (1 - s) ^ 3 := by have : 0 < 1 - s := by linarith
                                    positivity
  rw [← add_div, div_le_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ 1 + 20 * s)]

/-- **Off-diagonal pair:** `r(a, b) + r(b, a) ≤ 1 + 20 s` for `a` at scale `K` and `b` at a
double-regular scale `K' ≫ K`. -/
lemma mixR4_pair_le {u t a b : {v // v ∈ boxFinset 4 n}} {K K' : ℕ} {s C CH Cdg : ℝ}
    (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) (hC : 0 ≤ C) (hIR : Box4IR C) (hCH : 0 ≤ CH) (hK1 : 1 ≤ K)
    (hH' : DRHarn CH K') (hB : DRBox Cdg K) (hB' : DRBox Cdg K')
    (ha : a.1 ∈ slabPts u.1 K) (hb : b.1 ∈ slabPts u.1 K') (hgap : (4 ^ K) ^ 8 ≤ 4 ^ K')
    (hbig1 : 2 * CH ≤ s * (4 : ℝ) ^ K) (hbig2 : 4 * C * Cdg ≤ s * (4 : ℝ) ^ K)
    (hGt : 0 < Gc (t.1 - u.1))
    (hHa : (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - a.1))
    (hHb : (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - b.1))
    (hLat : (1 - s) * Gc (t.1 - a.1) ≤ box4G n a t) (hLbt : (1 - s) * Gc (t.1 - b.1) ≤ box4G n b t)
    (hLua : (1 - s) * Gc (a.1 - u.1) ≤ box4G n u a)
    (hLub : (1 - s) * Gc (b.1 - u.1) ≤ box4G n u b) :
    mixR4 n u t a b + mixR4 n u t b a ≤ 1 + 2 * (10 * s) := by
  have hs1 : s < 1 := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hua0 : 0 < box4G n u a := lt_of_lt_of_le (mul_pos hs' (Gc_slab_pos hB ha)) hLua
  have hub0 : 0 < box4G n u b := lt_of_lt_of_le (mul_pos hs' (Gc_slab_pos hB' hb)) hLub
  have r1 := mixR4_le_ratio hs1 hGt hHa hLat hub0
  have r2 := mixR4_le_ratio hs1 hGt hHb hLbt hua0
  have g1 := box4G_near_far_le hs0 hs1 hCH hK1 hH' ha hb hgap hbig1 hLub
  have g2 := box4G_far_near_le hs0 hs1 hC hIR hK1 hB ha hb hgap hbig2 hLua
  have q1 : box4G n a b / ((1 - s) ^ 2 * box4G n u b) ≤ (1 + s) / (1 - s) ^ 3 := by
    calc box4G n a b / ((1 - s) ^ 2 * box4G n u b)
        ≤ ((1 + s) / (1 - s) * box4G n u b) / ((1 - s) ^ 2 * box4G n u b) :=
          div_le_div_of_nonneg_right g1 (by positivity)
      _ = (1 + s) / (1 - s) ^ 3 := by field_simp
  have q2 : box4G n b a / ((1 - s) ^ 2 * box4G n u a) ≤ s / (1 - s) ^ 3 := by
    calc box4G n b a / ((1 - s) ^ 2 * box4G n u a)
        ≤ (s / (1 - s) * box4G n u a) / ((1 - s) ^ 2 * box4G n u a) :=
          div_le_div_of_nonneg_right g2 (by positivity)
      _ = s / (1 - s) ^ 3 := by field_simp
  linarith [one_add_two_div_cube_le hs0 hs8]

/-- **Variance budget on 4D slabs (0 Props):** with weights uniform on `N` slabs at double-regular
scales with gaps, `η ≤ 20 s + 4 C_dg / N`. -/
theorem mixEta_slabs_le {N : ℕ} (hN : 0 < N) {u t : {v // v ∈ boxFinset 4 n}} {Ks : ℕ → ℕ}
    {F : Finset (Site 4)} {s C CH Cdg : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) (hC : 0 ≤ C)
    (hIR : Box4IR C) (hCH : 0 ≤ CH) (hCdg : 0 ≤ Cdg)
    (hK1 : ∀ m < N, 1 ≤ Ks m) (hH : ∀ m < N, DRHarn CH (Ks m)) (hB : ∀ m < N, DRBox Cdg (Ks m))
    (hgap : ∀ m < N, ∀ m' < N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m')
    (hbig : ∀ m < N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m)
    (hbox : ∀ m < N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n)
    (hFu : u.1 ∈ F) (hFt : t.1 ∈ F) (hFS : ∀ m < N, slabPts u.1 (Ks m) ⊆ F)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ F → b.1 ∈ F →
      (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (hGt : 0 < Gc (t.1 - u.1))
    (hHt : ∀ m < N, ∀ w ∈ slabPts u.1 (Ks m), (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - w)) :
    mixEta (graphS 4 (boxFinset 4 n)) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 (boxFinset 4 n)))
      u t ((Finset.range N).sigma fun m => slabSub n u.1 (Ks m)) (fun i => i.2)
      (blockW N fun m => slabSub n u.1 (Ks m)) ≤ 20 * s + 4 * Cdg / N := by
  have hs1 : s < 1 := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hcard : ∀ m < N, (slabSub n u.1 (Ks m)).card = 4 ^ (4 * Ks m) :=
    fun m hm => card_slabSub (hbox m hm)
  have hS : ∀ m < N, (slabSub n u.1 (Ks m)).Nonempty := fun m hm =>
    Finset.card_pos.1 (by rw [hcard m hm]; positivity)
  have hoff : ∀ m < N, ∀ m' < N, m ≠ m' → ∀ w ∈ slabSub n u.1 (Ks m),
      ∀ w' ∈ slabSub n u.1 (Ks m'), mixR4 n u t w w' + mixR4 n u t w' w ≤ 1 + 2 * (10 * s) := by
    intro m hm m' hm' hne w hw w' hw'
    have hw1 := mem_slabSub.1 hw
    have hw1' := mem_slabSub.1 hw'
    have hFw := hFS m hm hw1
    have hFw' := hFS m' hm' hw1'
    rcases lt_or_gt_of_ne hne with h | h
    · exact mixR4_pair_le hs0 hs8 hC hIR hCH (hK1 m hm) (hH m' hm') (hB m hm) (hB m' hm')
        hw1 hw1' (hgap m hm m' hm' h) (hbig m hm).1 (hbig m hm).2 hGt (hHt m hm _ hw1)
        (hHt m' hm' _ hw1') (hLB w t hFw hFt) (hLB w' t hFw' hFt) (hLB u w hFu hFw)
        (hLB u w' hFu hFw')
    · rw [add_comm]
      exact mixR4_pair_le hs0 hs8 hC hIR hCH (hK1 m' hm') (hH m hm) (hB m' hm') (hB m hm)
        hw1' hw1 (hgap m' hm' m hm h) (hbig m' hm').1 (hbig m' hm').2 hGt (hHt m' hm' _ hw1')
        (hHt m hm _ hw1) (hLB w' t hFw' hFt) (hLB w t hFw hFt) (hLB u w' hFu hFw')
        (hLB u w hFu hFw)
  have hdiag : ∀ m < N, ∑ w ∈ slabSub n u.1 (Ks m), ∑ w' ∈ slabSub n u.1 (Ks m),
      (mixR4 n u t w w' + mixR4 n u t w' w) ≤
        2 * (2 * Cdg) * ((slabSub n u.1 (Ks m)).card : ℝ) ^ 2 := by
    intro m hm
    set S := slabSub n u.1 (Ks m)
    set X4 : ℝ := (4 : ℝ) ^ (4 * Ks m)
    have hcS : (S.card : ℝ) = X4 := by rw [hcard m hm]; push_cast; rfl
    have hT : ∑ w ∈ S, ∑ w' ∈ S, mixR4 n u t w w' ≤ 2 * Cdg * (S.card : ℝ) ^ 2 := by
      rw [Finset.sum_comm]
      have hrow : ∀ w' ∈ S, ∑ w ∈ S, mixR4 n u t w w' ≤ 2 * Cdg * X4 := by
        intro w' hw'
        have hw1' := mem_slabSub.1 hw'
        have hFw' := hFS m hm hw1'
        have hLw' := hLB u w' hFu hFw'
        have hGw' := Gc_slab_pos (hB m hm) hw1'
        have hub0 : 0 < box4G n u w' := lt_of_lt_of_le (mul_pos hs' hGw') hLw'
        have hr : ∀ w ∈ S, mixR4 n u t w w' ≤ box4G n w w' / ((1 - s) ^ 2 * box4G n u w') :=
          fun w hw => mixR4_le_ratio hs1 hGt (hHt m hm _ (mem_slabSub.1 hw))
            (hLB w t (hFS m hm (mem_slabSub.1 hw)) hFt) hub0
        have hsum := sum_box4G_slab_le (hB m hm) hw1'
        have hGb : Gc (w'.1 - u.1) ≤ box4G n u w' / (1 - s) := by
          rw [le_div_iff₀ hs']; linarith
        have hc3 : (1 : ℝ) ≤ 2 * (1 - s) ^ 3 := by
          nlinarith [sq_nonneg s, mul_nonneg hs0 (sq_nonneg s)]
        calc ∑ w ∈ S, mixR4 n u t w w'
            ≤ ∑ w ∈ S, box4G n w w' / ((1 - s) ^ 2 * box4G n u w') := Finset.sum_le_sum hr
          _ = (∑ w ∈ S, box4G n w w') / ((1 - s) ^ 2 * box4G n u w') := by
              rw [Finset.sum_div]
          _ ≤ (Cdg * X4 * (box4G n u w' / (1 - s))) / ((1 - s) ^ 2 * box4G n u w') :=
              div_le_div_of_nonneg_right (hsum.trans (mul_le_mul_of_nonneg_left hGb
                (by positivity))) (by positivity)
          _ = Cdg * X4 / (1 - s) ^ 3 := by field_simp
          _ ≤ 2 * Cdg * X4 := by
              rw [div_le_iff₀ (by positivity)]
              nlinarith [mul_nonneg hCdg (by positivity : (0 : ℝ) ≤ X4)]
      calc ∑ w' ∈ S, ∑ w ∈ S, mixR4 n u t w w' ≤ ∑ _w' ∈ S, 2 * Cdg * X4 :=
            Finset.sum_le_sum hrow
        _ = 2 * Cdg * (S.card : ℝ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, hcS]; ring
    have hT' : ∑ w ∈ S, ∑ w' ∈ S, mixR4 n u t w' w ≤ 2 * Cdg * (S.card : ℝ) ^ 2 := by
      rw [Finset.sum_comm]; exact hT
    simp only [Finset.sum_add_distrib]
    linarith
  have h := mixEta_block_le (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) u t hN hS (δ := 10 * s) (Cd := 2 * Cdg)
    (by positivity) hoff hdiag
  have e : 2 * (10 * s) + 2 * (2 * Cdg) / (N : ℝ) = 20 * s + 4 * Cdg / N := by ring
  linarith

end Slab4

/-! ## I. The four crossing events on the box graph -/

section Cross4

variable {n : ℕ}

/-- The inner ball `{a : ‖a - u‖_∞ < ρ}` of `B_n`. -/
noncomputable def ballIn (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun a => supDist u.1 a.1 < ρ

/-- The outer region `{a : ρo ≤ ‖a - u‖_∞}` of `B_n`. -/
noncomputable def ballOut (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (ρo : ℕ) :
    Finset {v // v ∈ boxFinset 4 n} :=
  Finset.univ.filter fun a => ρo ≤ supDist u.1 a.1

lemma mem_ballIn {u a : {v // v ∈ boxFinset 4 n}} {ρ : ℕ} :
    a ∈ ballIn n u ρ ↔ supDist u.1 a.1 < ρ := by simp [ballIn]

lemma mem_ballOut {u a : {v // v ∈ boxFinset 4 n}} {ρo : ℕ} :
    a ∈ ballOut n u ρo ↔ ρo ≤ supDist u.1 a.1 := by simp [ballOut]

local notation "GB" n => graphS 4 (boxFinset 4 n)

lemma cross_hβ : (0 : ℝ) ≤ Ising.betaC 4 := betaC_four_pos.le

lemma cross_hJ : ∀ e ∈ (graphS 4 (boxFinset 4 n)).edgeFinset,
    0 ≤ unitEdgeCoupling (graphS 4 (boxFinset 4 n)) e :=
  fun e _ => unitEdgeCoupling_nonneg _ e

lemma currentSum_pairSrc_pos4 {a b : {v // v ∈ boxFinset 4 n}} (h : 0 < box4G n a b) :
    0 < currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc a b) := by
  rw [currentSum_pairSrc_eq]
  exact mul_pos h (mix_currentSum_empty_pos _ _ _)

/-- The off-cluster pair: a crossing `b ↔ a` from `B(u, ρ)` to `‖a - u‖ ≥ ρo` that misses the
cluster of `c` meets `S(u, ρ - 1) × S(u, ρo)` off that cluster. -/
lemma offCluster_pair_spheres {m : Current {v // v ∈ boxFinset 4 n}} {u c a b :
    {v // v ∈ boxFinset 4 n}} {ρ ρo : ℕ} (h1 : 1 ≤ ρ) (h12 : ρ ≤ ρo)
    (hb : supDist u.1 b.1 < ρ) (ha : ρo ≤ supDist u.1 a.1)
    (hba : CurrentConnected (graphS 4 (boxFinset 4 n)) m b a)
    (hcb : ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) m c b) :
    ∃ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo,
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) m c p.1 ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) m p.1 p.2 := by
  obtain ⟨v1, hbv1, hv1⟩ := exists_supDist_eq_of_connected m u.1 hba (r := ρ - 1)
    (by omega) (by omega)
  have hv1a : CurrentConnected (graphS 4 (boxFinset 4 n)) m v1 a :=
    SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hbv1) hba
  obtain ⟨v2, hv12, hv2⟩ := exists_supDist_eq_of_connected m u.1 hv1a (r := ρo)
    (by omega) ha
  refine ⟨(v1, v2), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hv2⟩⟩, fun hc => hcb ?_, hv12⟩
  exact SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm hbv1)

/-- **Step 2, near current.** `P^{uv}[B(u, ρ) ↔ {‖·‖ ≥ ρo}] ≤
Σ_{z ∈ S(ρo)} G(u,z)G(z,v)/G(u,v) + Σ_{S(ρ-1) × S(ρo)} G²`. -/
theorem sprob_cross_near_le (u v : {v // v ∈ boxFinset 4 n}) {ρ ρo : ℕ} (h1 : 1 ≤ ρ)
    (h12 : ρ ≤ ρo) (huv : 0 < box4G n u v) :
    sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u v)
        (MixCross (graphS 4 (boxFinset 4 n)) (ballIn n u ρ) (ballOut n u ρo)) ≤
      ∑ z ∈ box4Sphere n u ρo, box4G n u z * box4G n z v / box4G n u v +
        ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo, box4G n p.1 p.2 ^ 2 := by
  refine (sprob_or_le _ cross_hβ cross_hJ _ (E₁ := fun m => ∃ z ∈ box4Sphere n u ρo,
      CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u z)
    (E₂ := fun m => ∃ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo,
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u p.1 ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) p.1 p.2) ?_).trans
    (add_le_add (sprob_conn_le _ cross_hβ cross_hJ u v _ huv)
      (sprob_offCluster_le _ cross_hβ cross_hJ _ u ?_ _ _ (fun _ h => h)
        (currentSum_pairSrc_pos4 huv)))
  · intro m ⟨a, ha, b, hb, hba⟩
    rw [mem_ballOut] at ha
    rw [mem_ballIn] at hb
    by_cases hub : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u b
    · left
      obtain ⟨z, huz, hz⟩ := exists_supDist_eq_of_connected _ u.1
        (SimpleGraph.Reachable.trans hub hba) (r := ρo) (by simp [supDist_self_zero]) ha
      exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, huz⟩
    · right
      exact offCluster_pair_spheres h1 h12 hb ha hba hub
  · intro m hm
    rw [pairSrc_comm] at hm ⊢
    exact pairSrc_subset_curCluster _ hm

/-- **Step 2, far current.** `P^{vx}[{‖·‖ ≥ ρo} ↔ B(u, ρ)] ≤
Σ_{z ∈ S(ρ-1)} G(x,z)G(z,v)/G(x,v) + Σ_{S(ρ-1) × S(ρo)} G²` for `‖x - u‖ ≥ ρ - 1`. -/
theorem sprob_cross_far_le (u v x : {v // v ∈ boxFinset 4 n}) {ρ ρo : ℕ} (h1 : 1 ≤ ρ)
    (h12 : ρ ≤ ρo) (hx : ρ - 1 ≤ supDist u.1 x.1) (hvx : 0 < box4G n x v) :
    sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc v x)
        (MixCross (graphS 4 (boxFinset 4 n)) (ballOut n u ρo) (ballIn n u ρ)) ≤
      ∑ z ∈ box4Sphere n u (ρ - 1), box4G n x z * box4G n z v / box4G n x v +
        ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo, box4G n p.1 p.2 ^ 2 := by
  rw [pairSrc_comm v x]
  refine (sprob_or_le _ cross_hβ cross_hJ _ (E₁ := fun m => ∃ z ∈ box4Sphere n u (ρ - 1),
      CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) x z)
    (E₂ := fun m => ∃ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo,
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) x p.1 ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) p.1 p.2) ?_).trans
    (add_le_add (sprob_conn_le _ cross_hβ cross_hJ x v _ hvx)
      (sprob_offCluster_le _ cross_hβ cross_hJ _ x ?_ _ _ (fun _ h => h)
        (currentSum_pairSrc_pos4 hvx)))
  · intro m ⟨a, ha, b, hb, hba⟩
    rw [mem_ballIn] at ha
    rw [mem_ballOut] at hb
    have hab := SimpleGraph.Reachable.symm hba
    by_cases hxa : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) x a
    · left
      obtain ⟨z, haz, hz⟩ := exists_supDist_eq_of_connected _ u.1
        (SimpleGraph.Reachable.symm hxa) (r := ρ - 1) (by omega) hx
      exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩,
        SimpleGraph.Reachable.trans hxa haz⟩
    · right
      exact offCluster_pair_spheres h1 h12 ha hb hab hxa
  · intro m hm
    rw [pairSrc_comm] at hm ⊢
    exact pairSrc_subset_curCluster _ hm

/-- **Step 1, near current** (`Far = {t}`): `P^{uw}[B(u, ρ) ↔ t] ≤
G(u,t)G(t,w)/G(u,w) + Σ_{S(ρ-1) × {t}} G²` for `‖t - u‖ ≥ ρ`. -/
theorem sprob_cross_pt_near_le (u w t : {v // v ∈ boxFinset 4 n}) {ρ : ℕ} (h1 : 1 ≤ ρ)
    (ht : ρ ≤ supDist u.1 t.1) (huw : 0 < box4G n u w) :
    sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u w)
        (MixCross (graphS 4 (boxFinset 4 n)) (ballIn n u ρ) {t}) ≤
      ∑ z ∈ ({t} : Finset _), box4G n u z * box4G n z w / box4G n u w +
        ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _), box4G n p.1 p.2 ^ 2 := by
  refine (sprob_or_le _ cross_hβ cross_hJ _ (E₁ := fun m => ∃ z ∈ ({t} : Finset _),
      CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u z)
    (E₂ := fun m => ∃ p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _),
      ¬ CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u p.1 ∧
        CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) p.1 p.2) ?_).trans
    (add_le_add (sprob_conn_le _ cross_hβ cross_hJ u w _ huw)
      (sprob_offCluster_le _ cross_hβ cross_hJ _ u ?_ _ _ (fun _ h => h)
        (currentSum_pairSrc_pos4 huw)))
  · intro m ⟨a, ha, b, hb, hba⟩
    rw [Finset.mem_singleton] at ha
    subst ha
    rw [mem_ballIn] at hb
    by_cases hub : CurrentConnected (graphS 4 (boxFinset 4 n)) (ofEdgeFun _ m) u b
    · left
      exact ⟨a, Finset.mem_singleton_self _, SimpleGraph.Reachable.trans hub hba⟩
    · right
      obtain ⟨v1, hbv1, hv1⟩ := exists_supDist_eq_of_connected _ u.1 hba (r := ρ - 1)
        (by omega) (by omega)
      refine ⟨(v1, a), Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hv1⟩,
        Finset.mem_singleton_self _⟩, fun hc => hub ?_,
        SimpleGraph.Reachable.trans (SimpleGraph.Reachable.symm hbv1) hba⟩
      exact SimpleGraph.Reachable.trans hc (SimpleGraph.Reachable.symm hbv1)
  · intro m hm
    rw [pairSrc_comm] at hm ⊢
    exact pairSrc_subset_curCluster _ hm

/-- **Step 1, far current** (`Far = {t}`): `P^{wt}[t ↔ B(u, ρ)] ≤
Σ_{z ∈ S(ρ-1)} G(t,z)G(z,w)/G(t,w)` for `‖t - u‖ ≥ ρ - 1`. -/
theorem sprob_cross_pt_far_le (u w t : {v // v ∈ boxFinset 4 n}) {ρ : ℕ}
    (ht : ρ - 1 ≤ supDist u.1 t.1) (htw : 0 < box4G n t w) :
    sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc w t)
        (MixCross (graphS 4 (boxFinset 4 n)) {t} (ballIn n u ρ)) ≤
      ∑ z ∈ box4Sphere n u (ρ - 1), box4G n t z * box4G n z w / box4G n t w := by
  rw [pairSrc_comm w t]
  refine (sprob_mono _ cross_hβ cross_hJ _ ?_).trans (sprob_conn_le _ cross_hβ cross_hJ t w _ htw)
  intro m ⟨a, ha, b, hb, hba⟩
  rw [mem_ballIn] at ha
  rw [Finset.mem_singleton] at hb
  subst hb
  obtain ⟨z, haz, hz⟩ := exists_supDist_eq_of_connected _ u.1
    (SimpleGraph.Reachable.symm hba) (r := ρ - 1) (by omega) ht
  exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _, hz⟩, SimpleGraph.Reachable.trans hba haz⟩

end Cross4

/-! ## J. Size of the crossing sums -/

section CrossSize

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

variable {n : ℕ}

/-- `G_n(a, b) ≤ 4C / r²` when `r ≤ 2 ‖b - a‖_∞`, `r > 0`. -/
lemma box4G_le_of_far {C : ℝ} (hC : 0 ≤ C) (hIR : Box4IR C) {a b : {v // v ∈ boxFinset 4 n}}
    {r : ℕ} (hr : 0 < r) (h : r ≤ 2 * supDist a.1 b.1) :
    box4G n a b ≤ 4 * C / (r : ℝ) ^ 2 := by
  have hne : b ≠ a := by
    rintro rfl; rw [supDist_self_zero] at h; omega
  refine (hIR n a b hne).trans ?_
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hd : (r : ℝ) ≤ 2 * (supDist a.1 b.1 : ℝ) := by exact_mod_cast h
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith [sq_nonneg ((r : ℝ)), mul_le_mul hd hd hr'.le (by positivity)]

/-- `1 / G_n(u, w) ≤ 2 C_dg 4^{4K}` for a slab point (`s ≤ 1/2`). -/
lemma inv_box4G_slab_le {u w : {v // v ∈ boxFinset 4 n}} {K : ℕ} {s Cdg : ℝ} (hs : s ≤ 1 / 2)
    (hB : DRBox Cdg K) (hw : w.1 ∈ slabPts u.1 K)
    (hLB : (1 - s) * Gc (w.1 - u.1) ≤ box4G n u w) :
    1 / box4G n u w ≤ 2 * Cdg * (4 : ℝ) ^ (4 * K) := by
  have hone := one_le_slab_Gc hB hw
  have hG := Gc_slab_pos hB hw
  have hpos : 0 < box4G n u w := lt_of_lt_of_le (by nlinarith) hLB
  rw [div_le_iff₀ hpos]
  nlinarith

/-- **(c1)** `Σ_{z ∈ S(ρo)} G(u,z)G(z,v)/G(u,v) ≤ 6912 C² C_dg 4^{4K} / ρo`. -/
lemma sum_near_inCluster_le {u v : {v // v ∈ boxFinset 4 n}} {K ρo : ℕ} {s C Cdg : ℝ}
    (hC : 0 ≤ C) (hIR : Box4IR C) (hs : s ≤ 1 / 2) (hB : DRBox Cdg K)
    (hv : v.1 ∈ slabPts u.1 K) (hρo : 4 * 4 ^ K ≤ ρo)
    (hLB : (1 - s) * Gc (v.1 - u.1) ≤ box4G n u v) :
    ∑ z ∈ box4Sphere n u ρo, box4G n u z * box4G n z v / box4G n u v ≤
      6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * K) / ρo := by
  have hX : 0 < 4 ^ K := by positivity
  have hρ0 : 0 < ρo := by omega
  have hρ : (0 : ℝ) < ρo := by exact_mod_cast hρ0
  have hinv := inv_box4G_slab_le hs hB hv hLB
  have hCdg : 0 ≤ Cdg := by
    have := one_le_slab_Gc hB hv
    by_contra h
    have h' : Cdg * (4 : ℝ) ^ (4 * K) * Gc (v.1 - u.1) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (Gc_nonneg _)
    linarith
  have hc1 : 0 ≤ 4 * C / (ρo : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  have hc2 : 0 ≤ 2 * Cdg * (4 : ℝ) ^ (4 * K) := by positivity
  have hterm : ∀ z ∈ box4Sphere n u ρo, box4G n u z * box4G n z v / box4G n u v ≤
      (4 * C / (ρo : ℝ) ^ 2) * (4 * C / (ρo : ℝ) ^ 2) * (2 * Cdg * (4 : ℝ) ^ (4 * K)) := by
    intro z hz
    have hzd : supDist u.1 z.1 = ρo := (Finset.mem_filter.1 hz).2
    have h1 := box4G_le_of_far (n := n) hC hIR (a := u) (b := z) hρ0 (by omega)
    have hvd := (slabPts_supDist hv).2
    have htri := supDist_le_add u.1 v.1 z.1
    have hsym : supDist z.1 v.1 = supDist v.1 z.1 := supDist_comm_k2 _ _
    have h2 := box4G_le_of_far (n := n) hC hIR (a := z) (b := v) hρ0 (by rw [hsym]; omega)
    rw [div_eq_mul_one_div]
    exact mul_le_mul (mul_le_mul h1 h2 (box4G_nonneg _ _ _) hc1) hinv
      (div_nonneg zero_le_one (box4G_nonneg _ _ _)) (mul_nonneg hc1 hc1)
  calc ∑ z ∈ box4Sphere n u ρo, box4G n u z * box4G n z v / box4G n u v
      ≤ ∑ _z ∈ box4Sphere n u ρo,
          (4 * C / (ρo : ℝ) ^ 2) * (4 * C / (ρo : ℝ) ^ 2) * (2 * Cdg * (4 : ℝ) ^ (4 * K)) :=
        Finset.sum_le_sum hterm
    _ = (box4Sphere n u ρo).card *
          ((4 * C / (ρo : ℝ) ^ 2) * (4 * C / (ρo : ℝ) ^ 2) * (2 * Cdg * (4 : ℝ) ^ (4 * K))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (216 * (ρo : ℝ) ^ 3) *
          ((4 * C / (ρo : ℝ) ^ 2) * (4 * C / (ρo : ℝ) ^ 2) * (2 * Cdg * (4 : ℝ) ^ (4 * K))) :=
        mul_le_mul_of_nonneg_right (card_box4Sphere_le n u hρ0)
          (mul_nonneg (mul_nonneg hc1 hc1) hc2)
    _ = 6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * K) / ρo := by field_simp; ring

/-- **(c2)** the sphere-pair sum is at most `746496 C² ρ³ / ρo` for `2ρ ≤ ρo`. -/
lemma sum_sq_spheres_le {u : {v // v ∈ boxFinset 4 n}} {ρ ρo : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hIR : Box4IR C) (h2 : 2 ≤ ρ) (hρo : 2 * ρ ≤ ρo) :
    ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ box4Sphere n u ρo, box4G n p.1 p.2 ^ 2 ≤
      746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo := by
  have h := sum_box4G_sq_spheres_le hC hIR n u (r₁ := ρ - 1) (r₂ := ρo) (by omega) (by omega)
  refine h.trans ?_
  have hc : ((ρ - 1 : ℕ) : ℝ) = (ρ : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  rw [hc]
  have hρ : (2 : ℝ) ≤ ρ := by exact_mod_cast h2
  have hρo : 2 * (ρ : ℝ) ≤ ρo := by exact_mod_cast hρo
  have hd : (ρo : ℝ) / 2 ≤ (ρo : ℝ) - ((ρ : ℝ) - 1) := by linarith
  have hd0 : (0 : ℝ) < (ρo : ℝ) / 2 := by linarith
  have hq : (C / ((ρo : ℝ) - ((ρ : ℝ) - 1)) ^ 2) ^ 2 ≤ (C / ((ρo : ℝ) / 2) ^ 2) ^ 2 := by
    gcongr
  have hr1 : ((ρ : ℝ) - 1) ^ 3 ≤ (ρ : ℝ) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
  calc 216 * ((ρ : ℝ) - 1) ^ 3 * (216 * (ρo : ℝ) ^ 3) *
        (C / ((ρo : ℝ) - ((ρ : ℝ) - 1)) ^ 2) ^ 2
      ≤ 216 * (ρ : ℝ) ^ 3 * (216 * (ρo : ℝ) ^ 3) * (C / ((ρo : ℝ) / 2) ^ 2) ^ 2 := by
        gcongr
    _ = 746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo := by field_simp; ring

/-- **(c3)/(c6)** `Σ_{z ∈ S(ρ-1)} G(t,z)G(z,w)/G(t,w) ≤ 1728 C ρ³ / 4^{2K}` when `t` is
Harnack-flat over `B(u, W)`. -/
lemma sum_far_inCluster_le {u t w : {v // v ∈ boxFinset 4 n}} {K ρ W : ℕ} {s C : ℝ}
    (hC : 0 ≤ C) (hIR : Box4IR C) (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) (h2 : 2 ≤ ρ)
    (hw : w.1 ∈ slabPts u.1 K) (hρX : 2 * ρ ≤ 4 ^ K) (hW : ρ ≤ W) (hWw : 2 * 4 ^ K ≤ W)
    (hHt : ∀ y : Site 4, supDist u.1 y ≤ W →
      |Gc (y - t.1) - Gc (u.1 - t.1)| ≤ s * Gc (u.1 - t.1))
    (hGt : 0 < Gc (u.1 - t.1)) (hLB : (1 - s) * Gc (w.1 - t.1) ≤ box4G n t w) :
    ∑ z ∈ box4Sphere n u (ρ - 1), box4G n t z * box4G n z w / box4G n t w ≤
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ K) ^ 2 := by
  set X : ℕ := 4 ^ K with hXdef
  have hX0 : 0 < X := by positivity
  have hwd := slabPts_supDist hw
  have hHw := abs_le.1 (hHt w.1 (by omega))
  have hGw : (1 - s) * Gc (u.1 - t.1) ≤ Gc (w.1 - t.1) := by linarith
  have hs' : 0 < 1 - s := by linarith
  have htw0 : 0 < box4G n t w :=
    lt_of_lt_of_le (mul_pos hs' (lt_of_lt_of_le (mul_pos hs' hGt) hGw)) hLB
  have hc1 : 0 ≤ 4 * C / ((X : ℕ) : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  have hterm : ∀ z ∈ box4Sphere n u (ρ - 1), box4G n t z * box4G n z w / box4G n t w ≤
      2 * (4 * C / ((X : ℕ) : ℝ) ^ 2) := by
    intro z hz
    have hzd : supDist u.1 z.1 = ρ - 1 := (Finset.mem_filter.1 hz).2
    have hHz := abs_le.1 (hHt z.1 (by omega))
    have hgz : box4G n t z ≤ 2 * box4G n t w := by
      have e1 := box4G_le_Gc n t z
      have e2 : (1 + s) * Gc (u.1 - t.1) ≤ 2 * ((1 - s) * ((1 - s) * Gc (u.1 - t.1))) := by
        have : (1 + s) ≤ 2 * ((1 - s) * (1 - s)) := by nlinarith
        nlinarith
      have e3 : 2 * ((1 - s) * ((1 - s) * Gc (u.1 - t.1))) ≤ 2 * box4G n t w := by
        have := mul_le_mul_of_nonneg_left hGw hs'.le
        linarith
      linarith
    have htri := supDist_le_add u.1 z.1 w.1
    have h2' := box4G_le_of_far (n := n) hC hIR (a := z) (b := w) hX0 (by omega)
    calc box4G n t z * box4G n z w / box4G n t w
        = box4G n t z / box4G n t w * box4G n z w := by ring
      _ ≤ 2 * (4 * C / ((X : ℕ) : ℝ) ^ 2) := by
          refine mul_le_mul ((div_le_iff₀ htw0).2 hgz) h2' (box4G_nonneg _ _ _) (by norm_num)
  have hρ1 : 1 ≤ ρ - 1 := by omega
  have hcard := card_box4Sphere_le n u hρ1
  have hcr : (((ρ - 1 : ℕ) : ℝ)) ^ 3 ≤ (ρ : ℝ) ^ 3 := by
    have : ((ρ - 1 : ℕ) : ℝ) ≤ ρ := by exact_mod_cast Nat.sub_le ρ 1
    exact pow_le_pow_left₀ (by positivity) this 3
  calc ∑ z ∈ box4Sphere n u (ρ - 1), box4G n t z * box4G n z w / box4G n t w
      ≤ ∑ _z ∈ box4Sphere n u (ρ - 1), 2 * (4 * C / ((X : ℕ) : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (box4Sphere n u (ρ - 1)).card * (2 * (4 * C / ((X : ℕ) : ℝ) ^ 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (216 * (ρ : ℝ) ^ 3) * (2 * (4 * C / ((X : ℕ) : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (by linarith)
    _ = 1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ K) ^ 2 := by
        rw [hXdef]; push_cast; field_simp; ring

/-- **(c4)** `G(u,t)G(t,w)/G(u,w) ≤ 32 C² C_dg 4^{4K} / d⁴` with `d = ‖t - u‖ ≥ 4·4^K`. -/
lemma near_pt_term_le {u t w : {v // v ∈ boxFinset 4 n}} {K : ℕ} {s C Cdg : ℝ}
    (hC : 0 ≤ C) (hIR : Box4IR C) (hs : s ≤ 1 / 2) (hB : DRBox Cdg K)
    (hw : w.1 ∈ slabPts u.1 K) (hd : 4 * 4 ^ K ≤ supDist u.1 t.1)
    (hLB : (1 - s) * Gc (w.1 - u.1) ≤ box4G n u w) :
    ∑ z ∈ ({t} : Finset _), box4G n u z * box4G n z w / box4G n u w ≤
      32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * K) / (supDist u.1 t.1 : ℝ) ^ 4 := by
  rw [Finset.sum_singleton]
  set d := supDist u.1 t.1 with hddef
  have hX : 0 < 4 ^ K := by positivity
  have hd0 : 0 < d := by omega
  have hwd := (slabPts_supDist hw).2
  have htri := supDist_le_add u.1 w.1 t.1
  have hsym : supDist t.1 w.1 = supDist w.1 t.1 := supDist_comm_k2 _ _
  have h1 := box4G_le_of_far (n := n) hC hIR (a := u) (b := t) hd0 (by omega)
  have h2 := box4G_le_of_far (n := n) hC hIR (a := t) (b := w) hd0 (by rw [hsym]; omega)
  have hinv := inv_box4G_slab_le hs hB hw hLB
  have hc1 : 0 ≤ 4 * C / (d : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  calc box4G n u t * box4G n t w / box4G n u w
      = box4G n u t * box4G n t w * (1 / box4G n u w) := by ring
    _ ≤ (4 * C / (d : ℝ) ^ 2) * (4 * C / (d : ℝ) ^ 2) * (2 * Cdg * (4 : ℝ) ^ (4 * K)) :=
        mul_le_mul (mul_le_mul h1 h2 (box4G_nonneg _ _ _) hc1) hinv
          (div_nonneg zero_le_one (box4G_nonneg _ _ _)) (mul_nonneg hc1 hc1)
    _ = 32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * K) / (d : ℝ) ^ 4 := by
        have : (0 : ℝ) < d := by exact_mod_cast hd0
        field_simp; ring

/-- **(c5)** `Σ_{S(ρ-1) × {t}} G² ≤ 3456 C² ρ³ / d⁴` with `d = ‖t - u‖ ≥ 2ρ`. -/
lemma sum_sq_sphere_pt_le {u t : {v // v ∈ boxFinset 4 n}} {ρ : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hIR : Box4IR C) (h2 : 2 ≤ ρ) (hd : 2 * ρ ≤ supDist u.1 t.1) :
    ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _), box4G n p.1 p.2 ^ 2 ≤
      3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (supDist u.1 t.1 : ℝ) ^ 4 := by
  set d := supDist u.1 t.1 with hddef
  have hd0 : 0 < d := by omega
  have hc1 : 0 ≤ 4 * C / (d : ℝ) ^ 2 := div_nonneg (by linarith) (by positivity)
  have hterm : ∀ p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _),
      box4G n p.1 p.2 ^ 2 ≤ (4 * C / (d : ℝ) ^ 2) ^ 2 := by
    intro p hp
    obtain ⟨hz, ht⟩ := Finset.mem_product.1 hp
    rw [Finset.mem_singleton] at ht
    have hzd : supDist u.1 p.1.1 = ρ - 1 := (Finset.mem_filter.1 hz).2
    have htri := supDist_le_add u.1 p.1.1 t.1
    have h := box4G_le_of_far (n := n) hC hIR (a := p.1) (b := t) hd0 (by omega)
    rw [ht]
    exact pow_le_pow_left₀ (box4G_nonneg _ _ _) h 2
  have hρ1 : 1 ≤ ρ - 1 := by omega
  have hcard := card_box4Sphere_le n u hρ1
  have hcr : (((ρ - 1 : ℕ) : ℝ)) ^ 3 ≤ (ρ : ℝ) ^ 3 := by
    have : ((ρ - 1 : ℕ) : ℝ) ≤ ρ := by exact_mod_cast Nat.sub_le ρ 1
    exact pow_le_pow_left₀ (by positivity) this 3
  calc ∑ p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _), box4G n p.1 p.2 ^ 2
      ≤ ∑ _p ∈ box4Sphere n u (ρ - 1) ×ˢ ({t} : Finset _), (4 * C / (d : ℝ) ^ 2) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (box4Sphere n u (ρ - 1)).card * (4 * C / (d : ℝ) ^ 2) ^ 2 := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_product, Finset.card_singleton]
        push_cast; ring
    _ ≤ (216 * (ρ : ℝ) ^ 3) * (4 * C / (d : ℝ) ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right (hcard.trans (by linarith)) (by positivity)
    _ = 3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (d : ℝ) ^ 4 := by
        have : (0 : ℝ) < d := by exact_mod_cast hd0
        field_simp; ring

end CrossSize

/-! ## K. The fixed-box defect bound -/

section FixedBox

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- `t` sees `B(u, W)` as flat to relative precision `s`. -/
def HarnFlat (s : ℝ) (u t : Site 4) (W : ℕ) : Prop :=
  ∀ y : Site 4, supDist u y ≤ W → |Gc (y - t) - Gc (u - t)| ≤ s * Gc (u - t)

lemma HarnFlat.lower {s : ℝ} {u t : Site 4} {W : ℕ} (h : HarnFlat s u t W) {y : Site 4}
    (hy : supDist u y ≤ W) : (1 - s) * Gc (t - u) ≤ Gc (t - y) := by
  have := (abs_le.1 (h y hy)).1
  rw [Gc_sub_comm t u, Gc_sub_comm t y]
  linarith

lemma HarnFlat.mono {s : ℝ} {u t : Site 4} {W W' : ℕ} (h : HarnFlat s u t W) (hW : W' ≤ W) :
    HarnFlat s u t W' := fun y hy => h y (hy.trans hW)

/-- **Relative Harnack at a good-Harnack source:** `HarnFlat s u x W` when `W ≤ L`,
`W ≤ 2 L s`. -/
lemma harnFlat_of_goodHarnackPt {L W : ℕ} {s : ℝ} (hL : 2 ≤ L) (hWL : W ≤ L)
    (hs : (W : ℝ) ≤ 2 * L * s) {x u : Site 4} (h : GoodHarnackPt L x u) : HarnFlat s u x W := by
  intro y hy
  obtain ⟨hD, hG⟩ := h
  set D := supDist x u with hDdef
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin 4))
    Finset.univ_nonempty fun k => (u k - x k).natAbs
  have hzi : |(u - x) i| = (D : ℤ) := by
    rw [Pi.sub_apply, Int.abs_eq_natAbs, hDdef, supDist, hi]
  have hz : ∀ k, |(u - x) k| ≤ (D : ℤ) := fun k => by
    rw [Pi.sub_apply, Int.abs_eq_natAbs]
    exact_mod_cast bf_natAbs_sub_le_supDist x u k
  have hzz : ∀ k, |(y - x) k - (u - x) k| ≤ (W : ℤ) := fun k => by
    rw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_cancel_right, Int.abs_eq_natAbs]
    exact_mod_cast (bf_natAbs_sub_le_supDist u y k).trans hy
  have hH := gc_harnack (u - x) (y - x) i hzi hz hzz (by omega) (by omega)
  have hD0 : (0 : ℝ) < (D : ℝ) ^ 3 := by
    have : 0 < D := by omega
    positivity
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hg := ghC_pos
  have e : 32 * (W : ℝ) * ghC / (D : ℝ) ^ 3 = (W / (2 * L)) * (64 * ghC * L / (D : ℝ) ^ 3) := by
    field_simp; ring
  rw [e] at hH
  refine hH.trans ?_
  have hW0 : (0 : ℝ) ≤ W / (2 * L) := by positivity
  have hWs : (W : ℝ) / (2 * L) ≤ s := by rw [div_le_iff₀ (by positivity)]; linarith
  calc (W : ℝ) / (2 * L) * (64 * ghC * L / (D : ℝ) ^ 3) ≤ (W : ℝ) / (2 * L) * Gc (u - x) :=
        mul_le_mul_of_nonneg_left hG hW0
    _ ≤ s * Gc (u - x) := mul_le_mul_of_nonneg_right hWs (Gc_nonneg _)

/-- **Relative Harnack at a double-regular slab point.** -/
lemma harnFlat_of_DRHarn {CH s : ℝ} {K W : ℕ} (hH : DRHarn CH K) {u v : Site 4}
    (hv : v ∈ slabPts u K) (hW : 2 * W ≤ 4 ^ K) (hs : CH * W ≤ s * (4 : ℝ) ^ K) :
    HarnFlat s u v W := by
  intro y hy
  have hd := slabPts_supDist hv
  have hsym : supDist v u = supDist u v := supDist_comm_k2 _ _
  have h := hH v u y W (by rw [hsym]; exact hd.1) (by rw [hsym]; exact hd.2) hy
    (by rw [hsym]; omega)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Gc_nonneg _))
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact hs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] in
lemma sprob_true {β : ℝ} (J : Sym2 V → ℝ) (A : Finset V) (hA : 0 < currentSum G β J A) :
    sprob G β J A (fun _ => True) = 1 := by
  unfold sprob
  simp only [↓reduceIte, wInt_singleW_one]
  exact div_self hA.ne'

lemma ivInnerEdge_hPin {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) (ρ : ℕ) :
    ∀ e, ivInnerEdge n u ρ e → ∃ v ∈ e, v ∈ ballIn n u ρ := by
  intro e he
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b, mem_ballIn.2 (he a (Sym2.mem_mk_left a b))⟩

lemma ivOuterEdge_hPout {n : ℕ} (u : {v // v ∈ boxFinset 4 n}) (ρo : ℕ) :
    ∀ e, ivOuterEdge n u ρo e → ∃ v ∈ e, v ∈ ballOut n u ρo := by
  intro e he
  induction e using Sym2.ind with
  | h a b => exact ⟨a, Sym2.mem_mk_left a b, mem_ballOut.2 (he a (Sym2.mem_mk_left a b))⟩

/-- Common positivity facts on the slab family. -/
lemma slab_pos {n : ℕ} {u t w : {v // v ∈ boxFinset 4 n}} {K W : ℕ} {F : Finset (Site 4)}
    {s Cdg : ℝ} (hs1 : s < 1) (hB : DRBox Cdg K) (hw : w.1 ∈ slabPts u.1 K)
    (hWK : 2 * 4 ^ K ≤ W) (hFu : u.1 ∈ F) (hFt : t.1 ∈ F) (hFw : w.1 ∈ F)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ F → b.1 ∈ F →
      (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (hHt : HarnFlat s u.1 t.1 W) (hGt : 0 < Gc (u.1 - t.1)) :
    0 < box4G n u w ∧ 0 < box4G n w t ∧ 0 < box4G n t w ∧
      (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - w.1) := by
  have hs' : 0 < 1 - s := by linarith
  have hlow := hHt.lower (y := w.1) ((slabPts_supDist hw).2.trans hWK)
  have hGt' : 0 < Gc (t.1 - u.1) := by rw [Gc_sub_comm]; exact hGt
  have hGtw : 0 < Gc (t.1 - w.1) := lt_of_lt_of_le (mul_pos hs' hGt') hlow
  refine ⟨lt_of_lt_of_le (mul_pos hs' (Gc_slab_pos hB hw)) (hLB u w hFu hFw),
    lt_of_lt_of_le (mul_pos hs' hGtw) (hLB w t hFw hFt), ?_, hlow⟩
  refine lt_of_lt_of_le (mul_pos hs' ?_) (hLB t w hFt hFw)
  rw [Gc_sub_comm]; exact hGtw

open Classical in
/-- **Step 1 (fixed box, 0 Props).** Seen from any far, Harnack-flat point `t`, the inner event
law is the block average of the slab laws, up to `√(20 s + 4 C_dg / N) + 3 s`. -/
theorem step1_le {n N : ℕ} (hN : 0 < N) {u t : {v // v ∈ boxFinset 4 n}} {ρ W : ℕ}
    {Ks : ℕ → ℕ} {F : Finset (Site 4)} {s C CH Cdg : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8)
    (hC : 0 ≤ C) (hIR : Box4IR C) (hCH : 0 ≤ CH) (hCdg : 0 ≤ Cdg)
    (hK1 : ∀ m < N, 1 ≤ Ks m) (hH : ∀ m < N, DRHarn CH (Ks m)) (hB : ∀ m < N, DRBox Cdg (Ks m))
    (hgap : ∀ m < N, ∀ m' < N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m')
    (hbig : ∀ m < N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m)
    (hbox : ∀ m < N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n)
    (hFu : u.1 ∈ F) (hFt : t.1 ∈ F) (hFS : ∀ m < N, slabPts u.1 (Ks m) ⊆ F)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ F → b.1 ∈ F →
      (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (hρ2 : 2 ≤ ρ) (hρK : ∀ m < N, 2 * ρ ≤ 4 ^ Ks m) (hWK : ∀ m < N, 2 * 4 ^ Ks m ≤ W)
    (hWρ : ρ ≤ W) (hd : ∀ m < N, 4 * 4 ^ Ks m ≤ supDist u.1 t.1)
    (hdρ : 2 * ρ ≤ supDist u.1 t.1)
    (hHt : HarnFlat s u.1 t.1 W) (hGt : 0 < Gc (u.1 - t.1))
    (herr : ∀ m < N, 32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks m) / (supDist u.1 t.1 : ℝ) ^ 4 +
      3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (supDist u.1 t.1 : ℝ) ^ 4 +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks m) ^ 2 ≤ 3 * s)
    (EA : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) → Prop) :
    |sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u t)
        (fun m => EA (restrictCur _ (ivInnerEdge n u ρ) m)) -
      ∑ i ∈ (Finset.range N).sigma (fun m => slabSub n u.1 (Ks m)),
        blockW N (fun m => slabSub n u.1 (Ks m)) i *
          sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u i.2)
            (fun m => EA (restrictCur _ (ivInnerEdge n u ρ) m))| ≤
      Real.sqrt (20 * s + 4 * Cdg / N) + 3 * s := by
  set GB := graphS 4 (boxFinset 4 n)
  set S : ℕ → Finset {v // v ∈ boxFinset 4 n} := fun m => slabSub n u.1 (Ks m)
  set I := (Finset.range N).sigma S
  set l := blockW N S
  have hs1 : s < 1 := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hmem : ∀ i ∈ I, i.1 < N ∧ i.2.1 ∈ slabPts u.1 (Ks i.1) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hi
    exact ⟨Finset.mem_range.1 h1, mem_slabSub.1 h2⟩
  have hpos : ∀ i ∈ I, 0 < box4G n u i.2 ∧ 0 < box4G n i.2 t ∧ 0 < box4G n t i.2 ∧
      (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - i.2.1) := fun i hi =>
    slab_pos hs1 (hB _ (hmem i hi).1) (hmem i hi).2 (hWK _ (hmem i hi).1) hFu hFt
      (hFS _ (hmem i hi).1 (hmem i hi).2) hLB hHt hGt
  have hGt' : 0 < Gc (t.1 - u.1) := by rw [Gc_sub_comm]; exact hGt
  have hut : 0 < box4G n u t := lt_of_lt_of_le (mul_pos hs' hGt') (hLB u t hFu hFt)
  have hcard : ∀ m < N, (S m).card = 4 ^ (4 * Ks m) := fun m hm => card_slabSub (hbox m hm)
  have hSne : ∀ m < N, (S m).Nonempty := fun m hm =>
    Finset.card_pos.1 (by rw [hcard m hm]; positivity)
  have hl1 : ∑ i ∈ I, l i = 1 := sum_blockW hN hSne
  have hl0 : ∀ i ∈ I, 0 ≤ l i := fun i _ => blockW_nonneg N S i
  have hfm := finite_mix GB betaC_four_pos.le cross_hJ (ivInnerEdge n u ρ) (fun _ => False)
    (ballIn n u ρ) {t} (ivInnerEdge_hPin u ρ) (fun _ h => h.elim)
    (mem_ballIn.2 (by rw [supDist_self_zero]; omega)) (Finset.mem_singleton_self t) I
    (fun i => i.2) l hl0 hl1 hut (fun i hi => ⟨(hpos i hi).1, (hpos i hi).2.1⟩) EA (fun _ => True)
  have hT : ∀ i ∈ I, l i * (sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
      (fun m => EA (restrictCur GB (ivInnerEdge n u ρ) m)) *
      sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 t)
        (fun m => True)) = l i * sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
      (fun m => EA (restrictCur GB (ivInnerEdge n u ρ) m)) := by
    intro i hi
    rw [sprob_true GB _ _ (currentSum_pairSrc_pos4 (hpos i hi).2.1), mul_one]
  have hA : (fun m => EA (restrictCur GB (ivInnerEdge n u ρ) m) ∧
      (fun _ => True) (restrictCur GB (fun _ => False) m)) =
      fun m => EA (restrictCur GB (ivInnerEdge n u ρ) m) := by
    funext m; simp
  rw [Finset.sum_congr rfl hT, hA] at hfm
  refine hfm.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
  · exact mixEta_slabs_le hN hs0 hs8 hC hIR hCH hCdg hK1 hH hB hgap hbig hbox hFu hFt hFS hLB
      hGt' (fun m hm w hw => (hHt.lower ((slabPts_supDist hw).2.trans (hWK m hm))))
  · have herr_i : ∀ i ∈ I, sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
          (MixCross GB (ballIn n u ρ) {t}) +
        sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 t)
          (MixCross GB {t} (ballIn n u ρ)) ≤ 3 * s := by
      intro i hi
      obtain ⟨hm, hw⟩ := hmem i hi
      obtain ⟨huw, -, htw, -⟩ := hpos i hi
      have hFw := hFS _ hm hw
      have c45 := (sprob_cross_pt_near_le u i.2 t (by omega) (by omega) huw).trans
        (add_le_add (near_pt_term_le hC hIR (by linarith) (hB _ hm) hw (hd _ hm)
          (hLB u i.2 hFu hFw)) (sum_sq_sphere_pt_le hC hIR hρ2 hdρ))
      have c6 := (sprob_cross_pt_far_le u i.2 t (by omega) htw).trans
        (sum_far_inCluster_le hC hIR hs0 hs8 hρ2 hw (hρK _ hm) hWρ (hWK _ hm) hHt hGt
          (hLB t i.2 hFt hFw))
      linarith [herr _ hm]
    calc ∑ i ∈ I, l i * (sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
          (MixCross GB (ballIn n u ρ) {t}) +
        sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 t)
          (MixCross GB {t} (ballIn n u ρ)))
        ≤ ∑ i ∈ I, l i * (3 * s) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (herr_i i hi) (hl0 i hi)
      _ = 3 * s := by rw [← Finset.sum_mul, hl1, one_mul]

open Classical in
/-- **Step 2 (fixed box, 0 Props).** The joint law of the inner and outer events under `xu` is
the slab average of the product laws, up to `√(20 s + 4 C_dg / N) + 4 s`. -/
theorem step2_le {n N : ℕ} (hN : 0 < N) {u t : {v // v ∈ boxFinset 4 n}} {ρ ρo W : ℕ}
    {Ks : ℕ → ℕ} {F : Finset (Site 4)} {s C CH Cdg : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8)
    (hC : 0 ≤ C) (hIR : Box4IR C) (hCH : 0 ≤ CH) (hCdg : 0 ≤ Cdg)
    (hK1 : ∀ m < N, 1 ≤ Ks m) (hH : ∀ m < N, DRHarn CH (Ks m)) (hB : ∀ m < N, DRBox Cdg (Ks m))
    (hgap : ∀ m < N, ∀ m' < N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m')
    (hbig : ∀ m < N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m)
    (hbox : ∀ m < N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n)
    (hFu : u.1 ∈ F) (hFt : t.1 ∈ F) (hFS : ∀ m < N, slabPts u.1 (Ks m) ⊆ F)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ F → b.1 ∈ F →
      (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (hρ2 : 2 ≤ ρ) (hρo : 2 * ρ ≤ ρo) (hρK : ∀ m < N, 2 * ρ ≤ 4 ^ Ks m)
    (hKo : ∀ m < N, 4 * 4 ^ Ks m ≤ ρo) (hWK : ∀ m < N, 2 * 4 ^ Ks m ≤ W)
    (hWρ : ρ ≤ W) (hto : ρo ≤ supDist u.1 t.1)
    (hHt : HarnFlat s u.1 t.1 W) (hGt : 0 < Gc (u.1 - t.1))
    (herr : ∀ m < N, 6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks m) / ρo +
      2 * (746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo) +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks m) ^ 2 ≤ 4 * s)
    (EA EB : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) → Prop) :
    |sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u t)
        (fun m => EA (restrictCur _ (ivInnerEdge n u ρ) m) ∧
          EB (restrictCur _ (ivOuterEdge n u ρo) m)) -
      ∑ i ∈ (Finset.range N).sigma (fun m => slabSub n u.1 (Ks m)),
        blockW N (fun m => slabSub n u.1 (Ks m)) i *
          (sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u i.2)
            (fun m => EA (restrictCur _ (ivInnerEdge n u ρ) m)) *
          sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
            (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc i.2 t)
            (fun m => EB (restrictCur _ (ivOuterEdge n u ρo) m)))| ≤
      Real.sqrt (20 * s + 4 * Cdg / N) + 4 * s := by
  set GB := graphS 4 (boxFinset 4 n)
  set S : ℕ → Finset {v // v ∈ boxFinset 4 n} := fun m => slabSub n u.1 (Ks m)
  set I := (Finset.range N).sigma S
  set l := blockW N S
  have hs1 : s < 1 := by linarith
  have hs' : 0 < 1 - s := by linarith
  have hmem : ∀ i ∈ I, i.1 < N ∧ i.2.1 ∈ slabPts u.1 (Ks i.1) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hi
    exact ⟨Finset.mem_range.1 h1, mem_slabSub.1 h2⟩
  have hpos : ∀ i ∈ I, 0 < box4G n u i.2 ∧ 0 < box4G n i.2 t ∧ 0 < box4G n t i.2 ∧
      (1 - s) * Gc (t.1 - u.1) ≤ Gc (t.1 - i.2.1) := fun i hi =>
    slab_pos hs1 (hB _ (hmem i hi).1) (hmem i hi).2 (hWK _ (hmem i hi).1) hFu hFt
      (hFS _ (hmem i hi).1 (hmem i hi).2) hLB hHt hGt
  have hGt' : 0 < Gc (t.1 - u.1) := by rw [Gc_sub_comm]; exact hGt
  have hut : 0 < box4G n u t := lt_of_lt_of_le (mul_pos hs' hGt') (hLB u t hFu hFt)
  have hcard : ∀ m < N, (S m).card = 4 ^ (4 * Ks m) := fun m hm => card_slabSub (hbox m hm)
  have hSne : ∀ m < N, (S m).Nonempty := fun m hm =>
    Finset.card_pos.1 (by rw [hcard m hm]; positivity)
  have hl1 : ∑ i ∈ I, l i = 1 := sum_blockW hN hSne
  have hl0 : ∀ i ∈ I, 0 ≤ l i := fun i _ => blockW_nonneg N S i
  have htF : t ∈ ballOut n u ρo := mem_ballOut.2 hto
  have hfm := finite_mix GB betaC_four_pos.le cross_hJ (ivInnerEdge n u ρ) (ivOuterEdge n u ρo)
    (ballIn n u ρ) (ballOut n u ρo) (ivInnerEdge_hPin u ρ) (ivOuterEdge_hPout u ρo)
    (mem_ballIn.2 (by rw [supDist_self_zero]; omega)) htF I
    (fun i => i.2) l hl0 hl1 hut (fun i hi => ⟨(hpos i hi).1, (hpos i hi).2.1⟩) EA EB
  refine hfm.trans (add_le_add (Real.sqrt_le_sqrt ?_) ?_)
  · exact mixEta_slabs_le hN hs0 hs8 hC hIR hCH hCdg hK1 hH hB hgap hbig hbox hFu hFt hFS hLB
      hGt' (fun m hm w hw => (hHt.lower ((slabPts_supDist hw).2.trans (hWK m hm))))
  · have herr_i : ∀ i ∈ I, sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
          (MixCross GB (ballIn n u ρ) (ballOut n u ρo)) +
        sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 t)
          (MixCross GB (ballOut n u ρo) (ballIn n u ρ)) ≤ 4 * s := by
      intro i hi
      obtain ⟨hm, hw⟩ := hmem i hi
      obtain ⟨huw, -, htw, -⟩ := hpos i hi
      have hFw := hFS _ hm hw
      have c12 := (sprob_cross_near_le u i.2 (by omega) (by omega) huw).trans
        (add_le_add (sum_near_inCluster_le hC hIR (by linarith) (hB _ hm) hw (hKo _ hm)
          (hLB u i.2 hFu hFw)) (sum_sq_spheres_le hC hIR hρ2 hρo))
      have c32 := (sprob_cross_far_le u i.2 t (by omega) (by omega) (by omega) htw).trans
        (add_le_add (sum_far_inCluster_le hC hIR hs0 hs8 hρ2 hw (hρK _ hm) hWρ (hWK _ hm) hHt
          hGt (hLB t i.2 hFt hFw)) (sum_sq_spheres_le hC hIR hρ2 hρo))
      linarith [herr _ hm]
    calc ∑ i ∈ I, l i * (sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
          (MixCross GB (ballIn n u ρ) (ballOut n u ρo)) +
        sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 t)
          (MixCross GB (ballOut n u ρo) (ballIn n u ρ)))
        ≤ ∑ i ∈ I, l i * (4 * s) :=
          Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (herr_i i hi) (hl0 i hi)
      _ = 4 * s := by rw [← Finset.sum_mul, hl1, one_mul]

/-- **The final algebra.** From step 2 (for `A ∧ B` and for `B`), and `|a_i - P(A)| ≤ 2 e₁`:
`|P(A ∧ B) - P(A) P(B)| ≤ 2 e₂ + 2 e₁`. -/
lemma mix_algebra {ι : Type*} (I : Finset ι) (l a b : ι → ℝ) {PAB PA PB e1 e2 : ℝ}
    (hl0 : ∀ i ∈ I, 0 ≤ l i) (hl1 : ∑ i ∈ I, l i = 1) (hb0 : ∀ i ∈ I, 0 ≤ b i)
    (hb1 : ∀ i ∈ I, b i ≤ 1) (hPA0 : 0 ≤ PA) (hPA1 : PA ≤ 1)
    (h2 : |PAB - ∑ i ∈ I, l i * (a i * b i)| ≤ e2) (h2' : |PB - ∑ i ∈ I, l i * b i| ≤ e2)
    (h1 : ∀ i ∈ I, |a i - PA| ≤ 2 * e1) :
    |PAB - PA * PB| ≤ 2 * e2 + 2 * e1 := by
  have e : PAB - PA * PB = (PAB - ∑ i ∈ I, l i * (a i * b i)) +
      ∑ i ∈ I, l i * ((a i - PA) * b i) + PA * (∑ i ∈ I, l i * b i - PB) := by
    have : ∑ i ∈ I, l i * ((a i - PA) * b i) =
        ∑ i ∈ I, l i * (a i * b i) - PA * ∑ i ∈ I, l i * b i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring
  have hmid : |∑ i ∈ I, l i * ((a i - PA) * b i)| ≤ 2 * e1 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ I, |l i * ((a i - PA) * b i)| ≤ ∑ i ∈ I, l i * (2 * e1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hl0 i hi), abs_of_nonneg (hb0 i hi)]
          refine mul_le_mul_of_nonneg_left ?_ (hl0 i hi)
          calc |a i - PA| * b i ≤ |a i - PA| * 1 :=
                mul_le_mul_of_nonneg_left (hb1 i hi) (abs_nonneg _)
            _ ≤ 2 * e1 := by rw [mul_one]; exact h1 i hi
      _ = 2 * e1 := by rw [← Finset.sum_mul, hl1, one_mul]
  have hlast : |PA * (∑ i ∈ I, l i * b i - PB)| ≤ e2 := by
    rw [abs_mul, abs_of_nonneg hPA0, abs_sub_comm]
    calc PA * |PB - ∑ i ∈ I, l i * b i| ≤ 1 * e2 :=
          mul_le_mul hPA1 h2' (abs_nonneg _) zero_le_one
      _ = e2 := one_mul _
  rw [e]
  have h2pos : 0 ≤ e2 := (abs_nonneg _).trans h2
  calc |(PAB - ∑ i ∈ I, l i * (a i * b i)) + ∑ i ∈ I, l i * ((a i - PA) * b i) +
        PA * (∑ i ∈ I, l i * b i - PB)|
      ≤ |PAB - ∑ i ∈ I, l i * (a i * b i)| + |∑ i ∈ I, l i * ((a i - PA) * b i)| +
          |PA * (∑ i ∈ I, l i * b i - PB)| := abs_add_three _ _ _
    _ ≤ e2 + 2 * e1 + e2 := add_le_add (add_le_add h2 hmid) hlast
    _ = 2 * e2 + 2 * e1 := by ring

open Classical in
/-- The defect in `sprob` form: `defect = Z (P(A ∧ B) - P(A) P(B))`. -/
lemma innerOuterDefect_eq_sprob {n : ℕ} (x u : {v // v ∈ boxFinset 4 n}) {α β' : Type*}
    (ι : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) → α)
    (o : (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ) → β') (A : Set α) (B : Set β')
    (hZ : 0 < currentSum (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u x)) :
    innerOuterDefect (ivSingleW n x u) ι o A B =
      wInt (ivSingleW n x u) (fun _ => 1) *
        (sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u x)
          (fun m => ι m ∈ A ∧ o m ∈ B) -
        sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u x) (fun m => ι m ∈ A) *
        sprob (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
          (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u x) (fun m => o m ∈ B)) := by
  have hw : ivSingleW n x u = singleW (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
      (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc u x) := by
    rw [pairSrc_comm]
  unfold innerOuterDefect sprob
  rw [hw, wInt_singleW_one]
  field_simp
  rw [sub_left_inj, mul_comm]
  congr 2
  funext m
  congr

lemma four_pow_mono_of_gap {N : ℕ} {Ks : ℕ → ℕ}
    (hgap : ∀ m < 2 * N, ∀ m' < 2 * N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m') {m m' : ℕ}
    (hm : m ≤ m') (hm' : m' < 2 * N) : 4 ^ Ks m ≤ 4 ^ Ks m' := by
  rcases hm.lt_or_eq with h | rfl
  · exact (Nat.le_self_pow (by norm_num) _).trans (hgap m (by omega) m' hm' h)
  · exact le_rfl

open Classical in
/-- **Fixed-box mixing defect (0 Props).** With `2N` double-regular slab scales (inner block
`m < N`, outer block `N ≤ m < 2N`), the single-current defect is at most
`(4 √(20 s + 4 C_dg / N) + 14 s) Z`. -/
theorem defect_fixed {n N : ℕ} (hN : 0 < N) {u x : {v // v ∈ boxFinset 4 n}} {ρ ρo W W1 : ℕ}
    {Ks : ℕ → ℕ} {F : Finset (Site 4)} {s C CH Cdg : ℝ} (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8)
    (hC : 0 ≤ C) (hIR : Box4IR C) (hCH : 0 ≤ CH) (hCdg : 0 ≤ Cdg)
    (hK1 : ∀ m < 2 * N, 1 ≤ Ks m) (hH : ∀ m < 2 * N, DRHarn CH (Ks m))
    (hB : ∀ m < 2 * N, DRBox Cdg (Ks m))
    (hgap : ∀ m < 2 * N, ∀ m' < 2 * N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m')
    (hbig : ∀ m < 2 * N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m)
    (hbox : ∀ m < 2 * N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n)
    (hFu : u.1 ∈ F) (hFx : x.1 ∈ F) (hFS : ∀ m < 2 * N, slabPts u.1 (Ks m) ⊆ F)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ F → b.1 ∈ F →
      (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (hρ2 : 2 ≤ ρ) (hρo : 2 * ρ ≤ ρo) (hρK : ∀ m < 2 * N, 2 * ρ ≤ 4 ^ Ks m)
    (hKo : ∀ m < 2 * N, 4 * 4 ^ Ks m ≤ ρo) (hWK : ∀ m < 2 * N, 2 * 4 ^ Ks m ≤ W)
    (hWρ : ρ ≤ W) (hW1K : ∀ m < N, 2 * 4 ^ Ks m ≤ W1) (hW1ρ : ρ ≤ W1) (hW1W : W1 ≤ W)
    (hxo : ρo ≤ supDist u.1 x.1)
    (hHx : HarnFlat s u.1 x.1 W) (hGx : 0 < Gc (u.1 - x.1))
    (hHv : ∀ m, N ≤ m → m < 2 * N → ∀ v ∈ slabPts u.1 (Ks m), HarnFlat s u.1 v W1)
    (herr1 : ∀ m < N, ∀ d : ℕ, 4 ^ Ks N ≤ d →
      32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks m) / (d : ℝ) ^ 4 +
      3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (d : ℝ) ^ 4 +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks m) ^ 2 ≤ 3 * s)
    (herr2 : ∀ m < N, 6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks (N + m)) / ρo +
      2 * (746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo) +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks (N + m)) ^ 2 ≤ 4 * s)
    (A B : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) :
    |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u ρ))
        (restrictCur _ (ivOuterEdge n u ρo)) A B| ≤
      (4 * Real.sqrt (20 * s + 4 * Cdg / N) + 14 * s) * wInt (ivSingleW n x u) (fun _ => 1) := by
  set GB := graphS 4 (boxFinset 4 n)
  have hs' : 0 < 1 - s := by linarith
  have hGx' : 0 < Gc (x.1 - u.1) := by rw [Gc_sub_comm]; exact hGx
  have hux : 0 < box4G n u x := lt_of_lt_of_le (mul_pos hs' hGx') (hLB u x hFu hFx)
  have hZ := currentSum_pairSrc_pos4 hux
  rw [innerOuterDefect_eq_sprob x u _ _ A B hZ, abs_mul,
    abs_of_nonneg (wInt_nonneg (singleW_nonneg GB betaC_four_pos.le cross_hJ _)
      fun _ => zero_le_one), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (wInt_nonneg (singleW_nonneg GB betaC_four_pos.le
    cross_hJ _) fun _ => zero_le_one)
  -- the outer block
  set Ko : ℕ → ℕ := fun m => Ks (N + m)
  have hoK1 : ∀ m < N, 1 ≤ Ko m := fun m hm => hK1 _ (by omega)
  have hoH : ∀ m < N, DRHarn CH (Ko m) := fun m hm => hH _ (by omega)
  have hoB : ∀ m < N, DRBox Cdg (Ko m) := fun m hm => hB _ (by omega)
  have hogap : ∀ m < N, ∀ m' < N, m < m' → (4 ^ Ko m) ^ 8 ≤ 4 ^ Ko m' :=
    fun m hm m' hm' h => hgap _ (by omega) _ (by omega) (by omega)
  have hobig : ∀ m < N, 2 * CH ≤ s * (4 : ℝ) ^ Ko m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ko m :=
    fun m hm => hbig _ (by omega)
  have hobox : ∀ m < N, ∀ w ∈ slabPts u.1 (Ko m), w ∈ boxFinset 4 n :=
    fun m hm => hbox _ (by omega)
  have hoFS : ∀ m < N, slabPts u.1 (Ko m) ⊆ F := fun m hm => hFS _ (by omega)
  have hoρK : ∀ m < N, 2 * ρ ≤ 4 ^ Ko m := fun m hm => hρK _ (by omega)
  have hoKo : ∀ m < N, 4 * 4 ^ Ko m ≤ ρo := fun m hm => hKo _ (by omega)
  have hoWK : ∀ m < N, 2 * 4 ^ Ko m ≤ W := fun m hm => hWK _ (by omega)
  -- the inner block
  have hiK1 : ∀ m < N, 1 ≤ Ks m := fun m hm => hK1 _ (by omega)
  have hiH : ∀ m < N, DRHarn CH (Ks m) := fun m hm => hH _ (by omega)
  have hiB : ∀ m < N, DRBox Cdg (Ks m) := fun m hm => hB _ (by omega)
  have higap : ∀ m < N, ∀ m' < N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m' :=
    fun m hm m' hm' h => hgap _ (by omega) _ (by omega) h
  have hibig : ∀ m < N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m :=
    fun m hm => hbig _ (by omega)
  have hibox : ∀ m < N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n :=
    fun m hm => hbox _ (by omega)
  have hiFS : ∀ m < N, slabPts u.1 (Ks m) ⊆ F := fun m hm => hFS _ (by omega)
  have hiρK : ∀ m < N, 2 * ρ ≤ 4 ^ Ks m := fun m hm => hρK _ (by omega)
  have hXN : ∀ m < N, 4 * 4 ^ Ks m ≤ 4 ^ Ks N := fun m hm =>
    (four_mul_le_of_gap (hK1 m (by omega)) (hgap m (by omega) N (by omega) hm)).1
  -- step 2 (A ∧ B) and (True ∧ B)
  set e2 := Real.sqrt (20 * s + 4 * Cdg / N) + 4 * s
  set e1 := Real.sqrt (20 * s + 4 * Cdg / N) + 3 * s
  have S2 := step2_le hN (Ks := Ko) (t := x) hs0 hs8 hC hIR hCH hCdg hoK1 hoH hoB hogap hobig
    hobox hFu hFx hoFS hLB hρ2 hρo hoρK hoKo hoWK hWρ hxo hHx hGx herr2
    (fun c => c ∈ A) (fun c => c ∈ B)
  have S2B := step2_le hN (Ks := Ko) (t := x) hs0 hs8 hC hIR hCH hCdg hoK1 hoH hoB hogap hobig
    hobox hFu hFx hoFS hLB hρ2 hρo hoρK hoKo hoWK hWρ hxo hHx hGx herr2
    (fun _ => True) (fun c => c ∈ B)
  set Io := (Finset.range N).sigma (fun m => slabSub n u.1 (Ko m))
  set lo := blockW N (fun m => slabSub n u.1 (Ko m))
  have hmemo : ∀ i ∈ Io, N + i.1 < 2 * N ∧ i.2.1 ∈ slabPts u.1 (Ks (N + i.1)) := by
    intro i hi
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.1 hi
    exact ⟨by have := Finset.mem_range.1 h1; omega, mem_slabSub.1 h2⟩
  have hTo : ∀ i ∈ Io, sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
      (fun m => (fun _ => True) (restrictCur GB (ivInnerEdge n u ρ) m)) = 1 := by
    intro i hi
    obtain ⟨hm, hw⟩ := hmemo i hi
    have := (slab_pos (t := x) (by linarith) (hB _ hm) hw (hWK _ hm) hFu hFx (hFS _ hm hw)
      hLB hHx hGx).1
    exact sprob_true GB _ _ (currentSum_pairSrc_pos4 this)
  have hBtrue : (fun m => (fun _ => True) (restrictCur GB (ivInnerEdge n u ρ) m) ∧
      (fun c => c ∈ B) (restrictCur GB (ivOuterEdge n u ρo) m)) =
      fun m => restrictCur GB (ivOuterEdge n u ρo) m ∈ B := by
    funext m; simp
  rw [hBtrue, Finset.sum_congr rfl fun i hi => by rw [hTo i hi, one_mul]] at S2B
  -- step 1 at `x` and at every outer slab point
  have hFS1 : ∀ m < N, slabPts u.1 (Ks m) ⊆ F := hiFS
  have S1 : ∀ t : {v // v ∈ boxFinset 4 n}, t.1 ∈ F → 4 ^ Ks N ≤ supDist u.1 t.1 →
      HarnFlat s u.1 t.1 W1 → 0 < Gc (u.1 - t.1) →
      |sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u t)
          (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A) -
        ∑ i ∈ (Finset.range N).sigma (fun m => slabSub n u.1 (Ks m)),
          blockW N (fun m => slabSub n u.1 (Ks m)) i *
            sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
              (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A)| ≤ e1 := by
    intro t hFt hdt hHt hGt
    have hρN : 2 * ρ ≤ 4 ^ Ks N := hρK N (by omega)
    exact step1_le hN (Ks := Ks) hs0 hs8 hC hIR hCH hCdg hiK1 hiH hiB higap hibig hibox hFu hFt
      hFS1 hLB hρ2 hiρK hW1K hW1ρ (fun m hm => (hXN m hm).trans hdt) (hρN.trans hdt) hHt hGt
      (fun m hm => herr1 m hm _ hdt) (fun c => c ∈ A)
  have hxN : 4 ^ Ks N ≤ supDist u.1 x.1 := by
    have := hKo N (by omega); omega
  have S1x := S1 x hFx hxN (hHx.mono hW1W) hGx
  have h1 : ∀ i ∈ Io, |sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
        (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A) -
      sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u x)
        (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A)| ≤ 2 * e1 := by
    intro i hi
    obtain ⟨hm, hw⟩ := hmemo i hi
    have hdv : 4 ^ Ks N ≤ supDist u.1 i.2.1 :=
      (four_pow_mono_of_gap hgap (by omega) hm).trans (slabPts_supDist hw).1
    have hGv : 0 < Gc (u.1 - i.2.1) := by rw [Gc_sub_comm]; exact Gc_slab_pos (hB _ hm) hw
    have S1v := S1 i.2 (hFS _ hm hw) hdv (hHv _ (by omega) hm _ hw) hGv
    have := abs_sub_le (sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
        (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A))
      (∑ i ∈ (Finset.range N).sigma (fun m => slabSub n u.1 (Ks m)),
          blockW N (fun m => slabSub n u.1 (Ks m)) i *
            sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
              (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A))
      (sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u x)
        (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A))
    have S1x' := S1x
    rw [abs_sub_comm] at S1x'
    linarith
  have hcardo : ∀ m < N, (slabSub n u.1 (Ko m)).card = 4 ^ (4 * Ko m) :=
    fun m hm => card_slabSub (hobox m hm)
  have hSne : ∀ m < N, (slabSub n u.1 (Ko m)).Nonempty := fun m hm =>
    Finset.card_pos.1 (by rw [hcardo m hm]; positivity)
  have hfin := mix_algebra Io lo
    (fun i => sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc u i.2)
      (fun m => restrictCur GB (ivInnerEdge n u ρ) m ∈ A))
    (fun i => sprob GB (Ising.betaC 4) (unitEdgeCoupling GB) (pairSrc i.2 x)
      (fun m => restrictCur GB (ivOuterEdge n u ρo) m ∈ B))
    (fun i _ => blockW_nonneg N _ i) (sum_blockW hN hSne)
    (fun i _ => sprob_nonneg GB betaC_four_pos.le cross_hJ _ _)
    (fun i _ => sprob_le_one GB betaC_four_pos.le cross_hJ _ _)
    (sprob_nonneg GB betaC_four_pos.le cross_hJ _ _)
    (sprob_le_one GB betaC_four_pos.le cross_hJ _ _) S2 S2B h1
  have e : 2 * e2 + 2 * e1 = 4 * Real.sqrt (20 * s + 4 * Cdg / N) + 14 * s := by ring
  rw [← e]
  exact hfin

end FixedBox

/-! ## L. Tower 2: the headline -/

section Headline

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **Finite-volume transfer on a fixed box (0 Props):** for `s > 0`, eventually in `n`,
`(1 - s) G(b - a) ≤ G_n(a, b)` for all `a, b ∈ B_M`. -/
lemma eventually_box4G_ge {s : ℝ} (hs : 0 < s) (M : ℕ) :
    ∀ᶠ n in atTop, ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ boxFinset 4 M →
      b.1 ∈ boxFinset 4 M → (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b := by
  have h : ∀ p ∈ boxFinset 4 M ×ˢ boxFinset 4 M, ∀ᶠ n in atTop,
      ∀ (ha' : p.1 ∈ boxFinset 4 n) (hb' : p.2 ∈ boxFinset 4 n),
        (1 - s) * freePhysTwoPoint 4 (Ising.betaC 4) (p.2 - p.1) ≤
          freeCorr 4 (Ising.betaC 4) (boxFinset 4 n) ⟨p.1, ha'⟩ ⟨p.2, hb'⟩ := fun p hp =>
    freeCorr_box_ge_of_mem betaC_four_pos.le (by linarith) M (Finset.mem_product.1 hp).1
      (Finset.mem_product.1 hp).2
  filter_upwards [(Filter.eventually_all_finset _).2 h] with n hn a b ha hb
  have := hn (a.1, b.1) (Finset.mem_product.2 ⟨ha, hb⟩) a.2 b.2
  change _ ≤ twoPt (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
    (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) a b
  rw [twoPt_graphS_unitEdge_eq_freeCorr]
  exact this

lemma t2Rhi_ge {R j : ℕ} (hj : j ∈ t2T R) : 4 ^ (t2J R / 2) ≤ t2Rhi j ∧ 16 ≤ t2Rhi j := by
  have h1 : j + 2 ≤ t2H (t2A j) j := t2ME_ge j 0
  have h2 := t2T_ge hj
  unfold t2Rhi
  constructor
  · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  · calc 16 = 4 ^ 2 := by norm_num
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma four_mul_le_pow8 {a : ℕ} (ha : 2 ≤ a) : 4 * a ≤ a ^ 8 := by
  have h3 : a ^ 3 ≤ a ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have : 4 * a ≤ a ^ 3 := by
    have : a ^ 3 = a * a * a := by ring
    rw [this]; nlinarith
  omega

lemma real_cube_div_le {c ρ Y : ℝ} (hc : 0 ≤ c) (hρ : 1 ≤ ρ) (hY : ρ ^ 4 ≤ Y) :
    c * ρ ^ 3 / Y ≤ c / ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [div_le_div_iff₀ hY0 hρ0]
  have : c * ρ ^ 3 * ρ = c * ρ ^ 4 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hY hc

lemma real_quart_div_le {c X Y : ℝ} (hc : 0 ≤ c) (hX : 1 ≤ X) (hY : X ^ 5 ≤ Y) :
    c * X ^ 4 / Y ≤ c / X := by
  have hX0 : 0 < X := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY
  rw [div_le_div_iff₀ hY0 hX0]
  have : c * X ^ 4 * X = c * X ^ 5 := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hY hc

lemma small_div {c s X : ℝ} (hX : 0 < X) (h : c ≤ s * X) : c / X ≤ s := by
  rw [div_le_iff₀ hX]; exact h

open Classical in
/-- **The defect at one tower-2 scale (0 Props).** Given the tower-2 packing at `R`, the box
infrared bound, the double-regular outputs, a constant `C_b` dominating the error constants with
`C_b ≤ s ρ_j`, and the finite-volume transfer on `B_{R³+2R}`, the single-current defect is at
most `(4 √(20 s + 4 C_dg / N(R)) + 14 s) Z`. -/
theorem defect_t2 {R j n : ℕ} {s C CH Cdg Cb : ℝ} (hj : j ∈ t2T R) (hN : 0 < t2DRN R)
    (hpack : ∀ i, 1 ≤ i → i ≤ j → DoubleRegular4 (t2DR j i) ∧ t2Rhi j ^ 8 ≤ 4 ^ t2DR j i ∧
      (4 ^ t2DR j i) ^ 8 ≤ t2Out j ∧ (4 ^ t2DR j i) ^ 8 ≤ adL R)
    (hgap' : ∀ i i', 1 ≤ i → i + 2 ≤ i' → i' ≤ j → (4 ^ t2DR j i) ^ 8 ≤ 4 ^ t2DR j i')
    (hs0 : 0 ≤ s) (hs8 : s ≤ 1 / 8) (hC : 0 ≤ C) (hIR : Box4IR C) (hCH : 0 ≤ CH)
    (hCdg : 0 ≤ Cdg) (hHall : ∀ K, DoubleRegular4 K → DRHarn CH K)
    (hBall : ∀ K, DoubleRegular4 K → DRBox Cdg K)
    (hCb : 1 ≤ Cb ∧ 2 * CH ≤ Cb ∧ 4 * C * Cdg ≤ Cb ∧ 6912 * C ^ 2 * Cdg ≤ Cb ∧
      2 * (746496 * C ^ 2) ≤ Cb ∧ 1728 * C ≤ Cb ∧ 32 * C ^ 2 * Cdg ≤ Cb ∧ 3456 * C ^ 2 ≤ Cb)
    (hsρ : Cb ≤ s * (t2Rhi j : ℝ)) (hn : R ^ 3 + 2 * R ≤ n)
    (hLB : ∀ a b : {v // v ∈ boxFinset 4 n}, a.1 ∈ boxFinset 4 (R ^ 3 + 2 * R) →
      b.1 ∈ boxFinset 4 (R ^ 3 + 2 * R) → (1 - s) * Gc (b.1 - a.1) ≤ box4G n a b)
    (u x : {v // v ∈ boxFinset 4 n}) (hx : x.1 ∈ boxFinset 4 (2 * R))
    (hgood : t2Good1 R x.1 u.1) (A B : Set (↥(graphS 4 (boxFinset 4 n)).edgeFinset → ℕ)) :
    |innerOuterDefect (ivSingleW n x u) (restrictCur _ (ivInnerEdge n u (t2Rhi j)))
        (restrictCur _ (ivOuterEdge n u (t2Out j))) A B| ≤
      (4 * Real.sqrt (20 * s + 4 * Cdg / (t2DRN R : ℝ)) + 14 * s) *
        wInt (ivSingleW n x u) (fun _ => 1) := by
  obtain ⟨hCb1, hCb2, hCb3, hCb4, hCb5, hCb6, hCb7, hCb8⟩ := hCb
  set N := t2DRN R with hNdef
  set Ks : ℕ → ℕ := fun m => t2DR j (2 * m + 1) with hKsdef
  set ρ := t2Rhi j
  set ρo := t2Out j
  set L := adL R
  obtain ⟨hgL, hu⟩ := hgood
  have hP : ∀ m < 2 * N, DoubleRegular4 (Ks m) ∧ ρ ^ 8 ≤ 4 ^ Ks m ∧ (4 ^ Ks m) ^ 8 ≤ ρo ∧
      (4 ^ Ks m) ^ 8 ≤ L := fun m hm =>
    hpack _ (t2DR_index_le hj hm).1 (t2DR_index_le hj hm).2
  have hgap : ∀ m < 2 * N, ∀ m' < 2 * N, m < m' → (4 ^ Ks m) ^ 8 ≤ 4 ^ Ks m' :=
    fun m hm m' hm' h => hgap' _ _ (by omega) (by omega) (t2DR_index_le hj hm').2
  have hK1 : ∀ m < 2 * N, 1 ≤ Ks m := fun m hm => by have := (hP m hm).1.1; omega
  have hρ16 := (t2Rhi_ge hj).2
  have hX4 : ∀ m < 2 * N, 4 ≤ 4 ^ Ks m := fun m hm =>
    (pow_one 4).symm.le.trans (Nat.pow_le_pow_right (by norm_num) (hK1 m hm))
  have hρρ8 : 4 * ρ ≤ ρ ^ 8 := four_mul_le_pow8 (by omega)
  have hρK : ∀ m < 2 * N, 2 * ρ ≤ 4 ^ Ks m := fun m hm => by
    have := (hP m hm).2.1; omega
  have hρleX : ∀ m < 2 * N, ρ ≤ 4 ^ Ks m := fun m hm => by have := hρK m hm; omega
  have hX8 : ∀ m < 2 * N, 4 * 4 ^ Ks m ≤ (4 ^ Ks m) ^ 8 := fun m hm =>
    four_mul_le_pow8 (by have := hX4 m hm; omega)
  have hKo : ∀ m < 2 * N, 4 * 4 ^ Ks m ≤ ρo := fun m hm => (hX8 m hm).trans (hP m hm).2.2.1
  have hKL : ∀ m < 2 * N, 4 * 4 ^ Ks m ≤ L := fun m hm => (hX8 m hm).trans (hP m hm).2.2.2
  have hρo : 2 * ρ ≤ ρo := by
    have := hρK 0 (by omega); have := hKo 0 (by omega); omega
  have hLR : L ≤ R := adL_le R
  have hR3 : ∀ m < 2 * N, R ^ 3 + 2 * 4 ^ Ks m ≤ R ^ 3 + 2 * R := fun m hm => by
    have := hKL m hm; omega
  have hbox : ∀ m < 2 * N, ∀ w ∈ slabPts u.1 (Ks m), w ∈ boxFinset 4 n := fun m hm w hw =>
    slabPts_mem_box hu ((hR3 m hm).trans hn) hw
  have hFS : ∀ m < 2 * N, slabPts u.1 (Ks m) ⊆ boxFinset 4 (R ^ 3 + 2 * R) := fun m hm w hw =>
    slabPts_mem_box hu (hR3 m hm) hw
  have hFu : u.1 ∈ boxFinset 4 (R ^ 3 + 2 * R) :=
    tc2_mem_box_of_supDist hu (by rw [supDist_eq_zero_iff.2 rfl]; omega)
  have hFx : x.1 ∈ boxFinset 4 (R ^ 3 + 2 * R) := by
    have := tc2_mem_box_of_supDist hx (b := R ^ 3) (by rw [supDist_eq_zero_iff.2 rfl]; omega)
    rwa [add_comm] at this
  -- real facts
  have hρR : (16 : ℝ) ≤ ρ := by exact_mod_cast hρ16
  have hsX : ∀ m < 2 * N, Cb ≤ s * (4 : ℝ) ^ Ks m := fun m hm => by
    have : (ρ : ℝ) ≤ (4 : ℝ) ^ Ks m := by exact_mod_cast hρleX m hm
    nlinarith
  have hbig : ∀ m < 2 * N, 2 * CH ≤ s * (4 : ℝ) ^ Ks m ∧ 4 * C * Cdg ≤ s * (4 : ℝ) ^ Ks m :=
    fun m hm => ⟨hCb2.trans (hsX m hm), hCb3.trans (hsX m hm)⟩
  -- the windows of flatness
  set W := 2 * 4 ^ Ks (2 * N - 1)
  set W1 := 2 * 4 ^ Ks (N - 1)
  have hWK : ∀ m < 2 * N, 2 * 4 ^ Ks m ≤ W := fun m hm => by
    have := four_pow_mono_of_gap hgap (show m ≤ 2 * N - 1 by omega) (by omega); omega
  have hW1K : ∀ m < N, 2 * 4 ^ Ks m ≤ W1 := fun m hm => by
    have := four_pow_mono_of_gap hgap (show m ≤ N - 1 by omega) (by omega); omega
  have hW1W : W1 ≤ W := by
    have := four_pow_mono_of_gap hgap (show N - 1 ≤ 2 * N - 1 by omega) (by omega); omega
  have hWρ : ρ ≤ W := by have := hρK (2 * N - 1) (by omega); omega
  have hW1ρ : ρ ≤ W1 := by have := hρK (N - 1) (by omega); omega
  have hL2 : 2 ≤ L := by have := hKL 0 (by omega); have := hX4 0 (by omega); omega
  have hxo : ρo ≤ supDist u.1 x.1 := by
    have h1 := hgL.1
    have h2 := t2Out_le_adL hj
    rw [supDist_comm_k2]; omega
  have hHx : HarnFlat s u.1 x.1 W := by
    refine harnFlat_of_goodHarnackPt hL2 ?_ ?_ hgL
    · have := hKL (2 * N - 1) (by omega); omega
    · set X : ℝ := (4 : ℝ) ^ Ks (2 * N - 1)
      have hXX : X * X ≤ (L : ℝ) := by
        have h8 : (4 ^ Ks (2 * N - 1)) ^ 2 ≤ (4 ^ Ks (2 * N - 1)) ^ 8 :=
          Nat.pow_le_pow_right (by have := hX4 (2 * N - 1) (by omega); omega) (by norm_num)
        have := h8.trans (hP (2 * N - 1) (by omega)).2.2.2
        have : ((4 ^ Ks (2 * N - 1) * 4 ^ Ks (2 * N - 1) : ℕ) : ℝ) ≤ (L : ℝ) := by
          exact_mod_cast (by rw [← sq]; exact this)
        push_cast at this; exact this
      have hsx : 1 ≤ s * X := hCb1.trans (hsX (2 * N - 1) (by omega))
      have hX0 : 0 ≤ X := by positivity
      have : ((W : ℕ) : ℝ) = 2 * X := by
        change ((2 * 4 ^ Ks (2 * N - 1) : ℕ) : ℝ) = 2 * X
        push_cast; rfl
      rw [this]
      nlinarith
  have hGx : 0 < Gc (u.1 - x.1) := by
    refine lt_of_lt_of_le ?_ hgL.2
    have hD : 0 < supDist x.1 u.1 := by have := hgL.1; omega
    have hg := ghC_pos
    have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
    positivity
  have hHv : ∀ m, N ≤ m → m < 2 * N → ∀ v ∈ slabPts u.1 (Ks m), HarnFlat s u.1 v W1 := by
    intro m hm1 hm2 v hv
    have hg := four_mul_le_of_gap (hK1 (N - 1) (by omega))
      (hgap (N - 1) (by omega) N (by omega) (by omega))
    have hmono := four_pow_mono_of_gap hgap hm1 hm2
    refine harnFlat_of_DRHarn (hHall _ (hP m hm2).1) hv (by omega) ?_
    set X : ℝ := (4 : ℝ) ^ Ks (N - 1)
    have hXX : X * X ≤ (4 : ℝ) ^ Ks m := by
      have : ((4 ^ Ks (N - 1) * 4 ^ Ks (N - 1) : ℕ) : ℝ) ≤ ((4 ^ Ks m : ℕ) : ℝ) := by
        exact_mod_cast hg.2.trans hmono
      push_cast at this; exact this
    have hb := (hbig (N - 1) (by omega)).1
    have : ((W1 : ℕ) : ℝ) = 2 * X := by
      change ((2 * 4 ^ Ks (N - 1) : ℕ) : ℝ) = 2 * X
      push_cast; rfl
    rw [this]
    have hX0 : 0 ≤ X := by positivity
    nlinarith
  -- the error budgets
  have hpow4 : ∀ K : ℕ, (4 : ℝ) ^ (4 * K) = ((4 : ℝ) ^ K) ^ 4 := fun K => by
    rw [← pow_mul, mul_comm]
  have herr1 : ∀ m < N, ∀ d : ℕ, 4 ^ Ks N ≤ d →
      32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks m) / (d : ℝ) ^ 4 +
      3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (d : ℝ) ^ 4 +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks m) ^ 2 ≤ 3 * s := by
    intro m hm d hd
    set X : ℝ := (4 : ℝ) ^ Ks m
    have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
    have hgN := hgap m (by omega) N (by omega) hm
    have hXd8 : X ^ 8 ≤ (d : ℝ) := by
      have : (((4 ^ Ks m) ^ 8 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hgN.trans hd
      push_cast at this; exact this
    have hρX : (ρ : ℝ) ^ 8 ≤ X := by
      have : ((ρ ^ 8 : ℕ) : ℝ) ≤ ((4 ^ Ks m : ℕ) : ℝ) := by exact_mod_cast (hP m (by omega)).2.1
      push_cast at this; exact this
    have hρ1 : (1 : ℝ) ≤ ρ := by linarith
    have hρd : (ρ : ℝ) ≤ d := by
      have : (ρ : ℝ) ≤ X := le_trans (le_self_pow₀ hρ1 (by norm_num)) hρX
      exact this.trans (le_trans (le_self_pow₀ hX1 (by norm_num)) hXd8)
    have t1 : 32 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks m) / (d : ℝ) ^ 4 ≤ s := by
      rw [hpow4]
      refine (real_quart_div_le (by positivity) hX1 ?_).trans
        (small_div (by positivity) (hCb7.trans (hsX m (by omega))))
      calc X ^ 5 ≤ X ^ 32 := pow_le_pow_right₀ hX1 (by norm_num)
        _ = (X ^ 8) ^ 4 := by ring
        _ ≤ (d : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hXd8 4
    have t2 : 3456 * C ^ 2 * (ρ : ℝ) ^ 3 / (d : ℝ) ^ 4 ≤ s :=
      (real_cube_div_le (by positivity) hρ1 (pow_le_pow_left₀ (by positivity) hρd 4)).trans
        (small_div (by positivity) (hCb8.trans hsρ))
    have t3 : 1728 * C * (ρ : ℝ) ^ 3 / X ^ 2 ≤ s := by
      refine (real_cube_div_le (by positivity) hρ1 ?_).trans
        (small_div (by positivity) (hCb6.trans hsρ))
      calc (ρ : ℝ) ^ 4 ≤ (ρ : ℝ) ^ 16 := pow_le_pow_right₀ hρ1 (by norm_num)
        _ = ((ρ : ℝ) ^ 8) ^ 2 := by ring
        _ ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hρX 2
    linarith
  have herr2 : ∀ m < N, 6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks (N + m)) / ρo +
      2 * (746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo) +
      1728 * C * (ρ : ℝ) ^ 3 / ((4 : ℝ) ^ Ks (N + m)) ^ 2 ≤ 4 * s := by
    intro m hm
    have hm2 : N + m < 2 * N := by omega
    set X : ℝ := (4 : ℝ) ^ Ks (N + m)
    have hX1 : 1 ≤ X := one_le_pow₀ (by norm_num)
    have hXo : X ^ 8 ≤ (ρo : ℝ) := by
      have : (((4 ^ Ks (N + m)) ^ 8 : ℕ) : ℝ) ≤ (ρo : ℝ) := by exact_mod_cast (hP _ hm2).2.2.1
      push_cast at this; exact this
    have hρX : (ρ : ℝ) ^ 8 ≤ X := by
      have : ((ρ ^ 8 : ℕ) : ℝ) ≤ ((4 ^ Ks (N + m) : ℕ) : ℝ) := by exact_mod_cast (hP _ hm2).2.1
      push_cast at this; exact this
    have hρ1 : (1 : ℝ) ≤ ρ := by linarith
    have t1 : 6912 * C ^ 2 * Cdg * (4 : ℝ) ^ (4 * Ks (N + m)) / ρo ≤ s := by
      rw [hpow4]
      exact (real_quart_div_le (by positivity) hX1 ((pow_le_pow_right₀ hX1 (by norm_num)).trans
        hXo)).trans (small_div (by positivity) (hCb4.trans (hsX _ hm2)))
    have hρ4o : (ρ : ℝ) ^ 4 ≤ ρo :=
      ((pow_le_pow_right₀ hρ1 (by norm_num)).trans hρX).trans
        ((le_self_pow₀ hX1 (by norm_num)).trans hXo)
    have t2 : 2 * (746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo) ≤ s := by
      have := real_cube_div_le (c := 2 * (746496 * C ^ 2)) (by positivity) hρ1 hρ4o
      have e : 2 * (746496 * C ^ 2 * (ρ : ℝ) ^ 3 / ρo) = 2 * (746496 * C ^ 2) * (ρ : ℝ) ^ 3 / ρo :=
        by ring
      rw [e]
      exact this.trans (small_div (by positivity) (hCb5.trans hsρ))
    have t3 : 1728 * C * (ρ : ℝ) ^ 3 / X ^ 2 ≤ s := by
      refine (real_cube_div_le (by positivity) hρ1 ?_).trans
        (small_div (by positivity) (hCb6.trans hsρ))
      calc (ρ : ℝ) ^ 4 ≤ (ρ : ℝ) ^ 16 := pow_le_pow_right₀ hρ1 (by norm_num)
        _ = ((ρ : ℝ) ^ 8) ^ 2 := by ring
        _ ≤ X ^ 2 := pow_le_pow_left₀ (by positivity) hρX 2
    linarith
  exact defect_fixed hN hs0 hs8 hC hIR hCH hCdg hK1 (fun m hm => hHall _ (hP m hm).1)
    (fun m hm => hBall _ (hP m hm).1) hgap hbig hbox hFu hFx hFS hLB (by omega) hρo hρK hKo
    hWK hWρ hW1K hW1ρ hW1W hxo hHx hGx hHv herr1 herr2 A B

/-- The explicit rate: `s(R) = C_b / 4^{J(R)/2}`. -/
noncomputable def t2MixS (Cb : ℝ) (R : ℕ) : ℝ := Cb / (4 : ℝ) ^ (t2J R / 2)

/-- The explicit error: `ε(R) = 4 √(20 s(R) + 4 C_dg / N(R)) + 14 s(R)`. -/
noncomputable def t2MixEps (Cb Cdg : ℝ) (R : ℕ) : ℝ :=
  4 * Real.sqrt (20 * t2MixS Cb R + 4 * Cdg / (t2DRN R : ℝ)) + 14 * t2MixS Cb R

lemma t2MixS_nonneg {Cb : ℝ} (hCb : 0 ≤ Cb) (R : ℕ) : 0 ≤ t2MixS Cb R := by
  unfold t2MixS; positivity

lemma tendsto_t2MixS (Cb : ℝ) : Tendsto (t2MixS Cb) atTop (nhds 0) := by
  have h : Tendsto (fun R => (4 : ℝ) ^ (t2J R / 2)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).comp tendsto_t2J_half
  exact tendsto_const_nhds.div_atTop h

lemma t2MixEps_nonneg {Cb Cdg : ℝ} (hCb : 0 ≤ Cb) (R : ℕ) : 0 ≤ t2MixEps Cb Cdg R := by
  unfold t2MixEps
  have := t2MixS_nonneg hCb R
  positivity

lemma tendsto_t2MixEps (Cb Cdg : ℝ) : Tendsto (t2MixEps Cb Cdg) atTop (nhds 0) := by
  have hs := tendsto_t2MixS Cb
  have hN : Tendsto (fun R => 4 * Cdg / (t2DRN R : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp tendsto_t2DRN)
  have h1 : Tendsto (fun R => 20 * t2MixS Cb R + 4 * Cdg / (t2DRN R : ℝ)) atTop (nhds 0) := by
    simpa using (hs.const_mul 20).add hN
  have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
  rw [Real.sqrt_zero] at h2
  have h3 := (h2.const_mul 4).add (hs.const_mul 14)
  simp only [mul_zero, add_zero] at h3
  exact h3

open Classical in
/-- **`InfVol4SingleCurrentBoxMixingGood` on tower 2 (P35-C24d, 0 Props).** There is an explicit
`ε(R) ≥ 0`, `ε → 0`, with single-current box mixing at good sources on the tower-2 windows
`ρin = t2Rhi j`, `ρout = t2Out j`. -/
theorem exists_infVol4SingleCurrentBoxMixingGood_t2 :
    ∃ ε : ℕ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (nhds 0) ∧
      InfVol4SingleCurrentBoxMixingGood t2T (fun _ j => t2Rhi j) (fun _ j => t2Out j) t2Good1
        ε := by
  obtain ⟨C, hC, hIR⟩ := box4IR_exists
  obtain ⟨CH, hCH⟩ : ∃ CH : ℝ, CH = 16 * (4 : ℝ) ^ 288 := ⟨_, rfl⟩
  obtain ⟨Cdg, hCdg⟩ : ∃ Cdg : ℝ, Cdg = 20736 * 256 * (4 : ℝ) ^ 192 := ⟨_, rfl⟩
  have hCH0 : 0 ≤ CH := by rw [hCH]; positivity
  have hCdg0 : 0 ≤ Cdg := by rw [hCdg]; positivity
  have hHall : ∀ K, DoubleRegular4 K → DRHarn CH K := fun K hK => hCH ▸ doubleRegular4_DRHarn hK
  have hBall : ∀ K, DoubleRegular4 K → DRBox Cdg K := fun K hK => hCdg ▸ doubleRegular4_DRBox hK
  clear hCH hCdg
  set Cb : ℝ := 1 + 2 * CH + 4 * C * Cdg + 6912 * C ^ 2 * Cdg + 2 * (746496 * C ^ 2) +
    1728 * C + 32 * C ^ 2 * Cdg + 3456 * C ^ 2 with hCbdef
  have hC0 := hC.le
  have t1 : 0 ≤ 2 * CH := by positivity
  have t2 : 0 ≤ 4 * C * Cdg := by positivity
  have t3 : 0 ≤ 6912 * C ^ 2 * Cdg := by positivity
  have t4 : 0 ≤ 2 * (746496 * C ^ 2) := by positivity
  have t5 : 0 ≤ 1728 * C := by positivity
  have t6 : 0 ≤ 32 * C ^ 2 * Cdg := by positivity
  have t7 : 0 ≤ 3456 * C ^ 2 := by positivity
  have hCb : 1 ≤ Cb ∧ 2 * CH ≤ Cb ∧ 4 * C * Cdg ≤ Cb ∧ 6912 * C ^ 2 * Cdg ≤ Cb ∧
      2 * (746496 * C ^ 2) ≤ Cb ∧ 1728 * C ≤ Cb ∧ 32 * C ^ 2 * Cdg ≤ Cb ∧ 3456 * C ^ 2 ≤ Cb := by
    rw [hCbdef]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hCb0 : 0 ≤ Cb := by linarith [hCb.1]
  refine ⟨t2MixEps Cb Cdg, t2MixEps_nonneg hCb0, tendsto_t2MixEps Cb Cdg, ?_⟩
  have hs8ev : ∀ᶠ R in atTop, t2MixS Cb R ≤ 1 / 8 :=
    ((tendsto_order.1 (tendsto_t2MixS Cb)).2 (1 / 8) (by norm_num)).mono fun _ h => h.le
  unfold InfVol4SingleCurrentBoxMixingGood
  filter_upwards [t2DR_packing, t2DR_gap, tendsto_t2DRN.eventually_ge_atTop 1, hs8ev]
    with R hpack hgap hN hs8
  have hspos : 0 < t2MixS Cb R := by unfold t2MixS; have := hCb.1; positivity
  filter_upwards [eventually_box4G_ge hspos (R ^ 3 + 2 * R), eventually_ge_atTop (R ^ 3 + 2 * R)]
    with n hLB hn
  intro j hj u x hx hgood A B
  have hsρ : Cb ≤ t2MixS Cb R * (t2Rhi j : ℝ) := by
    have h := (t2Rhi_ge hj).1
    have h' : (4 : ℝ) ^ (t2J R / 2) ≤ (t2Rhi j : ℝ) := by exact_mod_cast h
    unfold t2MixS
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left h' hCb0
  exact defect_t2 hj (by omega)
    (fun i h1 h2 => let p := hpack j hj i h1 h2; ⟨p.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (fun i i' h1 h2 h3 => (hgap j hj i i' h1 h2 h3).2) (t2MixS_nonneg hCb0 R) hs8 hC0 hIR hCH0
    hCdg0 hHall hBall hCb hsρ hn hLB u x hx hgood A B

end Headline

end Triviality
end Ising
end StatMech
