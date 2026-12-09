/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib

/-!
# Commuting probabilities are closed: reduction to a subsequence statement

Target: `MathlibExt.GroupTheory.CommProbClosedWanted.GroupTheory.commProb_closed`
(Browning, *Limit points of commuting probabilities of finite groups*, arXiv:2201.09402,
Theorem 1.2): the set `{commProb G : G a group}` is closed in `ℝ`.

This file reduces that statement to one named hypothesis, `SubseqLimit`, of the shape of
Browning's Theorem 4.1: along a sequence of finite groups whose commuting probabilities are
bounded below by some `ε > 0`, some subsequence has commuting probabilities converging to
`commProb H / k` for a group `H` and a positive integer `k`.

The other two ingredients are already in Mathlib: `commProb_prod` and the construction
`DihedralGroup.commProb_reciprocal` of a group with commuting probability `1 / k`, so every value
`commProb H / k` is itself a commuting probability; and infinite groups give the value `0`.

`subseqLimit_iff_isClosed` shows the named hypothesis is *equivalent* to the target, so it is a
true statement (by Browning's theorem) and assuming it costs exactly the target: the content still
to be proved is Theorem 4.1 itself (Neumann's theorem plus the class-two analysis; see the
HANDOFF of the `W-COMM-PROB` work package).

The proof here is our own (sequential closedness in `ℝ`, Bolzano–Weierstrass for the converse).
-/

@[expose] public section

open Filter Topology

namespace MathlibExt.GroupTheory.CommProbClosed

/-- The set of commuting probabilities of groups, as real numbers (verbatim the set in
`CommProbClosedWanted.commProb_closed`). -/
def commProbSet : Set ℝ :=
  {p : ℝ | ∃ (G : Type) (hG : Group G), @commProb G hG.toMul = p}

/-- **Browning's subsequence statement** (shape of arXiv:2201.09402, Theorem 4.1), named
hypothesis. For finite groups `G n` with `ε ≤ commProb (G n)` for a fixed `ε > 0`, some
subsequence has commuting probabilities tending to `commProb H / k` for a group `H` and an
integer `k ≥ 1`. -/
def SubseqLimit : Prop :=
  ∀ (G : ℕ → Type) (hG : ∀ n, Group (G n)), (∀ n, Finite (G n)) →
    ∀ ε : ℚ, 0 < ε → (∀ n, ε ≤ @commProb (G n) (hG n).toMul) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (H : Type) (hH : Group H) (k : ℕ), 0 < k ∧
        Tendsto (fun n => ((@commProb (G (φ n)) (hG (φ n)).toMul : ℚ) : ℝ)) atTop
          (𝓝 (((@commProb H hH.toMul : ℚ) : ℝ) / k))

/-- Commuting probabilities are nonnegative. -/
theorem commProb_nonneg (M : Type*) [Mul M] : 0 ≤ commProb M := by
  unfold commProb
  positivity

/-- Every commuting probability lies in `[0, 1]`. -/
theorem commProbSet_subset_Icc : commProbSet ⊆ Set.Icc 0 1 := by
  rintro _ ⟨G, hG, rfl⟩
  refine ⟨by exact_mod_cast commProb_nonneg G, ?_⟩
  rcases finite_or_infinite G with hfin | hinf
  · exact_mod_cast commProb_le_one G
  · simp [commProb_eq_zero_of_infinite]

/-- `0` is a commuting probability (of an infinite group). -/
theorem zero_mem_commProbSet : (0 : ℝ) ∈ commProbSet := by
  refine ⟨Multiplicative ℤ, inferInstance, ?_⟩
  have : Infinite (Multiplicative ℤ) := inferInstanceAs (Infinite ℤ)
  simp [commProb_eq_zero_of_infinite]

/-- `commProb H / k` is a commuting probability: it is that of `H × Product (1 / k)`. -/
theorem div_mem_commProbSet (H : Type) [hH : Group H] (k : ℕ) :
    ((commProb H : ℚ) : ℝ) / k ∈ commProbSet := by
  refine ⟨H × DihedralGroup.Product (DihedralGroup.reciprocalFactors k), inferInstance, ?_⟩
  change ((commProb (H × DihedralGroup.Product (DihedralGroup.reciprocalFactors k)) : ℚ) : ℝ) = _
  rw [commProb_prod, DihedralGroup.commProb_reciprocal]
  push_cast
  ring

/-- A positive commuting probability forces a finite group. -/
theorem finite_of_commProb_pos {G : Type*} [Mul G] (h : 0 < commProb G) : Finite G := by
  by_contra hfin
  have : Infinite G := not_finite_iff_infinite.mp hfin
  rw [commProb_eq_zero_of_infinite] at h
  exact lt_irrefl 0 h

/-- **Reduction.** Browning's subsequence statement implies that the set of commuting
probabilities is closed. -/
theorem isClosed_of_subseqLimit (h : SubseqLimit) : IsClosed commProbSet := by
  refine IsSeqClosed.isClosed fun {x l} hx hl => ?_
  have hx0 := hx
  choose G hG hGx using hx
  have hl0 : 0 ≤ l :=
    ge_of_tendsto hl (Eventually.of_forall fun n => (commProbSet_subset_Icc (hx0 n)).1)
  rcases hl0.eq_or_lt with hl0 | hlpos
  · exact hl0 ▸ zero_mem_commProbSet
  obtain ⟨q, hq0, hql⟩ := exists_rat_btwn (half_pos hlpos)
  obtain ⟨N, hN⟩ :=
    eventually_atTop.mp (hl.eventually (lt_mem_nhds (hql.trans (half_lt_self hlpos))))
  have hcp : ∀ n, q ≤ @commProb (G (n + N)) (hG (n + N)).toMul := by
    intro n
    have h1 := hN (n + N) (Nat.le_add_left N n)
    rw [← hGx (n + N)] at h1
    exact_mod_cast h1.le
  have hfin : ∀ n, Finite (G (n + N)) := fun n =>
    @finite_of_commProb_pos _ (hG (n + N)).toMul
      (lt_of_lt_of_le (by exact_mod_cast hq0) (hcp n))
  obtain ⟨φ, hφ, H, hH, k, -, hlim⟩ :=
    h (fun n => G (n + N)) (fun n => hG (n + N)) hfin q (by exact_mod_cast hq0) hcp
  have hsub : Tendsto (fun n => x (φ n + N)) atTop (𝓝 l) :=
    hl.comp ((tendsto_add_atTop_nat N).comp hφ.tendsto_atTop)
  have heq : l = ((@commProb H hH.toMul : ℚ) : ℝ) / k := by
    refine tendsto_nhds_unique hsub ?_
    refine hlim.congr fun n => ?_
    exact hGx (φ n + N)
  exact heq ▸ @div_mem_commProbSet H hH k

/-- Conversely, closedness implies the subsequence statement (with `k = 1`), by
Bolzano–Weierstrass in `[0, 1]`. So `SubseqLimit` is exactly as strong as the target. -/
theorem subseqLimit_of_isClosed (h : IsClosed commProbSet) : SubseqLimit := by
  intro G hG _ ε hε hcp
  set x : ℕ → ℝ := fun n => ((@commProb (G n) (hG n).toMul : ℚ) : ℝ) with hxdef
  have hxS : ∀ n, x n ∈ commProbSet := fun n => ⟨G n, hG n, rfl⟩
  obtain ⟨a, -, φ, hφ, ha⟩ :=
    tendsto_subseq_of_bounded (Metric.isBounded_Icc 0 1) (fun n => commProbSet_subset_Icc (hxS n))
  have haS : a ∈ commProbSet :=
    h.mem_of_tendsto ha (Eventually.of_forall fun n => hxS (φ n))
  obtain ⟨H, hH, hHa⟩ := haS
  refine ⟨φ, hφ, H, hH, 1, one_pos, ?_⟩
  rw [Nat.cast_one, div_one, hHa]
  exact ha

/-- `SubseqLimit` is equivalent to the closedness of the set of commuting probabilities. -/
theorem subseqLimit_iff_isClosed : SubseqLimit ↔ IsClosed commProbSet :=
  ⟨isClosed_of_subseqLimit, subseqLimit_of_isClosed⟩

/-- The target statement of `CommProbClosedWanted`, verbatim, from `SubseqLimit`. -/
theorem commProb_closed_of_subseqLimit (h : SubseqLimit) :
    IsClosed ({p : ℝ | ∃ (G : Type) (hG : Group G), @commProb G hG.toMul = p}) :=
  isClosed_of_subseqLimit h

end MathlibExt.GroupTheory.CommProbClosed
