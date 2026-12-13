/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeAndCrossingBound
public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment

/-!
# Adaptive bubble-doubling blocks and the two-branch 4D headline (P35-C16a)

Here `G = freePhysTwoPoint 4 β_c(4)` and `B(L) = Σ_{z ∈ B_L} G(z)²` (#146's `ivBubble4`).
#146 closed the finite-bubble branch `Σ_z G(z)² < ∞` with no named Prop. This file builds, on the
other branch, one fixed block sequence whose window bubble doubles, and wires the two branches.

## A. The bubble diverges (proved)

`tendsto_ivBubble4_of_not_summable`: `¬ Summable G² ⟹ B(L) → ∞` (every finite set lies in a box,
so bounded box sums would make the nonnegative family summable). Hence
`exists_bubble_doubling`: for every `a` there is `b ≥ 2a + 1` with `B(4^b - 1) ≥ 2 B(4^{2a}) + 1`.
This is the only input the doubling step needs: it uses `¬ Summable` and nothing else.

## B. The adaptive block sequence (definitions, unconditional scale facts)

One sequence, independent of `R`: `a_0 = 2`; `b_j` = the least `b ≥ 2a_j + 1` with
`B(4^b - 1) ≥ 2 B(4^{2a_j}) + 1` (`adBNext`; `2a_j + 1` if none, which never happens on the
infinite-bubble branch); `a_{j+1} = 4 b_j 4^{j+2} + 1`. Radii: `rlo_j = 4^{a_j}`,
`wlo_j = 4^{2a_j} = rlo_j²`, `whi_j = 4^{b_j}`, `rhi_j = 4^{4b_j} = whi_j⁴`,
`ρout_j = rhi_j^{4^{j+2}}`, so `rlo_{j+1} = 4 ρout_j` (`adRlo_succ`). Block `j` is the set of
regular scales `k < log₄ L - 1` with `2a_j ≤ k < b_j` (`adBlock`); its annuli lie in the window
`[wlo_j, whi_j)` (`ivAnnulus_subset_adWindow`), and blocks are disjoint (`adBlock_disjoint`).
`J(R)` is the largest `J ≤ L(R) = ⌊R^{1/4}⌋` with `ρout_J ≤ L(R)` (`adJ`) and
`T_adapt(R) = [⌊J/2⌋, J)` (`adT`). Sub-annuli: `t_i = min (rhi_j^{4^i}) ρout_j` (`adSubR`), `i <
M(R) = ⌊J/2⌋ + 2`; on `T_adapt` they are the exact powers (`adSubR_eq`).

Proved without any hypothesis: `J(R) → ∞`, `#T_adapt(R) → ∞`, every index of `T_adapt(R)` is
`≥ ⌊J/2⌋ → ∞`, `M(R) → ∞`, and `adT_scales`: `4 ≤ rlo_j`, `rlo_j⁴ ≤ rhi_j`, `rhi_j + 1 < ρout_j`,
`rhi_j⁴ ≤ ρout_j`, `rlo_j⁷ ≤ ρout_j`, `ρout_j ≤ L(R) ≤ R`, `ρout_j < rlo_{j+1}`,
`2^{⌊J/2⌋} 2^j ≤ rlo_j`; buffers are ordered for all `j < j'` (`adOut_le_adRlo`).

## C. Uniform bubble doubling (proved on the infinite-bubble branch)

With the window bubble `B(W_j) = B(whi_j - 1) - B(wlo_j - 1)` (`adBub`):
`B(wlo_j) + 1 ≤ B(W_j)`, so `1 ≤ B(W_j)`; and `B(2 whi_j) ≤ C' B(W_j)` with `C' = 2 + 625 C²`,
`C` the pointwise infrared constant of `ising4d_critical_pointwise_le` (#25): the shell
`whi ≤ ‖z‖_∞ ≤ 2 whi` carries `≤ 625 C²` (`ivBubble4_two_mul_le`).

## D. Glue and near crossings on any scales (proved)

#128's glue and #139's near-source two crossings were proved on #134's geometric blocks only.
`infVol4BlockGlue_of_scales` and `infVol4NearBufferTwoDisjointCrossings_of_scales` are the same
proofs with the block geometry replaced by the scale inequalities they use, with error
`K · 2^{-t(R)}`.

## E. The headline on admissible scales, and F. the two-branch theorem

`adc_4d_block_wick_of_scales_momentSplit_of_goodBall` is #145's
`adc_4d_infinite_volume_block_wick_of_momentSplit_of_goodBall` with the geometric blocks replaced
by any admissible scales (#145's theorem fixes #134's blocks, so it is re-composed here from the
same reductions: #142/#145 merge, #132 moment split, #137 clean chain, D above).
`adc_4d_block_wick_adaptive_of_momentSplit_of_goodBall` instantiates it on the adaptive blocks at
block scale `β R j = B(W_j)`, and `adc_4d_block_wick_two_branch` splits on
`Summable (fun z => G(z)²)`: #146's `adc_4d_block_wick_of_summable_bubble` on the finite branch;
on the infinite branch the two wide moment Props at `β = B(W_j)`, the bad-source weight and the
good-exterior ball bound on `T_adapt`, all stated under `¬ Summable`. No new named Prop.

## References

- M. Aizenman, H. Duminil-Copin, *Marginal triviality of the scaling limits of critical 4D Ising
  and φ⁴₄ models*, Ann. of Math. 194 (2021), 163–235 (arXiv:1912.07973), §6.
-/

@[expose] public section

open Filter Finset Topology

namespace StatMech
namespace Ising
namespace Triviality

open StatMech.Lattice StatMech.Percolation StatMech.Sharpness
open StatMech.Ising StatMech.Ising.Infrared

/-! ## A. The bubble diverges on the infinite-bubble branch -/

section Bubble

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- `L ↦ B(L)` is monotone. -/
lemma ivBubble4_mono : Monotone ivBubble4 := fun _ _ h =>
  Finset.sum_le_sum_of_subset_of_nonneg (boxFinset_mono h) fun _ _ _ => sq_nonneg _

/-- Every finite set of sites lies in some box `B_L`. -/
lemma exists_subset_boxFinset (s : Finset (Site 4)) : ∃ L : ℕ, s ⊆ boxFinset 4 L := by
  refine ⟨s.sup fun z => Finset.univ.sup fun i => (z i).natAbs, fun z hz => ?_⟩
  simp only [mem_boxFinset, mem_box]
  intro i
  have h1 : (z i).natAbs ≤ Finset.univ.sup fun i => (z i).natAbs :=
    Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
  have h2 := Finset.le_sup (f := fun z : Site 4 => Finset.univ.sup fun i => (z i).natAbs) hz
  omega

/-- **The bubble diverges when it is not summable.** If `Σ_{z ∈ ℤ⁴} G(z)²` is not summable, then
`B(L) = Σ_{z ∈ B_L} G(z)² → ∞`. -/
theorem tendsto_ivBubble4_of_not_summable (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto ivBubble4 atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone ivBubble4_mono fun c => ?_
  by_contra h
  push Not at h
  refine hS (summable_of_sum_le (c := c) (fun z => sq_nonneg _) fun s => ?_)
  obtain ⟨L, hL⟩ := exists_subset_boxFinset s
  exact (Finset.sum_le_sum_of_subset_of_nonneg hL fun _ _ _ => sq_nonneg _).trans (h L).le

/-- **Bubble doubling always has a solution on the infinite-bubble branch:** for every `a` there is
`b ≥ 2a + 1` with `B(4^b - 1) ≥ 2 B(4^{2a}) + 1`. -/
theorem exists_bubble_doubling (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (a : ℕ) :
    ∃ b, 2 * a + 1 ≤ b ∧ 2 * ivBubble4 (4 ^ (2 * a)) + 1 ≤ ivBubble4 (4 ^ b - 1) := by
  have h4 : Tendsto (fun b : ℕ => 4 ^ b - 1) atTop atTop := by
    refine tendsto_atTop_mono (fun b => ?_) tendsto_id
    have := Nat.lt_pow_self (n := b) (by norm_num : 1 < 4)
    simp only [id]
    omega
  have hev := ((tendsto_ivBubble4_of_not_summable hS).comp h4).eventually_ge_atTop
    (2 * ivBubble4 (4 ^ (2 * a)) + 1)
  obtain ⟨b, hb⟩ := (hev.and (eventually_ge_atTop (2 * a + 1))).exists
  exact ⟨b, hb.2, hb.1⟩

end Bubble

/-! ## B. The adaptive block sequence -/

section Blocks

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

open Classical in
/-- **The doubling exponent after `a`:** the least `b ≥ 2a + 1` with
`B(4^b - 1) ≥ 2 B(4^{2a}) + 1`, and `2a + 1` if there is none (never, on the infinite-bubble
branch: `exists_bubble_doubling`). -/
noncomputable def adBNext (a : ℕ) : ℕ :=
  if h : ∃ b, 2 * a + 1 ≤ b ∧ 2 * ivBubble4 (4 ^ (2 * a)) + 1 ≤ ivBubble4 (4 ^ b - 1) then
    Nat.find h else 2 * a + 1

/-- **The inner exponents** `a_0 = 2`, `a_{j+1} = 4 b_j 4^{j+2} + 1`; one fixed sequence,
independent of `R`. -/
noncomputable def adA : ℕ → ℕ
  | 0 => 2
  | j + 1 => 4 * adBNext (adA j) * 4 ^ (j + 2) + 1

/-- The doubling exponent of block `j`: `b_j = adBNext a_j`. -/
noncomputable def adB (j : ℕ) : ℕ := adBNext (adA j)

/-- Inner shell radius `rlo_j = 4^{a_j}`. -/
noncomputable def adRlo (j : ℕ) : ℕ := 4 ^ adA j

/-- Inner radius of the bubble window `wlo_j = 4^{2 a_j} = rlo_j²`. -/
noncomputable def adWlo (j : ℕ) : ℕ := 4 ^ (2 * adA j)

/-- Outer radius of the bubble window `whi_j = 4^{b_j}`. -/
noncomputable def adWhi (j : ℕ) : ℕ := 4 ^ adB j

/-- Outer shell radius, also the inner buffer radius: `rhi_j = 4^{4 b_j} = whi_j⁴`. -/
noncomputable def adRhi (j : ℕ) : ℕ := 4 ^ (4 * adB j)

/-- Outer buffer radius `ρout_j = rhi_j^{4^{j+2}}`. -/
noncomputable def adOut (j : ℕ) : ℕ := 4 ^ (4 * adB j * 4 ^ (j + 2))

/-- **The window bubble** `B(W_j) = B(whi_j - 1) - B(wlo_j - 1)`, the sum of `G(z)²` over
`wlo_j ≤ ‖z‖_∞ < whi_j`. -/
noncomputable def adBub (j : ℕ) : ℝ := ivBubble4 (adWhi j - 1) - ivBubble4 (adWlo j - 1)

open Classical in
/-- **Block `j` (scale indices):** the regular scales `k < log₄ L - 1` with `2 a_j ≤ k < b_j`;
their annuli `[4^k, 4^{k+1})` lie in the window `[wlo_j, whi_j)`. -/
noncomputable def adBlock (L j : ℕ) : Finset ℕ :=
  (ivScaleSet L).filter fun k => 2 * adA j ≤ k ∧ k < adB j

/-- `L(R) = ⌊R^{1/4}⌋`. -/
abbrev adL (R : ℕ) : ℕ := Nat.sqrt (Nat.sqrt R)

open Classical in
/-- **The number of blocks below `L`:** `J(R)`, the largest `J ≤ L(R)` with `ρout_J ≤ L(R)`
(`0` if there is none). -/
noncomputable def adJ (R : ℕ) : ℕ := Nat.findGreatest (fun j => adOut j ≤ adL R) (adL R)

/-- **The adaptive index set** `T_adapt(R) = [⌊J(R)/2⌋, J(R))`. -/
noncomputable def adT (R : ℕ) : Finset ℕ := Finset.Ico (adJ R / 2) (adJ R)

/-- **Nested sub-annuli** `[t_i, t_{i+1})` with `t_i = min (rhi_j^{4^i}) ρout_j`: inside the
buffer `[rhi_j, ρout_j]` for every `i`; `t_i = rhi_j^{4^i}` for `i ≤ j + 2`. -/
noncomputable def adSubR (j i : ℕ) : ℕ := min (adRhi j ^ 4 ^ i) (adOut j)

/-- The number of sub-annuli, `M(R) = ⌊J(R)/2⌋ + 2`. -/
noncomputable def adSubM (R : ℕ) : ℕ := adJ R / 2 + 2

/-! ### Unconditional scale facts -/

lemma adBNext_ge (a : ℕ) : 2 * a + 1 ≤ adBNext a := by
  unfold adBNext
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact le_rfl

/-- On the infinite-bubble branch `b = adBNext a` doubles the bubble. -/
lemma adBNext_spec (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (a : ℕ) :
    2 * ivBubble4 (4 ^ (2 * a)) + 1 ≤ ivBubble4 (4 ^ adBNext a - 1) := by
  have h := exists_bubble_doubling hS a
  unfold adBNext
  split_ifs with h'
  · exact (Nat.find_spec h').2
  · exact absurd h h'

lemma adB_ge (j : ℕ) : 2 * adA j + 1 ≤ adB j := adBNext_ge _

lemma two_le_adA (j : ℕ) : 2 ≤ adA j := by
  cases j with
  | zero => simp [adA]
  | succ j =>
    simp only [adA]
    have h1 := adBNext_ge (adA j)
    have h2 : 0 < 4 ^ (j + 2) := by positivity
    nlinarith

lemma adA_succ_ge (j : ℕ) : 64 * adB j + 1 ≤ adA (j + 1) := by
  have h : 16 ≤ 4 ^ (j + 2) := by
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  change 64 * adB j + 1 ≤ 4 * adBNext (adA j) * 4 ^ (j + 2) + 1
  have : 4 * adB j * 16 ≤ 4 * adB j * 4 ^ (j + 2) := Nat.mul_le_mul_left _ h
  unfold adB at this ⊢
  omega

lemma adA_lt_succ (j : ℕ) : adA j < adA (j + 1) := by
  have := adA_succ_ge j; have := adB_ge j; omega

lemma adA_strictMono : StrictMono adA := strictMono_nat_of_lt_succ adA_lt_succ

lemma le_adA (j : ℕ) : j + 2 ≤ adA j := by
  induction j with
  | zero => simp [adA]
  | succ j ih => have := adA_lt_succ j; omega

lemma four_pow_le_four_pow {m n : ℕ} (h : m ≤ n) : 4 ^ m ≤ 4 ^ n :=
  Nat.pow_le_pow_right (by norm_num) h

/-- `rhi_j^{4^{j+2}} = ρout_j`. -/
lemma adRhi_pow (j : ℕ) : adRhi j ^ 4 ^ (j + 2) = adOut j := by
  unfold adRhi adOut; rw [← pow_mul]

/-- `rlo_{j+1} = 4 ρout_j`. -/
lemma adRlo_succ (j : ℕ) : adRlo (j + 1) = 4 * adOut j := by
  unfold adRlo adOut
  change 4 ^ (4 * adBNext (adA j) * 4 ^ (j + 2) + 1) = 4 * 4 ^ (4 * adB j * 4 ^ (j + 2))
  rw [pow_succ]; unfold adB; ring

lemma adOut_lt_adRlo_succ (j : ℕ) : adOut j < adRlo (j + 1) := by
  rw [adRlo_succ]; have : 0 < adOut j := by unfold adOut; positivity
  omega

lemma adRlo_mono : Monotone adRlo := fun _ _ h =>
  four_pow_le_four_pow (adA_strictMono.monotone h)

/-- **Ordered buffers:** `ρout_j ≤ rlo_{j'}` for `j < j'`. -/
lemma adOut_le_adRlo {j j' : ℕ} (h : j < j') : adOut j ≤ adRlo j' :=
  (adOut_lt_adRlo_succ j).le.trans (adRlo_mono (by omega))

lemma four_le_adRlo (j : ℕ) : 4 ≤ adRlo j := by
  have := two_le_adA j
  calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ adA j := four_pow_le_four_pow (by omega)

/-- `rlo_j⁴ ≤ rhi_j`. -/
lemma adRlo_pow_four_le (j : ℕ) : adRlo j ^ 4 ≤ adRhi j := by
  unfold adRlo adRhi; rw [← pow_mul]
  exact four_pow_le_four_pow (by have := adB_ge j; omega)

/-- `x + 1 < x⁴` for `x ≥ 4`. -/
lemma add_one_lt_pow_four {x : ℕ} (hx : 4 ≤ x) : x + 1 < x ^ 4 := by
  have : x * 4 ≤ x ^ 4 := by
    calc x * 4 ≤ x * x ^ 3 := Nat.mul_le_mul_left _ (hx.trans (Nat.le_self_pow (by norm_num) _))
      _ = x ^ 4 := by ring
  omega

lemma adRlo_add_one_lt (j : ℕ) : adRlo j + 1 < adRhi j :=
  (add_one_lt_pow_four (four_le_adRlo j)).trans_le (adRlo_pow_four_le j)

lemma adRlo_le_adRhi (j : ℕ) : adRlo j ≤ adRhi j := (adRlo_add_one_lt j).le.trans' (by omega)

lemma four_le_adRhi (j : ℕ) : 4 ≤ adRhi j := (four_le_adRlo j).trans (adRlo_le_adRhi j)

/-- `rhi_j⁴ ≤ ρout_j`. -/
lemma adRhi_pow_four_le (j : ℕ) : adRhi j ^ 4 ≤ adOut j := by
  rw [← adRhi_pow]
  exact Nat.pow_le_pow_right (by have := four_le_adRhi j; omega)
    (by calc 4 = 4 ^ 1 := by norm_num
          _ ≤ 4 ^ (j + 2) := four_pow_le_four_pow (by omega))

lemma adRhi_add_one_lt (j : ℕ) : adRhi j + 1 < adOut j :=
  (add_one_lt_pow_four (four_le_adRhi j)).trans_le (adRhi_pow_four_le j)

lemma adRhi_le_adOut (j : ℕ) : adRhi j ≤ adOut j := (adRhi_add_one_lt j).le.trans' (by omega)

/-- `rlo_j⁷ ≤ ρout_j`. -/
lemma adRlo_pow_seven_le (j : ℕ) : adRlo j ^ 7 ≤ adOut j :=
  calc adRlo j ^ 7 ≤ adRlo j ^ 16 := Nat.pow_le_pow_right (by have := four_le_adRlo j; omega)
        (by norm_num)
    _ = (adRlo j ^ 4) ^ 4 := by ring
    _ ≤ adRhi j ^ 4 := Nat.pow_le_pow_left (adRlo_pow_four_le j) 4
    _ ≤ adOut j := adRhi_pow_four_le j

/-- `2^t 2^j ≤ rlo_j` for `t ≤ j`. -/
lemma two_pow_mul_le_adRlo {j t : ℕ} (htj : t ≤ j) : 2 ^ t * 2 ^ j ≤ adRlo j :=
  calc 2 ^ t * 2 ^ j ≤ 2 ^ j * 2 ^ j :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) htj)
    _ = 4 ^ j := by rw [← mul_pow]; norm_num
    _ ≤ adRlo j := four_pow_le_four_pow (by have := le_adA j; omega)

lemma j_lt_adOut (j : ℕ) : j < adOut j :=
  calc j < 4 ^ j := Nat.lt_pow_self (by norm_num)
    _ ≤ adRlo j := four_pow_le_four_pow (by have := le_adA j; omega)
    _ ≤ adOut j := (adRlo_le_adRhi j).trans (adRhi_le_adOut j)

lemma adOut_strictMono : StrictMono adOut := strictMono_nat_of_lt_succ fun j =>
  (adOut_lt_adRlo_succ j).trans_le ((adRlo_le_adRhi _).trans (adRhi_le_adOut _))

/-! ### The index set -/

lemma adOut_le_adL_of_lt {R j : ℕ} (hj : j < adJ R) : adOut j ≤ adL R := by
  have hJ : adJ R ≠ 0 := by omega
  have h := Nat.findGreatest_of_ne_zero (P := fun j => adOut j ≤ adL R) rfl hJ
  exact (adOut_strictMono.monotone hj.le).trans h

/-- **`ρout_j ≤ L(R)`** on `T_adapt(R)`. -/
lemma adOut_le_adL {R j : ℕ} (hj : j ∈ adT R) : adOut j ≤ adL R :=
  adOut_le_adL_of_lt (Finset.mem_Ico.1 hj).2

lemma adL_le (R : ℕ) : adL R ≤ R := (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)

lemma tendsto_adL : Tendsto adL atTop atTop := tendsto_sqrt_atTop.comp tendsto_sqrt_atTop

/-- **`J(R) → ∞`.** -/
theorem tendsto_adJ : Tendsto adJ atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  filter_upwards [tendsto_adL.eventually_ge_atTop (adOut k)] with R hR
  exact Nat.le_findGreatest ((j_lt_adOut k).le.trans hR) hR

lemma tendsto_adJ_half : Tendsto (fun R => adJ R / 2) atTop atTop :=
  (Nat.tendsto_div_const_atTop (by norm_num)).comp tendsto_adJ

/-- **`#T_adapt(R) → ∞`.** -/
theorem tendsto_card_adT : Tendsto (fun R => (adT R).card) atTop atTop := by
  refine tendsto_atTop_mono (fun R => ?_) tendsto_adJ_half
  simp only [adT, Nat.card_Ico]
  omega

lemma adT_ge {R j : ℕ} (hj : j ∈ adT R) : adJ R / 2 ≤ j := (Finset.mem_Ico.1 hj).1

/-- **`min T_adapt(R) → ∞`:** every index of `T_adapt(R)` is `≥ ⌊J(R)/2⌋ → ∞`. -/
theorem tendsto_adT_min :
    ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ ∀ R, ∀ j ∈ adT R, t R ≤ j :=
  ⟨fun R => adJ R / 2, tendsto_adJ_half, fun _ _ hj => adT_ge hj⟩

/-- `M(R) → ∞`. -/
lemma tendsto_adSubM : Tendsto adSubM atTop atTop :=
  tendsto_atTop_mono (fun R => by unfold adSubM; omega) tendsto_adJ_half

lemma adSubR_mono (j : ℕ) : Monotone (adSubR j) := fun i i' h =>
  min_le_min_right _ (Nat.pow_le_pow_right (by have := four_le_adRhi j; omega)
    (Nat.pow_le_pow_right (by norm_num) h))

lemma adRhi_le_adSubR (j i : ℕ) : adRhi j ≤ adSubR j i :=
  le_min (Nat.le_self_pow (by positivity) _) (adRhi_le_adOut j)

lemma adSubR_le_adOut (j i : ℕ) : adSubR j i ≤ adOut j := min_le_right _ _

/-- On `T_adapt(R)`, the `M(R)` sub-annuli are the exact powers `t_i = rhi_j^{4^i}`. -/
lemma adSubR_eq {R j i : ℕ} (hj : j ∈ adT R) (hi : i ≤ adSubM R) :
    adSubR j i = adRhi j ^ 4 ^ i := by
  refine min_eq_left ?_
  rw [← adRhi_pow]
  exact Nat.pow_le_pow_right (by have := four_le_adRhi j; omega)
    (four_pow_le_four_pow (by have := adT_ge hj; unfold adSubM at hi; omega))

/-! ### Blocks -/

lemma adBlock_subset (L j : ℕ) : adBlock L j ⊆ ivScaleSet L := Finset.filter_subset _ _

/-- **Blocks are disjoint.** -/
theorem adBlock_disjoint (L : ℕ) (T : Set ℕ) : T.PairwiseDisjoint (adBlock L) := by
  have key : ∀ i j, i < j → adB i ≤ 2 * adA j := fun i j h => by
    have h1 := adA_succ_ge i
    have h2 := adA_strictMono.monotone (show i + 1 ≤ j by omega)
    omega
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro k hki hkj
  simp only [adBlock, Finset.mem_filter] at hki hkj
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have := key i j h; omega
  · have := key j i h; omega

/-- The annuli of block `j` lie in the window `[wlo_j, whi_j)`. -/
theorem ivAnnulus_subset_adWindow {n L j k : ℕ} (x : Site 4) (hk : k ∈ adBlock L j)
    {v : {v // v ∈ boxFinset 4 n}} (hv : v ∈ ivAnnulus n x k) :
    adWlo j ≤ supDist x v.1 ∧ supDist x v.1 < adWhi j := by
  simp only [adBlock, Finset.mem_filter] at hk
  simp only [ivAnnulus, Finset.mem_filter, Finset.mem_univ, true_and] at hv
  exact ⟨le_trans (four_pow_le_four_pow hk.2.1) hv.1,
    lt_of_lt_of_le hv.2 (four_pow_le_four_pow (by omega))⟩

end Blocks

/-! ## C. Uniform bubble doubling on the adaptive blocks -/

section BubbleDoubling

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **Doubling on the window (infinite-bubble branch):** `B(wlo_j) + 1 ≤ B(W_j)`. -/
theorem ivBubble4_adWlo_add_one_le_adBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2)
    (j : ℕ) : ivBubble4 (adWlo j) + 1 ≤ adBub j := by
  have h := adBNext_spec hS (adA j)
  have hm : ivBubble4 (adWlo j - 1) ≤ ivBubble4 (adWlo j) := ivBubble4_mono (by omega)
  unfold adBub adWhi adB
  unfold adWlo at hm ⊢
  linarith

/-- **`B(W_j) ≥ 1`** on the infinite-bubble branch. -/
theorem one_le_adBub (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2) (j : ℕ) : 1 ≤ adBub j := by
  have := ivBubble4_adWlo_add_one_le_adBub hS j
  have := ivBubble4_nonneg (adWlo j)
  linarith

/-- **Shell bubble (IR, #25):** `B(2w) ≤ B(w - 1) + 625 C²` for `w ≥ 1`, with `C` the
infinite-volume pointwise infrared constant (`G(y) ≤ C / ‖y‖_∞²`). -/
theorem ivBubble4_two_mul_le {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ y : Site 4, y ≠ Percolation.origin 4 →
      Gc y ≤ C / ((Finset.univ.sup fun i => (y i).natAbs : ℕ) : ℝ) ^ 2)
    {w : ℕ} (hw : 1 ≤ w) : ivBubble4 (2 * w) ≤ ivBubble4 (w - 1) + 625 * C ^ 2 := by
  classical
  have hsub : boxFinset 4 (w - 1) ⊆ boxFinset 4 (2 * w) := boxFinset_mono (by omega)
  unfold ivBubble4
  rw [← Finset.sum_sdiff hsub]
  suffices hs : ∑ z ∈ boxFinset 4 (2 * w) \ boxFinset 4 (w - 1), Gc z ^ 2 ≤ 625 * C ^ 2 by
    linarith
  set s := boxFinset 4 (2 * w) \ boxFinset 4 (w - 1)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hpt : ∀ z ∈ s, Gc z ^ 2 ≤ C ^ 2 / (w : ℝ) ^ 4 := by
    intro z hz
    have hz' := (Finset.mem_sdiff.1 hz).2
    simp only [mem_boxFinset, mem_box, not_forall, not_le] at hz'
    obtain ⟨i, hi⟩ := hz'
    set N := Finset.univ.sup fun i => (z i).natAbs
    have hN : w ≤ N := by
      have := Finset.le_sup (f := fun i => (z i).natAbs) (Finset.mem_univ i)
      omega
    have hne : z ≠ Percolation.origin 4 := by
      intro h0; rw [h0] at hi; simp [Percolation.origin] at hi
    have hNw : (w : ℝ) ≤ N := by exact_mod_cast hN
    have h1 : Gc z ≤ C / (w : ℝ) ^ 2 :=
      (hIR z hne).trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_left₀ hw0.le hNw 2))
    have h0 : 0 ≤ Gc z := Gc_nonneg z
    calc Gc z ^ 2 ≤ (C / (w : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = C ^ 2 / (w : ℝ) ^ 4 := by ring
  have hcard : (s.card : ℝ) ≤ 625 * (w : ℝ) ^ 4 := by
    have h1 : s.card ≤ (boxFinset 4 (2 * w)).card := Finset.card_le_card Finset.sdiff_subset
    rw [boxFinset_card] at h1
    have h2 : ((2 * (2 * w) + 1 : ℕ) : ℝ) ≤ 5 * w := by
      have : (1 : ℝ) ≤ w := by exact_mod_cast hw
      push_cast; linarith
    calc (s.card : ℝ) ≤ ((2 * (2 * w) + 1 : ℕ) : ℝ) ^ 4 := by exact_mod_cast h1
      _ ≤ (5 * (w : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) h2 4
      _ = 625 * (w : ℝ) ^ 4 := by ring
  calc ∑ z ∈ s, Gc z ^ 2 ≤ ∑ _z ∈ s, C ^ 2 / (w : ℝ) ^ 4 := Finset.sum_le_sum hpt
    _ = s.card * (C ^ 2 / (w : ℝ) ^ 4) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 625 * (w : ℝ) ^ 4 * (C ^ 2 / (w : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 625 * C ^ 2 := by field_simp

/-- **Uniform bubble doubling (P35-C16a (b)):** there is `C' > 0` such that on the infinite-bubble
branch `B(2 whi_j) ≤ C' · B(W_j)` for every block `j` (`C' = 2 + 625 C²`). -/
theorem exists_ivBubble4_two_adWhi_le :
    ∃ C' : ℝ, 0 < C' ∧ ∀ (_ : ¬ Summable fun z : Site 4 => Gc z ^ 2) (j : ℕ),
      ivBubble4 (2 * adWhi j) ≤ C' * adBub j := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_pointwise_le
  refine ⟨2 + 625 * C ^ 2, by positivity, fun hS j => ?_⟩
  have hw : 1 ≤ adWhi j := Nat.one_le_pow _ _ (by norm_num)
  have h1 := ivBubble4_two_mul_le hC.le hIR hw
  have h2 := ivBubble4_adWlo_add_one_le_adBub hS j
  have h3 := one_le_adBub hS j
  have h4 : ivBubble4 (adWhi j - 1) = adBub j + ivBubble4 (adWlo j - 1) := by
    unfold adBub; ring
  have h5 : ivBubble4 (adWlo j - 1) ≤ ivBubble4 (adWlo j) := ivBubble4_mono (by omega)
  have h6 : 0 ≤ C ^ 2 := sq_nonneg C
  nlinarith

end BubbleDoubling

/-! ## D. Glue and near-source crossings on any scales (#128, #139 generalised) -/

section GenericScales

open Classical in
/-- **Per-block glue on any shell `[rlo, rhi)` (#128's step 3, scale-free form).** For
`4 ≤ rlo`, `rlo⁴ ≤ rhi` and `2^t 2^j ≤ rlo`, with `C` the 4D infrared constant:
`Z_u[E^w_j ∧ no block hit] ≤ glueConst · C² · 2^{-t} 2^{-j} · Z_u[1]`. -/
theorem wInt_scaleShell_notHit_le {C : ℝ} (hC : 0 ≤ C)
    (hIR : ∀ (S : Finset (Site 4)) (x u : {v // v ∈ S}), u ≠ x →
      twoPt (graphS 4 S) (Ising.betaC 4) (unitEdgeCoupling (graphS 4 S)) x u ≤
        C / ((Finset.univ.sup fun i => (u.1 i - x.1 i).natAbs : ℕ) : ℝ) ^ 2)
    (n : ℕ) (x₁ x₂ x₃ x₄ u : {v // v ∈ boxFinset 4 n}) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (R j t : ℕ) (h4 : 4 ≤ rlo R j) (hpow : rlo R j ^ 4 ≤ rhi R j)
    (hlo2 : 2 ^ t * 2 ^ j ≤ rlo R j) :
    wInt (ivRW n x₁ x₂ x₃ x₄ u)
        (fun q => if ivWideShellEv b rlo rhi R n x₁ x₃ u j q ∧
            ¬ blockHit (fun k q => ivHit n x₁ x₃ u k q) (b R) j q
          then 1 else 0) ≤
      glueConst * C ^ 2 * ((1 / 2) ^ t * (1 / 2) ^ j) *
        wInt (ivRW n x₁ x₂ x₃ x₄ u) (fun _ => 1) := by
  have hgap : rlo R j + 1 < rhi R j := (add_one_lt_pow_four h4).trans_le hpow
  set r₁ := rlo R j with hr₁
  set r₂ := rhi R j with hr₂
  have hE := fun a c (ha : supDist u.1 a.1 = r₁) (hc : supDist u.1 c.1 + 1 = r₂) =>
    expectationJ_sphere_pair_le hC hIR n u a c hgap ha hc
  have hmain := wInt_wideShell_notHit_le n x₁ x₂ x₃ x₄ u b rlo rhi R j hgap _ hE
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_
    (wInt_nonneg (reRootedWeight_nonneg _ betaC_four_pos.le
      (fun e _ => unitEdgeCoupling_nonneg _ e) _ _ _ _ _ _ u) fun _ => zero_le_one))
  have hS₁ := card_supDist_sphere_le n u.1 r₁
  have hS₂ : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = r₂).card ≤ 8 * (2 * (r₂ - 1) + 1) ^ 3 := by
    rw [Finset.filter_congr (q := fun c => supDist u.1 c.1 = r₂ - 1) fun c _ => by omega]
    exact card_supDist_sphere_le n u.1 (r₂ - 1)
  have hr₁1 : (4 : ℝ) ≤ r₁ := by exact_mod_cast h4
  have hpowR : (r₁ : ℝ) ^ 4 ≤ r₂ := by exact_mod_cast hpow
  have hcast : ((r₂ - 1 - r₁ : ℕ) : ℝ) = (r₂ : ℝ) - 1 - r₁ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcast₂ : (((r₂ - 1 : ℕ) : ℝ)) = (r₂ : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hfac := glueFactor_le (C := C) hr₁1 hpowR
  have hcard : (((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u.1 a.1 = r₁).card *
      ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = r₂).card : ℕ) : ℝ)) ≤
      8 * (2 * (r₁ : ℝ) + 1) ^ 3 * (8 * (2 * ((r₂ : ℝ) - 1) + 1) ^ 3) := by
    rw [← hcast₂]
    exact_mod_cast Nat.mul_le_mul hS₁ hS₂
  have hE0 : 0 ≤ (C / ((r₂ - 1 - r₁ : ℕ) : ℝ) ^ 2) ^ 2 := sq_nonneg _
  have hlo : (1 : ℝ) / r₁ ≤ (1 / 2) ^ t * (1 / 2) ^ j := by
    have h2 : (2 : ℝ) ^ t * 2 ^ j ≤ r₁ := by exact_mod_cast hlo2
    calc (1 : ℝ) / r₁ ≤ 1 / ((2 : ℝ) ^ t * 2 ^ j) := one_div_le_one_div_of_le (by positivity) h2
      _ = (1 / 2) ^ t * (1 / 2) ^ j := by rw [one_div_pow, one_div_pow, one_div_mul_one_div]
  calc 2 * ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = r₁).card *
        ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun c => supDist u.1 c.1 + 1 = r₂).card : ℕ) : ℝ) *
        (C / ((r₂ - 1 - r₁ : ℕ) : ℝ) ^ 2) ^ 2
      ≤ 2 * (8 * (2 * (r₁ : ℝ) + 1) ^ 3 * (8 * (2 * ((r₂ : ℝ) - 1) + 1) ^ 3)) *
          (C / ((r₂ : ℝ) - 1 - r₁) ^ 2) ^ 2 := by
        rw [hcast] at hE0 ⊢
        exact mul_le_mul_of_nonneg_right (by linarith) hE0
    _ ≤ glueConst * C ^ 2 / r₁ := hfac
    _ = glueConst * C ^ 2 * (1 / r₁) := by ring
    _ ≤ glueConst * C ^ 2 * ((1 / 2) ^ t * (1 / 2) ^ j) :=
        mul_le_mul_of_nonneg_left hlo (mul_nonneg (by norm_num [glueConst]) (sq_nonneg C))

open Classical in
/-- **Unconditional block glue on any scales (#128 generalised).** If on every index of `T R`:
`4 ≤ rlo`, `rlo⁴ ≤ rhi` and `2^{t R} 2^j ≤ rlo`, then `InfVol4BlockGlue` holds for the wide shell
family with `γ R = K · 2^{-t R}`, `K = 2 glueConst C_IR² ≥ 0`. -/
theorem infVol4BlockGlue_of_scales (L : ℕ → ℕ) (T : ℕ → Finset ℕ) (b : ℕ → ℕ → Finset ℕ)
    (rlo rhi : ℕ → ℕ → ℕ) (t : ℕ → ℕ) (h4 : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j)
    (hpow : ∀ R, ∀ j ∈ T R, rlo R j ^ 4 ≤ rhi R j)
    (hlo : ∀ R, ∀ j ∈ T R, 2 ^ t R * 2 ^ j ≤ rlo R j) :
    ∃ K : ℝ, 0 ≤ K ∧
      InfVol4BlockGlue L T b (ivWideShellEv b rlo rhi) (fun R => K * (1 / 2) ^ t R) := by
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  refine ⟨2 * glueConst * C ^ 2, by unfold glueConst; positivity, ?_⟩
  refine Eventually.of_forall fun R x₁ x₂ x₃ x₄ _ =>
    Eventually.of_forall fun n h₁ h₂ h₃ h₄ => ?_
  set G := graphS 4 (boxFinset 4 n)
  have hJ : ∀ e ∈ G.edgeFinset, 0 ≤ unitEdgeCoupling G e := fun e _ =>
    unitEdgeCoupling_nonneg G e
  set X₁ : {v // v ∈ boxFinset 4 n} := ⟨x₁.1, h₁⟩
  set X₂ : {v // v ∈ boxFinset 4 n} := ⟨x₂.1, h₂⟩
  set X₃ : {v // v ∈ boxFinset 4 n} := ⟨x₃.1, h₃⟩
  set X₄ : {v // v ∈ boxFinset 4 n} := ⟨x₄.1, h₄⟩
  set Z : {v // v ∈ boxFinset 4 n} → ℝ := fun u => wInt (ivRW n X₁ X₂ X₃ X₄ u) (fun _ => 1)
  have hZ0 : ∀ u, 0 ≤ Z u := fun u => wInt_nonneg (reRootedWeight_nonneg G
    betaC_four_pos.le hJ _ _ _ _ _ _ u) fun _ => zero_le_one
  have hsumZ : ∑ u, Z u ≤ ivCard n X₁ X₂ X₃ X₄ :=
    sum_wInt_reRootedWeight_le G betaC_four_pos.le hJ _ ∅ _ ∅ X₁ X₃
  have hK0 : 0 ≤ glueConst * C ^ 2 := by unfold glueConst; positivity
  have hT : ∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) ≤
      2 * glueConst * C ^ 2 * (1 / 2) ^ t R := by
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    have h2 := sum_half_pow_le (T R)
    have hp : (0 : ℝ) ≤ (1 / 2) ^ t R := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h2 (mul_nonneg hK0 hp)]
  calc ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R, wInt (ivRW n X₁ X₂ X₃ X₄ u)
        (fun q => if ivWideShellEv b rlo rhi R n X₁ X₃ u j q ∧
            ¬ blockHit (fun k q => ivHit n X₁ X₃ u k q) (b R) j q
          then 1 else 0)
      ≤ ∑ u : {v // v ∈ boxFinset 4 n}, ∑ j ∈ T R,
          glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j) * Z u :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun j hj =>
          wInt_scaleShell_notHit_le hC.le hIR n X₁ X₂ X₃ X₄ u b rlo rhi R j (t R) (h4 R j hj)
            (hpow R j hj) (hlo R j hj)
    _ = (∑ j ∈ T R, glueConst * C ^ 2 * ((1 / 2) ^ t R * (1 / 2) ^ j)) * ∑ u, Z u := by
        rw [Finset.sum_mul_sum, Finset.sum_comm]
    _ ≤ (2 * glueConst * C ^ 2 * (1 / 2) ^ t R) * ivCard n X₁ X₂ X₃ X₄ :=
        mul_le_mul hT hsumZ (Finset.sum_nonneg fun u _ => hZ0 u)
          (by unfold glueConst; positivity)

/-- **Near-source two disjoint buffer crossings on any scales (#139 generalised, no
hypothesis).** If on every index of `T R`: `4 ≤ rlo ≤ ρin`, `4 ≤ ρin`, `ρin + 1 < ρout`,
`ρin⁴ ≤ ρout`, `rlo⁷ ≤ ρout`, `rlo ≤ R` and `2^{t R} ≤ rlo`, then #137's
`InfVol4NearBufferTwoDisjointCrossings` holds with `ε' R = K · 2^{-t R}`,
`K = 2²⁴ (C / c₄)² + glueConst · C²`. -/
theorem infVol4NearBufferTwoDisjointCrossings_of_scales (T : ℕ → Finset ℕ)
    (rlo ρin ρout : ℕ → ℕ → ℕ) (t : ℕ → ℕ)
    (hgaps : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ≤ ρin R j ∧ 4 ≤ ρin R j ∧
      ρin R j + 1 < ρout R j ∧ ρin R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j)
    (hR : ∀ R, ∀ j ∈ T R, rlo R j ≤ R) (hlo : ∀ R, ∀ j ∈ T R, 2 ^ t R ≤ rlo R j) :
    ∃ K : ℝ, 0 ≤ K ∧
      InfVol4NearBufferTwoDisjointCrossings T rlo ρin ρout fun R => K * (1 / 2) ^ t R := by
  classical
  obtain ⟨C, hC, hIR⟩ := ising4d_critical_box_pointwise_ir
  have hca : 0 < criticalAxisConst 4 := criticalAxisConst_pos (by norm_num)
  have hglue0 : 0 ≤ glueConst * C ^ 2 := by unfold glueConst; positivity
  set K := nearConstA C (criticalAxisConst 4) + glueConst * C ^ 2 with hKdef
  have hK0 : 0 ≤ K := add_nonneg (nearConstA_nonneg _ _) hglue0
  refine ⟨K, hK0, ?_⟩
  refine Eventually.of_forall fun R => ?_
  filter_upwards [freeCorr_box_ge_uniform (d := 4) betaC_four_pos.le (c := 1 / 2)
    (by norm_num) (3 * R)] with n hn j hj u x hxR hux
  obtain ⟨h4, hLH, hH4, hHO1, hHO, hLO⟩ := hgaps R j hj
  set r := rlo R j with hrdef
  set ρ := ρin R j with hρdef
  set s := ρout R j with hsdef
  -- the block lies inside `B_R`
  have hrR : r ≤ R := hR R j hj
  have hxM : x.1 ∈ boxFinset 4 (3 * R) := boxFinset_mono (by omega) hxR
  have huM : u.1 ∈ boxFinset 4 (3 * R) := by
    simp only [mem_boxFinset, mem_box] at hxR ⊢
    intro i
    have hi : (x.1 i - u.1 i).natAbs ≤ supDist u.1 x.1 :=
      Finset.le_sup (f := fun i => (x.1 i - u.1 i).natAbs) (Finset.mem_univ i)
    have hsub := Int.natAbs_sub_le (x.1 i) (x.1 i - u.1 i)
    rw [sub_sub_cancel] at hsub
    have := hxR i
    omega
  -- the lower bound `⟨σ_x σ_u⟩ ≥ ½ c₄ / (4 rlo)³`
  have hlow := expectationJ_pair_ge_axis (k := r) (by omega) hn x u hxM huM hux.le
  -- the two upper bounds
  have hA : ∀ b : {v // v ∈ boxFinset 4 n}, supDist u.1 b.1 + 1 = s →
      expectationJ (graphS 4 (boxFinset 4 n)) (Ising.betaC 4)
        (unitEdgeCoupling (graphS 4 (boxFinset 4 n))) (pairSrc x b) ≤
        C / ((s - 1 - r : ℕ) : ℝ) ^ 2 := by
    intro b hb
    have htri := supDist_le_add u.1 x.1 b.1
    have hbx : b ≠ x := fun h => by rw [h] at hb; omega
    exact expectationJ_le_of_supDist hC.le hIR n x b hbx (by omega) (by omega)
  have hB := fun a b (ha : supDist u.1 a.1 = ρ) (hb : supDist u.1 b.1 + 1 = s) =>
    expectationJ_sphere_pair_le hC.le hIR n u a b hHO1 ha hb
  -- the counting factors
  have hS₁ := card_supDist_sphere_le n u.1 ρ
  have hS₂ : ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card ≤ 8 * (2 * (s - 1) + 1) ^ 3 := by
    rw [Finset.filter_congr (q := fun c => supDist u.1 c.1 = s - 1) fun c _ => by omega]
    exact card_supDist_sphere_le n u.1 (s - 1)
  have hcastA : ((s - 1 - r : ℕ) : ℝ) = (s : ℝ) - 1 - r := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcastB : ((s - 1 - ρ : ℕ) : ℝ) = (s : ℝ) - 1 - ρ := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; norm_num
  have hcast₂ : (((s - 1 : ℕ) : ℝ)) = (s : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hr4 : (4 : ℝ) ≤ r := by exact_mod_cast h4
  have hρ4 : (4 : ℝ) ≤ ρ := by exact_mod_cast hH4
  have hr7 : (r : ℝ) ^ 7 ≤ s := by exact_mod_cast hLO
  have hρs : (ρ : ℝ) ^ 4 ≤ s := by exact_mod_cast hHO
  have hS₂R : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card : ℝ) ≤ 8 * (2 * ((s : ℝ) - 1) + 1) ^ 3 := by
    rw [← hcast₂]; exact_mod_cast hS₂
  have hKA : (((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun c => supDist u.1 c.1 + 1 = s).card : ℝ) * (C / ((s - 1 - r : ℕ) : ℝ) ^ 2) ^ 2 ≤
      nearConstA C (criticalAxisConst 4) / r *
        (1 / 2 * (criticalAxisConst 4 / (4 * (r : ℝ)) ^ 3)) ^ 2 := by
    rw [hcastA]
    exact (mul_le_mul_of_nonneg_right hS₂R (sq_nonneg _)).trans (nearFactor_le hca hr4 hr7)
  have hKB : ((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
      fun a => supDist u.1 a.1 = ρ).card *
      ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun c => supDist u.1 c.1 + 1 = s).card : ℕ) : ℝ) *
      (C / ((s - 1 - ρ : ℕ) : ℝ) ^ 2) ^ 2 ≤ glueConst * C ^ 2 / ρ := by
    have hcard : (((((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        fun a => supDist u.1 a.1 = ρ).card *
        ((Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
          fun c => supDist u.1 c.1 + 1 = s).card : ℕ) : ℝ)) ≤
        8 * (2 * (ρ : ℝ) + 1) ^ 3 * (8 * (2 * ((s : ℝ) - 1) + 1) ^ 3) := by
      rw [← hcast₂]
      exact_mod_cast Nat.mul_le_mul hS₁ hS₂
    have hfac := glueFactor_le (C := C) hρ4 hρs
    rw [hcastB]
    have hE0 : 0 ≤ (C / ((s : ℝ) - 1 - ρ) ^ 2) ^ 2 := sq_nonneg _
    have hP0 : 0 ≤ 8 * (2 * (ρ : ℝ) + 1) ^ 3 * (8 * (2 * ((s : ℝ) - 1) + 1) ^ 3) := by
      have : (0 : ℝ) ≤ 2 * ((s : ℝ) - 1) + 1 := by
        have : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
        linarith
      positivity
    nlinarith [mul_le_mul_of_nonneg_right hcard hE0, mul_nonneg hP0 hE0]
  have hmain := wInt_nearCross_le_mul n x u hHO1 (by positivity)
    (div_nonneg (nearConstA_nonneg _ _) (Nat.cast_nonneg r)) hlow hA hB hKA hKB
  refine hmain.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  -- `A / rlo + B / ρin ≤ (A + B) / rlo ≤ K 2^{-t}`
  have h2r : (2 : ℝ) ^ t R ≤ r := by exact_mod_cast hlo R j hj
  have hr0 : (0 : ℝ) < r := by linarith
  have hrρ : (r : ℝ) ≤ ρ := by exact_mod_cast hLH
  have hinv : (1 : ℝ) / r ≤ (1 / 2) ^ t R := by
    rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h2r
  have hB' : glueConst * C ^ 2 / ρ ≤ glueConst * C ^ 2 / r :=
    div_le_div_of_nonneg_left hglue0 hr0 hrρ
  have e1 : nearConstA C (criticalAxisConst 4) / r =
      nearConstA C (criticalAxisConst 4) * (1 / r) := by ring
  have e2 : glueConst * C ^ 2 / r = glueConst * C ^ 2 * (1 / r) := by ring
  calc nearConstA C (criticalAxisConst 4) / r + glueConst * C ^ 2 / ρ
      ≤ K * (1 / r) := by rw [hKdef, add_mul]; linarith
    _ ≤ K * (1 / 2) ^ t R := mul_le_mul_of_nonneg_left hinv hK0

end GenericScales

/-! ## E. The headline on any admissible scales -/

section GenericHeadline

open Classical in
/-- **Headline on any admissible block scales (#145's headline, scale-free).** Blocks `b R j`
of regular scales below `L(R) = ⌊R^{1/4}⌋`, pairwise disjoint on `T R` with `#T R → ∞`; shells
`[rlo, rhi)`, buffers `[rhi, ρout)` ordered (`ρout R j ≤ rlo R j'` for `j < j'`), with
`4 ≤ rlo`, `rlo⁴ ≤ rhi`, `rhi + 1 < ρout`, `rhi⁴ ≤ ρout`, `rlo⁷ ≤ ρout`, `rlo ≤ R` and
`2^{t R} 2^j ≤ rlo` (`t → ∞`) on `T R`; and monotone sub-radii `r R j i ∈ [rhi, ρout]`
(`i < M R`, `M → ∞`). Then #132's two wide moment Props at block scale `β > 0`, #125's bad-source
weight and the good-exterior ball bound at `0 < c₁ ≤ 1` with `Σ_{i < M R} (c₁ δ + ε) → 0` give
the 4D block-spin Wick limit and `m₂ → ∞`. Glue (#128) and near crossings (#139) are proved here
on these scales. -/
theorem adc_4d_block_wick_of_scales_momentSplit_of_goodBall
    {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ} {rlo rhi ρout : ℕ → ℕ → ℕ} {t M : ℕ → ℕ}
    {r : ℕ → ℕ → ℕ → ℕ}
    (hord : ∀ R j j', j < j' → ρout R j ≤ rlo R j')
    (hb : ∀ R, ∀ j ∈ T R, b R j ⊆ ivScaleSet (adL R))
    (hd : ∀ R, ((T R : Finset ℕ) : Set ℕ).PairwiseDisjoint (b R))
    (hTt : Tendsto (fun R => (T R).card) atTop atTop)
    (hgaps : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ^ 4 ≤ rhi R j ∧ rhi R j + 1 < ρout R j ∧
      rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j)
    (hρ : ∀ R j, rhi R j ≤ ρout R j) (hR : ∀ R, ∀ j ∈ T R, rlo R j ≤ R)
    (hlo : ∀ R, ∀ j ∈ T R, 2 ^ t R * 2 ^ j ≤ rlo R j) (ht : Tendsto t atTop atTop)
    (hrin : ∀ R j i, i < M R → rhi R j ≤ r R j i)
    (hrout : ∀ R j i, i < M R → r R j (i + 1) ≤ ρout R j)
    (hrmono : ∀ R j, Monotone (r R j)) (hMt : Tendsto M atTop atTop)
    {Good : IvGoodPoint} {β : ℕ → ℕ → ℝ} (hβ : ∀ R j, 0 < β R j) {c C c₁ : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn adL T b rlo rhi Good β c ηL)
    (hup : InfVol4WideSecondMomentUpperOn adL T b rlo rhi Good β C ηU)
    (hbad : InfVol4BadSourceWeight adL T Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  -- glue (#128) and near crossings (#139) on these scales
  obtain ⟨Kg, hKg, hglue⟩ := infVol4BlockGlue_of_scales adL T b rlo rhi t
    (fun R j hj => (hgaps R j hj).1) (fun R j hj => (hgaps R j hj).2.1) hlo
  have hgap' : ∀ R, ∀ j ∈ T R, 4 ≤ rlo R j ∧ rlo R j ≤ rhi R j ∧ 4 ≤ rhi R j ∧
      rhi R j + 1 < ρout R j ∧ rhi R j ^ 4 ≤ ρout R j ∧ rlo R j ^ 7 ≤ ρout R j := by
    intro R j hj
    obtain ⟨h4, hp, h1, h2, h3⟩ := hgaps R j hj
    have hle : rlo R j ≤ rhi R j :=
      (Nat.le_self_pow (by norm_num) _).trans hp
    exact ⟨h4, hle, h4.trans hle, h1, h2, h3⟩
  obtain ⟨Kn, hKn, hnear⟩ := infVol4NearBufferTwoDisjointCrossings_of_scales T rlo rhi ρout t
    hgap' hR fun R j hj => (Nat.le_mul_of_pos_right _ (by positivity)).trans (hlo R j hj)
  -- far crossings from the good-exterior merge bound (#145, #142)
  have hmerge := subAnnulusCondMergeD_of_goodBall (T := T) (ρout := ρout) (M := M) hc₁.le
    hrmono δ ε hε hgood
  have hcross := bufferTwoCrossings_of_subAnnulusCondMergeD hc₁.le hc₁₁ hrin hrout hmerge
  -- the moment ratio (#132)
  have hc₀ : 0 < min (c ^ 2 / C) 1 := lt_min (by positivity) one_pos
  have hon := wideMomentRatioOn_of_first_second hβ hc hC (min_le_left (c ^ 2 / C) 1) hlow hup
  -- the clean chain (#137)
  set c₀ := min (c ^ 2 / C) 1
  have hη : ∀ R, 0 ≤ ηL R + ηU R := fun R => add_nonneg (hηL R) (hηU R)
  have hηt : Tendsto (fun R => ηL R + ηU R) atTop (𝓝 0) := by simpa using hηLt.add hηUt
  set εf : ℕ → ℝ := fun R => (1 - c₁) ^ M R + ∑ i ∈ range (M R), (c₁ * δ R i + ε R i)
  have hεf : ∀ R, 0 ≤ εf R := fun R => add_nonneg (pow_nonneg (by linarith) _)
    (Finset.sum_nonneg fun i _ => add_nonneg (mul_nonneg hc₁.le (hδ R i)) (hε R i))
  have hεft : Tendsto εf atTop (𝓝 0) := tendsto_subMerge_eps hc₁ hc₁₁ hMt hδεt
  set εn : ℕ → ℝ := fun R => Kn * (1 / 2) ^ t R
  have hεn : ∀ R, 0 ≤ εn R := fun R => mul_nonneg hKn (by positivity)
  have hεnt : Tendsto εn atTop (𝓝 0) := tendsto_glue_error ht
  have hγ : ∀ R, 0 ≤ Kg * (1 / 2 : ℝ) ^ t R := fun R => mul_nonneg hKg (by positivity)
  have hγt : Tendsto (fun R => Kg * (1 / 2 : ℝ) ^ t R) atTop (𝓝 0) := tendsto_glue_error ht
  obtain ⟨Mc, ε₀, hM, hMct, hε₀, hε₀t, hcl⟩ := exists_reRootedClustering_of_blockEv_clean
    hord hb hd hTt hc₀ (min_le_right _ _)
    (fun R => mul_nonneg hc₀.le (add_nonneg (hη R) (hη' R)))
    (fun R => mul_nonneg zero_le_two (mul_nonneg (by norm_num) (add_nonneg (hεf R) (hεn R))))
    hγ (by simpa using (hηt.add hη't).const_mul c₀)
    (by simpa using ((hεft.add hεnt).const_mul 4).const_mul 2) hγt
    (evHitDeficit_of_wideMomentRatio hc₀.le (wideMomentRatio_of_on_of_bad hon hbad))
    (evOuterMixingClean_of_sumBoxMixingClean
      (ivWideShellEv_sumLocal (ρin := rhi) (fun R j _ => le_rfl)
        fun R j _ j' _ hjj' => hord R j j' hjj')
      (sumBoxMixingClean_of_singleCurrent hεf hεn (singleCurrentBoxMixing_of_twoCrossings hρ hcross)
        (nearSingleCurrentBoxMixing_of_twoCrossings hρ hnear))) hglue
  exact adc_4d_infinite_volume_block_wick_tendsto_zero_of_reRooted hM hε₀ hMct hε₀t hcl

end GenericHeadline

/-! ## F. The adaptive blocks, and the two-branch headline -/

section Adaptive

local notation "Gc" => freePhysTwoPoint 4 (Ising.betaC 4)

/-- **All scale inequalities on `T_adapt` (#128, #139, P35-C16a (b)):** for `j ∈ T_adapt(R)`,
`4 ≤ rlo_j`, `rlo_j⁴ ≤ rhi_j`, `rhi_j + 1 < ρout_j`, `rhi_j⁴ ≤ ρout_j`, `rlo_j⁷ ≤ ρout_j`,
`ρout_j ≤ L(R) ≤ R`, `ρout_j < rlo_{j+1}` and `2^{⌊J/2⌋} 2^j ≤ rlo_j`. -/
theorem adT_scales {R j : ℕ} (hj : j ∈ adT R) :
    4 ≤ adRlo j ∧ adRlo j ^ 4 ≤ adRhi j ∧ adRhi j + 1 < adOut j ∧ adRhi j ^ 4 ≤ adOut j ∧
      adRlo j ^ 7 ≤ adOut j ∧ adOut j ≤ adL R ∧ adL R ≤ R ∧ adOut j < adRlo (j + 1) ∧
      2 ^ (adJ R / 2) * 2 ^ j ≤ adRlo j :=
  ⟨four_le_adRlo j, adRlo_pow_four_le j, adRhi_add_one_lt j, adRhi_pow_four_le j,
    adRlo_pow_seven_le j, adOut_le_adL hj, adL_le R, adOut_lt_adRlo_succ j,
    two_pow_mul_le_adRlo (adT_ge hj)⟩

open Classical in
/-- **The infinite-bubble branch on the adaptive blocks.** If `Σ G² = ∞`: on the fixed block
sequence of `adA`/`adB` with `T_adapt(R) = [⌊J/2⌋, J)`, the two wide moment Props at block scale
`β R j = B(W_j)` (`≥ 1`), the bad-source weight and the good-exterior ball bound on the nested
sub-annuli `t_i = min (rhi_j^{4^i}) ρout_j`, `i < M(R) = ⌊J/2⌋ + 2`, give the 4D block-spin
Wick limit and `m₂ → ∞`. -/
theorem adc_4d_block_wick_adaptive_of_momentSplit_of_goodBall
    (hS : ¬ Summable fun z : Site 4 => Gc z ^ 2)
    {Good : IvGoodPoint} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : InfVol4WideFirstMomentLowerOn adL adT (fun R j => adBlock (adL R) j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : InfVol4WideSecondMomentUpperOn adL adT (fun R j => adBlock (adL R) j)
      (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : InfVol4BadSourceWeight adL adT Good η')
    (hgood : ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_of_scales_momentSplit_of_goodBall (T := adT)
    (b := fun R j => adBlock (adL R) j) (rlo := fun _ j => adRlo j) (rhi := fun _ j => adRhi j)
    (ρout := fun _ j => adOut j) (t := fun R => adJ R / 2) (M := adSubM)
    (r := fun _ j i => adSubR j i)
    (fun _ _ _ h => adOut_le_adRlo h) (fun _ j _ => adBlock_subset _ j)
    (fun _ => adBlock_disjoint _ _) tendsto_card_adT
    (fun _ j _ => ⟨four_le_adRlo j, adRlo_pow_four_le j, adRhi_add_one_lt j,
      adRhi_pow_four_le j, adRlo_pow_seven_le j⟩)
    (fun _ j => adRhi_le_adOut j)
    (fun R j hj => ((adRlo_le_adRhi j).trans (adRhi_le_adOut j)).trans
      ((adOut_le_adL hj).trans (adL_le R)))
    (fun _ _ hj => two_pow_mul_le_adRlo (adT_ge hj)) tendsto_adJ_half
    (fun _ j i _ => adRhi_le_adSubR j i) (fun _ j i _ => adSubR_le_adOut j (i + 1))
    (fun _ j => adSubR_mono j) tendsto_adSubM
    (fun _ j => lt_of_lt_of_le one_pos (one_le_adBub hS j)) hc hC hc₁ hc₁₁ hηL hηU hη'
    hηLt hηUt hη't δ ε hδ hε hδεt hlow hup hbad hgood

open Classical in
/-- **The two-branch 4D critical block-Wick theorem (P35-C16a (c)).** By cases on
`Summable (fun z => G(z)²)`:

* summable (finite bubble): #146's `adc_4d_block_wick_of_summable_bubble`, no hypothesis;
* not summable (infinite bubble): `adc_4d_block_wick_adaptive_of_momentSplit_of_goodBall` on the
  adaptive bubble-doubling blocks.

Every hypothesis below is used only on the infinite-bubble branch, and is stated under
`¬ Summable`: the two wide moment Props at block scale `β R j = B(W_j)`, the bad-source weight and
the good-exterior ball merge bound on `T_adapt`. -/
theorem adc_4d_block_wick_two_branch
    {Good : IvGoodPoint} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hc₁₁ : c₁ ≤ 1)
    {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R)
    (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0))
    (δ ε : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i) (hε : ∀ R i, 0 ≤ ε R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + ε R i)) atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLowerOn adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpperOn adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BadSourceWeight adL adT Good η')
    (hgood : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ adT R, ∀ u x : {v // v ∈ boxFinset 4 n},
      adOut j ≤ supDist u.1 x.1 → ∀ i < adSubM R,
        ∃ GoodExt : IvExtPair n u (adSubR j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (adSubR j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (adSubR j) i (b.1.1, b.2.1) then 1 else 0) +
                ε R i * wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (adSubR j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (adSubR j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop := by
  by_cases hS : Summable fun z : Site 4 => Gc z ^ 2
  · exact adc_4d_block_wick_of_summable_bubble hS
  · exact adc_4d_block_wick_adaptive_of_momentSplit_of_goodBall hS hc hC hc₁ hc₁₁ hηL hηU hη'
      hηLt hηUt hη't δ ε hδ hε hδεt (hlow hS) (hup hS) (hbad hS) (hgood hS)

end Adaptive

end Triviality
end Ising
end StatMech
