/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment`

* The finite-bubble headline, its pointwise ratio bound and `χ(R)/R² → 0`.
* Box-shift monotonicity, doubling and the wrap at a concrete radius.
* The exact double bubble in infinite volume and in the box.
* The re-rooted second moment and the switching symmetry.
* The fixed-`c₀` implication.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment

open Filter
open scoped Topology
open StatMech.Ising.Triviality StatMech.Sharpness
open StatMech.Ising StatMech.Lattice

local notation "Gc" => StatMech.Ising.Triviality.freePhysTwoPoint 4 (StatMech.Ising.betaC 4)

example (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) :=
  (adc_4d_block_wick_of_summable_bubble hS).1

example (hS : Summable fun z : Site 4 => Gc z ^ 2) : Tendsto ivBlockM2 atTop atTop :=
  (adc_4d_block_wick_of_summable_bubble hS).2

/-- The pointwise bound at `R = 1`. -/
example (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    (3 * ivBlockM2 1 ^ 2 - ivBlockM4 1) / ivBlockM2 1 ^ 2 ≤
      131072 * ((ivBallChi (2 * 1) / (2 * (1 : ℕ) + 1 : ℝ) ^ 2) ^ 2 + ivBubbleTail (2 * 1)) :=
  ivBlock_wick_ratio_le hS le_rfl

example (hS : Summable fun z : Site 4 => Gc z ^ 2) :
    Tendsto (fun R : ℕ => ivBallChi R / (R : ℝ) ^ 2) atTop (𝓝 0) :=
  tendsto_ivBallChi_div_sq hS

example (hS : Summable fun z : Site 4 => Gc z ^ 2) : Tendsto ivBubbleTail atTop (𝓝 0) :=
  tendsto_ivBubbleTail hS

example (u : Site 4) : ∑ x ∈ boxFinset 4 3, Gc (x + u) ≤ ivBallChi 3 :=
  sum_box_translate_le 3 u

example : ivBallChi (2 * 5) ≤ 16 * ivBallChi 5 := ivBallChi_two_mul_le 5

example (R : ℕ) (u : Site 4) : ivRow R u ≤ ivBallChi (2 * R) := ivRow_le_ivBallChi R u

/-- The wrap fixes the box: at `R = 2` the point `(1, -2, 0, 2)` is unchanged. -/
example : boxWrap 2 ![1, -2, 0, 2] = ![1, -2, 0, 2] := by
  funext k
  fin_cases k <;> decide

/-- The wrap folds `t = 3` onto `-2` at `R = 2`. -/
example : boxWrap 2 ![3, 0, 0, 0] 0 = -2 := by decide

example (u : Site 4) (A : Finset (Site 4)) (r₁ r₂ : ℕ)
    (hA : ∀ v ∈ A, r₁ ≤ supDist u v ∧ supDist u v < r₂) :
    ∑ v ∈ A, ∑ v' ∈ A, Gc (v - u) ^ 2 * Gc (v' - v) ^ 2 ≤
      (∑ v ∈ A, Gc (v - u) ^ 2) * ivBubble4 (2 * r₂) :=
  iv_wide_double_bubble_le u A r₁ r₂ hA

example (n : ℕ) (v : {v // v ∈ boxFinset 4 n}) (L : ℕ) : box4Bubble n v L ≤ ivBubble4 L :=
  box4Bubble_le_ivBubble4 n v L

example (n : ℕ) (u : {v // v ∈ boxFinset 4 n}) (r₁ r₂ : ℕ) :
    ∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
      ∑ v' ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂),
        box4G n u v ^ 2 * box4G n v v' ^ 2 ≤
      (∑ v ∈ (Finset.univ : Finset {v // v ∈ boxFinset 4 n}).filter
        (fun v => r₁ ≤ supDist u.1 v.1 ∧ supDist u.1 v.1 < r₂), box4G n u v ^ 2) *
        ivBubble4 (2 * r₂) :=
  (box4_wide_double_bubble_le_bubble n u r₁ r₂).2

section FiniteGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

open Classical in
example {β : ℝ} (hβ : 0 ≤ β) {J : Sym2 V → ℝ} (hJ : ∀ e ∈ G.edgeFinset, 0 ≤ J e)
    (x₁ x₂ x₃ x₄ u : V) (W : Finset V) :
    wInt (reRootedWeight G β J (pairSrc x₁ x₂) ∅ (pairSrc x₃ x₄) ∅ x₁ x₃ u)
        (fun q => pairConnCount G W u (pairSum G q.1) (pairSum G q.2) ^ 2) =
      ∑ v ∈ W, ∑ v' ∈ W,
        doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') *
          doubleCurrentEventSum G β J (pairSrc x₃ u) (pairSrc u x₄)
            (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') :=
  wInt_reRooted_pairConnCount_sq_eq G hβ hJ x₁ x₂ x₃ x₄ u W

open Classical in
example (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ u v v' : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') =
      doubleCurrentEventSum G β J (pairSrc x₁ v) (pairSrc v x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v') :=
  doubleCurrentEventSum_twoVertex_reroot G β J x₁ x₂ u v v'

open Classical in
/-- The degenerate case `v' = v` of the switching symmetry. -/
example (β : ℝ) (J : Sym2 V → ℝ) (x₁ x₂ u v : V) :
    doubleCurrentEventSum G β J (pairSrc x₁ u) (pairSrc u x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v) =
      doubleCurrentEventSum G β J (pairSrc x₁ v) (pairSrc v x₂)
        (fun m => CurrentConnected G m u v ∧ CurrentConnected G m u v) :=
  doubleCurrentEventSum_twoVertex_reroot G β J x₁ x₂ u v v

end FiniteGraph

example {L : ℕ → ℕ} {T : ℕ → Finset ℕ} {b : ℕ → ℕ → Finset ℕ} {rlo rhi : ℕ → ℕ → ℕ}
    {c₀ : ℝ} {η : ℕ → ℝ} (h : InfVol4WideMomentRatio L T b rlo rhi c₀ η) :
    InfVol4WideFirstMomentLowerOn L T b rlo rhi (fun _ _ _ _ _ _ => True) (fun _ _ => 1) c₀ η :=
  wideFirstMomentLowerOn_of_wideMomentRatio h

/-- The abstract implication on a two-point space with `X = (0, 2)`. -/
example (c₀ : ℝ) :
    firstMomentBad (fun _ : Bool => (1 : ℝ)) (fun ω => if ω then 2 else 0) c₀ ≤
      momentRatioBad (fun _ : Bool => (1 : ℝ)) (fun ω => if ω then 2 else 0) c₀ :=
  firstMomentBad_le_momentRatioBad (fun _ => zero_le_one) (fun ω => by split_ifs <;> norm_num)
    (fun ω => by split_ifs <;> norm_num) (Summable.of_finite) c₀

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBubbleFiniteBranchAndSecondMoment
