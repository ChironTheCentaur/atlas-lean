/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing`

* The deterministic merge decomposition and its weighted union bound.
* `InfVol4BallMergePieces` gives #145's good-exterior bound.
* With every point good, the block-summed bad weight vanishes and its Prop holds with `η' = 0`.
* The infinite-volume form of the bad weight gives the box form.
* The two-branch block-summed headline from the merge pieces.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing

open Filter Finset
open scoped Topology
open StatMech.Ising.Triviality StatMech.Sharpness StatMech.Sharpness.FluxEdgeCopy
open StatMech.Ising StatMech.Lattice

local notation "Gc" => StatMech.Ising.Triviality.freePhysTwoPoint 4 (StatMech.Ising.betaC 4)

/-- The weighted union bound on a two-point space. -/
example : wInt (fun _ : Bool => (1 : ℝ)) (fun ω => if ω = true then 1 else 0) ≤
    wInt (fun _ : Bool => (1 : ℝ)) (fun ω => if ω = true then 1 else 0) +
      wInt (fun _ : Bool => (1 : ℝ)) (fun _ => if ¬ True then 1 else 0) +
      wInt (fun _ : Bool => (1 : ℝ)) (fun _ => if ¬ True then 1 else 0) +
      wInt (fun _ : Bool => (1 : ℝ)) (fun _ => if ¬ True then 1 else 0) :=
  wInt_ind_le_of_decomp ((hasSum_fintype _).summable) (fun _ => zero_le_one)
    (fun _ => True) (fun _ => True) (fun ω => ω = true) (fun _ => True) (fun ω => ω = true)
    fun _ _ _ h _ => h

open Classical in
/-- The merge pieces give #145's good-exterior ball bound with slack `ε₁ + ε₂`. -/
example {T : ℕ → Finset ℕ} {ρout : ℕ → ℕ → ℕ} {M : ℕ → ℕ} {r : ℕ → ℕ → ℕ → ℕ} {c₁ : ℝ}
    {δ ε₁ ε₂ : ℕ → ℕ → ℝ} (h : InfVol4BallMergePieces T ρout M r c₁ δ ε₁ ε₂) :
    ∀ᶠ R in atTop, ∀ᶠ n : ℕ in atTop, ∀ j ∈ T R, ∀ u x : {v // v ∈ boxFinset 4 n},
      ρout R j ≤ supDist u.1 x.1 → ∀ i < M R,
        ∃ GoodExt : IvExtPair n u (r R j (i + 1)) → Prop,
          (∀ a, GoodExt a →
            c₁ * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
              wInt (ivBallW n x u (r R j (i + 1)) a)
                  (fun b => if ivSubMergeD n u (r R j) i (b.1.1, b.2.1) then 1 else 0) +
                (ε₁ R i + ε₂ R i) * wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1)) ∧
          ∑' a, ivExtW n u (r R j (i + 1)) a * (if GoodExt a then 0 else 1) *
              wInt (ivBallW n x u (r R j (i + 1)) a) (fun _ => 1) ≤
            δ R i * wInt (ivSingleW n x u) (fun _ => 1) ^ 2 :=
  goodBall_of_ballMergePieces h

/-- With every point good, the bad tree weight is `0`. -/
example (R n : ℕ) (x₁ x₂ x₃ x₄ : Site 4) :
    ivBadTree5 (fun _ _ _ _ _ _ _ => True) R n x₁ x₂ x₃ x₄ = 0 := by
  simp [ivBadTree5]

/-- With every point good, the block-summed bad weight Prop holds with `η' = 0`. -/
example (L : ℕ → ℕ) : InfVol4BlockBadWeight5 L (fun _ _ _ _ _ _ _ => True) (fun _ => 0) :=
  Eventually.of_forall fun R => Eventually.of_forall fun n => by simp [ivBadTree5]

open Classical in
/-- The infinite-volume bad weight gives the box form. -/
example {L : ℕ → ℕ} {Good : (R : ℕ) → (x₁ x₂ x₃ x₄ u : Site 4) → Prop} {η' : ℕ → ℝ}
    (h : ∀ᶠ R in atTop,
      ∑ x₁ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₂ : {v // v ∈ boxFinset 4 (2 * R)},
        ∑ x₃ : {v // v ∈ boxFinset 4 (2 * R)}, ∑ x₄ : {v // v ∈ boxFinset 4 (2 * R)},
          (if IvSeparated4 (L R) x₁.1 x₂.1 x₃.1 x₄.1 then
            ∑' u, (if Good R x₁.1 x₂.1 x₃.1 x₄.1 u then 0 else ivTreeTerm x₁.1 x₂.1 x₃.1 x₄.1 u)
            else 0) ≤
        η' R * ivBlockM2 R ^ 2) :
    InfVol4BlockBadWeight5 L (fun R _ => Good R) η' :=
  blockBadWeight5_of_ivTree h

/-- The box two-point function is at most the infinite-volume one. -/
example (n : ℕ) (a b : Site 4) : ivCorrT n a b ≤ Gc (b - a) := ivCorrT_le_Gc n a b

/-- The two-branch block-summed theorem from the merge pieces. -/
example {Good : IvGoodPoint5} {c C c₁ : ℝ} (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁)
    (hc₁₁ : c₁ ≤ 1) {ηL ηU η' : ℕ → ℝ} (hηL : ∀ R, 0 ≤ ηL R) (hηU : ∀ R, 0 ≤ ηU R)
    (hη' : ∀ R, 0 ≤ η' R) (hηLt : Tendsto ηL atTop (𝓝 0)) (hηUt : Tendsto ηU atTop (𝓝 0))
    (hη't : Tendsto η' atTop (𝓝 0)) (δ ε₁ ε₂ : ℕ → ℕ → ℝ) (hδ : ∀ R i, 0 ≤ δ R i)
    (hε₁ : ∀ R i, 0 ≤ ε₁ R i) (hε₂ : ∀ R i, 0 ≤ ε₂ R i)
    (hδεt : Tendsto (fun R => ∑ i ∈ range (adSubM R), (c₁ * δ R i + (ε₁ R i + ε₂ R i)))
      atTop (𝓝 0))
    (hlow : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideFirstMomentLower5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) c ηL)
    (hup : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4WideSecondMomentUpper5 adL adT (fun R j => adBlock (adL R) j)
        (fun _ j => adRlo j) (fun _ j => adRhi j) Good (fun _ j => adBub j) C ηU)
    (hbad : ¬ (Summable fun z : Site 4 => Gc z ^ 2) → InfVol4BlockBadWeight5 adL Good η')
    (hpieces : ¬ (Summable fun z : Site 4 => Gc z ^ 2) →
      InfVol4BallMergePieces adT (fun _ j => adOut j) adSubM (fun _ j i => adSubR j i) c₁ δ ε₁ ε₂) :
    Tendsto (fun R => (3 * ivBlockM2 R ^ 2 - ivBlockM4 R) / ivBlockM2 R ^ 2) atTop (𝓝 0) ∧
      Tendsto ivBlockM2 atTop atTop :=
  adc_4d_block_wick_two_branch_summed5_of_mergePieces hc hC hc₁ hc₁₁ hηL hηU hη' hηLt hηUt hη't
    δ ε₁ ε₂ hδ hε₁ hε₂ hδεt hlow hup hbad hpieces

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCBallMergeMixing
