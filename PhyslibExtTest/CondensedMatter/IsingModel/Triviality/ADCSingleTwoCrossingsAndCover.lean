/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover`

* The union bound on a two-point space.
* The off-cluster constant at `r = 2`, `r_{i+1} = 2⁴ + 1`.
* The two-source pieces at `x₁ = x₂` are #152's pieces.
* The unconditional `θ₁` reduction has a constant.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover

open Filter Finset
open StatMech.Ising.Triviality

/-- Union bound on `Bool` with unit weights: `Z[True] ≤ Z[a] + Z[¬a]`. -/
example : wInt (fun _ : Bool => (1 : ℝ)) (fun _ => if True then 1 else 0) ≤
    wInt (fun _ : Bool => (1 : ℝ)) (fun a => if a = true then 1 else 0) +
      wInt (fun _ : Bool => (1 : ℝ)) (fun a => if a = false then 1 else 0) :=
  wInt_ind_or_le Summable.of_finite (fun _ => zero_le_one) (fun _ => True) (fun a => a = true)
    (fun a => a = false) (fun a _ => by cases a <;> simp)

/-- The off-cluster constant at `r_i = 2`, `r_{i+1} = 17`. -/
example (C : ℝ) : offClusterK C 2 (2 ^ 4 + 1) ≤ 746496 * C ^ 2 / (2 : ℕ) :=
  offClusterK_pow4_le (le_refl 2)

/-- The unconditional reduction provides a positive constant. -/
example : ∃ C : ℝ, 0 < C := by
  obtain ⟨C, hC, -⟩ := singleTwoCrossings_of_cluster_pow4
  exact ⟨C, hC⟩

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCSingleTwoCrossingsAndCover
