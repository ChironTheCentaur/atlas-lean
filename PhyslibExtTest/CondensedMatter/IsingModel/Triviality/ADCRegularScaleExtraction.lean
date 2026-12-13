/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScaleExtraction
public import Mathlib

/-!
# Tests for `PhyslibExt.CondensedMatter.IsingModel.Triviality.ADCRegularScaleExtraction`

* The contraction `ψ` on sample integers, and its tag recovering the input.
* Infinite-volume doubling at the first admissible scale `R = 2`.
* The pigeonhole lemma on the sequence `u_k = 4ᵏ` with `A = 2`: no scale is regular there.
* `hdbl` and `Box4FreeBCComparison` imply each other.
-/

@[expose] public section

namespace PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRegularScaleExtraction

open StatMech.Ising.Triviality StatMech.Lattice Filter
open StatMech.Ising (boxFinset betaC)

example : rseContract 37 = 5 := by decide
example : rseContract (-37) = 5 := by decide
example : rseContract 8 = 0 := by decide
example : rseContract 16 = 2 := by decide

-- ψ forgets the sign and `|n| mod 16`, and nothing else.
example : rseContract 37 = rseContract (-37) ∧ rseTag 37 ≠ rseTag (-37) := by decide

example : ∑ z ∈ boxFinset 4 8, StatMech.Ising.Triviality.freePhysTwoPoint 4 (betaC 4) z ≤
    (32 : ℝ) ^ 4 * ∑ z ∈ boxFinset 4 2,
      StatMech.Ising.Triviality.freePhysTwoPoint 4 (betaC 4) z :=
  ising4d_critical_ball_doubling (R := 2) le_rfl

-- With `u_k = 4ᵏ` and `A = 2` every scale is irregular, and the pigeonhole bound reads
-- `2^N ≤ 4^N`.
example (N : ℕ) :
    (2 : ℝ) ^ ((Finset.range N).filter
      (fun k => 2 * (4 : ℝ) ^ k < (4 : ℝ) ^ (k + 1))).card * (4 : ℝ) ^ 0 ≤ (4 : ℝ) ^ N :=
  regular_scale_pigeonhole (fun k => (4 : ℝ) ^ k)
    (fun k => pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (by norm_num) N

example (h : Box4FreeBCComparison) : Box4FreeBCComparison :=
  hdbl_iff_box4FreeBCComparison.mp (hdbl_iff_box4FreeBCComparison.mpr h)

example : ∃ N₀ : ℕ, ∀ N : ℕ,
      2 * ((Finset.range N).filter (fun k =>
          256 * ∑ z ∈ boxFinset 4 (4 ^ k),
              StatMech.Sharpness.corrOriginInner 4 (betaC 4) (boxFinset 4 (4 ^ k)) z <
            ∑ z ∈ boxFinset 4 (4 ^ (k + 1)),
              StatMech.Sharpness.corrOriginInner 4 (betaC 4)
                (boxFinset 4 (4 ^ (k + 1))) z)).card ≤ N + N₀ :=
  box4_free_regular_scales

end PhyslibExtTest.CondensedMatter.IsingModel.Triviality.ADCRegularScaleExtraction
