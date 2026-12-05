/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.DiscreteCantorFUP
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Fourier.DiscreteCantorFUP
open scoped Matrix

/-! ### Discrete Cantor sets -/

/-- Depth-two base-5 Cantor set with digits `{0, 2}`. -/
example : cantor 5 {0, 2} 2 = {0, 2, 10, 12} := by decide

/-- Depth-three middle-thirds Cantor set. -/
example : cantor 3 {0, 2} 3 = {0, 2, 6, 8, 18, 20, 24, 26} := by decide

/-- Digit splitting at depths `1 + 1`. -/
example : cantor 3 {0, 2} 2 = (cantor 3 {0, 2} 1 ×ˢ cantor 3 {0, 2} 1).image
    fun p => p.1 + 3 ^ 1 * p.2 :=
  cantor_add 3 {0, 2} 1 1

/-! ### Submultiplicativity -/

/-- `‖B_3‖² ≤ (14/15)·1` for the middle-thirds set, from depths `2` and `1`. -/
example : FUPBound (3 ^ (2 + 1)) (cantor 3 {0, 2} (2 + 1)) (cantor 3 {0, 2} (2 + 1))
    (14 / 15 * 1) :=
  cantorFUP_add (by norm_num) (by decide) (by norm_num) middleThirds_depth_two
    middleThirds_depth_one

/-- `‖B_2‖² ≤ ((5 + √5)/10)^2` for base 5, digits `{0, 2}`. -/
example : FUPBound (5 ^ 2) (cantor 5 {0, 2} 2) (cantor 5 {0, 2} 2) (((5 + √5) / 10) ^ 2) :=
  fivePair_fup_pow 2

/-! ### Headline bounds -/

example (n : ℕ) (v : Fin (5 ^ n) → ℂ) :
    ∑ l, ‖(restrictedDFT (5 ^ n) (cantor 5 {0, 2} n) (cantor 5 {0, 2} n) *ᵥ v) l‖ ^ 2 ≤
      ((5 ^ n : ℕ) : ℝ) ^ (-(2 * betaFive)) * ∑ l, ‖v l‖ ^ 2 :=
  fivePair_fup_matrix n v

example : 1 / 2 - Real.log 2 / Real.log 5 < betaFive := fivePair_beta_gt_trivial

example (k : ℕ) (v : Fin (3 ^ k) → ℂ) :
    ∑ l, ‖(restrictedDFT (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k) *ᵥ v) l‖ ^ 2 ≤
      15 / 14 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThree)) * ∑ l, ‖v l‖ ^ 2 :=
  middleThirds_fup_matrix k v

example : 0 < betaThree := betaThree_pos

#print axioms MathlibExt.Analysis.Fourier.DiscreteCantorFUP.cantorFUP_add
#print axioms MathlibExt.Analysis.Fourier.DiscreteCantorFUP.fivePair_fup_matrix
#print axioms MathlibExt.Analysis.Fourier.DiscreteCantorFUP.fivePair_beta_gt_trivial
#print axioms MathlibExt.Analysis.Fourier.DiscreteCantorFUP.middleThirds_fup_matrix
#print axioms MathlibExt.Analysis.Fourier.DiscreteCantorFUP.betaThree_pos
