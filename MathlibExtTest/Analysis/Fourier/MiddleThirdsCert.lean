/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.MiddleThirdsCert
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Fourier.DiscreteCantorFUP MathlibExt.Analysis.Fourier.MiddleThirdsCert

/-! ### Depth two -/

/-- `‖B₂‖² ≤ 4/5` for the middle-thirds set. -/
example : FUPBound (3 ^ 2) (cantor 3 {0, 2} 2) (cantor 3 {0, 2} 2) (4 / 5) :=
  middleThirds_depth_two_cert

/-- The new constant is below the row-sum constant `14/15`. -/
example : FUPBound (3 ^ 2) (cantor 3 {0, 2} 2) (cantor 3 {0, 2} 2) (14 / 15) :=
  middleThirds_depth_two_cert.mono (by norm_num)

/-- A phase error, `|e^{-2π i/9} - (383/500 - 643/1000 i)| ≤ 1/1000`. -/
example : ‖zz 1 - qc 1‖ ≤ 1 / 1000 := norm_zz_sub_qc_le (by norm_num)

/-! ### All depths -/

/-- `‖B_4‖² ≤ 16/25`. -/
example : FUPBound (3 ^ 4) (cantor 3 {0, 2} 4) (cantor 3 {0, 2} 4) (16 / 25) := by
  have h := middleThirds_fup_pow_cert 4
  norm_num at h
  exact h

example (k : ℕ) :
    FUPBound (3 ^ k) (cantor 3 {0, 2} k) (cantor 3 {0, 2} k)
      (5 / 4 * ((3 ^ k : ℕ) : ℝ) ^ (-(2 * betaThreeCert))) :=
  middleThirds_fup_cert k

example : betaThree < betaThreeCert := betaThree_lt_betaThreeCert

example : 0 < betaThreeCert := betaThreeCert_pos

/--
info: 'MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_depth_two_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_depth_two_cert

/--
info: 'MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_fup_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_fup_cert

/--
info: 'MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_fup_cert_matrix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Fourier.MiddleThirdsCert.middleThirds_fup_cert_matrix
