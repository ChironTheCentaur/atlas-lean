/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels

namespace MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFourKernels

open Complex Real
open UpperHalfPlane hiding I
open MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels

/-! ### Concrete checks on the dimension-24 plus-sector CKMRV kernel laws -/

example (τ z : ℍ) : PhiPlus (ModularGroup.S • τ) z = -(τ : ℂ) ^ 12 * PhiPlus τ z :=
  PhiPlus_tau_S_smul τ z

example (τ z : ℍ) : PhiPlus ((1 : ℝ) +ᵥ τ) z = PhiPlus τ z + π * I * BPlusKer τ z :=
  PhiPlus_tau_vadd_one τ z

example (τ w : ℍ) :
    g3Plus τ ((1 : ℝ) +ᵥ w) + g3Plus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Plus τ w = 2 * PhiPlus τ w :=
  g3Plus_second_diff τ w

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_tau_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_tau_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiPlus_z_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiPlus_z_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.omega_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms omega_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_eq_quad'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_eq_quad

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_second_diff'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_second_diff

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Plus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Plus_tau_S_smul

/-! ### Concrete checks on the dimension-24 minus-sector CKMRV kernel laws -/

example (τ w : ℍ) : PhiMinus (ModularGroup.S • τ) w = (τ : ℂ) ^ 12 * PhiMinus τ w :=
  PhiMinus_tau_S_smul τ w

example (τ w : ℍ) : PhiMinus ((1 : ℝ) +ᵥ τ) w = PhiMinus τ w + π * I * BMinusKer τ w :=
  PhiMinus_tau_vadd_one τ w

example (τ w : ℍ) : PhiMinus τ ((1 : ℝ) +ᵥ w) = -PhiMinus τ w :=
  PhiMinus_z_vadd_one τ w

example (τ w : ℍ) :
    g3Minus τ ((1 : ℝ) +ᵥ w) + g3Minus τ ((-1 : ℝ) +ᵥ w) - 2 * g3Minus τ w = 2 * PhiMinus τ w :=
  g3Minus_second_diff τ w

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_tau_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_tau_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.PhiMinus_z_vadd_one'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PhiMinus_z_vadd_one

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_eq'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_eq

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_tau_S_smul'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_tau_S_smul

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVDimTwentyFourKernels.g3Minus_second_diff'
  depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms g3Minus_second_diff

end MathlibExtTest.Analysis.Fourier.CKMRVDimTwentyFourKernels
