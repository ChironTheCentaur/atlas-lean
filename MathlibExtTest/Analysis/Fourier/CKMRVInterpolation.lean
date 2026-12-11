/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVInterpolation

@[expose] public section

namespace MathlibExtTest.Analysis.Fourier.CKMRVInterpolation

open MathlibExt.Analysis.Fourier.RadialSchwartzInterpPrelim
open MathlibExt.Analysis.Fourier.CKMRVInterpolation

/-! The assembly in the two CKMRV cases, `(n, k₀) = (8, 1)` and `(24, 2)`. -/

example (h8 : CKMRV 8 1) (h24 : CKMRV 24 2) : CKMRV 8 1 ∧ CKMRV 24 2 :=
  ckmrv_interpolation_of h8 h24

example (h24 : CKMRV 24 2) : CKMRV 8 1 ∧ CKMRV 24 2 :=
  ckmrv_interpolation_of_dimTwentyFour h24

example (h : CKMRV 8 1 ∧ CKMRV 24 2) : Function.Bijective (forwardMap 24 2) :=
  (ckmrv_interpolation_iff_bijective.mp h).2

example (h : CKMRV 24 2) (f : RadialSchwartz 24) :
    (samplingEquiv h f).1 = coeffs 24 2 f.1 := by
  simp

example : CKMRV 8 1 ∧ CKMRV 24 2 := ckmrv_interpolation

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.ckmrv_interpolation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ckmrv_interpolation

/-- info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.ckmrv_interpolation_of' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ckmrv_interpolation_of

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.ckmrv_interpolation_of_dimTwentyFour'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ckmrv_interpolation_of_dimTwentyFour

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.ckmrv_interpolation_iff_bijective' depends
on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ckmrv_interpolation_iff_bijective

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.eq_of_coeffs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_coeffs_eq

/--
info: 'MathlibExt.Analysis.Fourier.CKMRVInterpolation.exists_coeffs_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_coeffs_eq

end MathlibExtTest.Analysis.Fourier.CKMRVInterpolation
