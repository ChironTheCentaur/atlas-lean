/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH

/-!
# Tests for `MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH`
-/

open MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH.continuous_poissonExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_poissonExt

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH.slice_laplacian_poissonExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms slice_laplacian_poissonExt

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH.isPlurisubharmonic_poissonExt_add_norm_imVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPlurisubharmonic_poissonExt_add_norm_imVec

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH.integral_secondDeriv_eq_spherical_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_secondDeriv_eq_spherical_deriv

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyExactPSH.integral_secondDeriv_origin_eq_of_const_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_secondDeriv_origin_eq_of_const_radial
