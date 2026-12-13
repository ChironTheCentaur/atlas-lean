/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds

/-!
# Tests for `MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds`
-/

open MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds.abs_poissonExt_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_poissonExt_sub_le

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds.dyadic_radial_integral_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dyadic_radial_integral_le

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds.integral_abs_div_sq_le_of_isBMWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_abs_div_sq_le_of_isBMWeight

/--
info: 'MathlibExt.Analysis.Fourier.FractalUncertaintyPoissonBounds.exists_psh_bm_dim_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_psh_bm_dim_one
