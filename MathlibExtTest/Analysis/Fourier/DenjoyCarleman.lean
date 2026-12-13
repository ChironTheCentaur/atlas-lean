/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.DenjoyCarleman

/-!
# Tests for `MathlibExt.Analysis.Fourier.DenjoyCarleman`
-/

open MathlibExt.Analysis.Fourier.DenjoyCarleman

/--
info: 'MathlibExt.Analysis.Fourier.DenjoyCarleman.denjoyCarleman_zero_of_iteratedDeriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denjoyCarleman_zero_of_iteratedDeriv_zero

/--
info: 'MathlibExt.Analysis.Fourier.DenjoyCarleman.denjoyCarleman_zero_of_eq_zero_on_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denjoyCarleman_zero_of_eq_zero_on_Icc

/--
info: 'MathlibExt.Analysis.Fourier.DenjoyCarleman.quasianalytic_cube_ball_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quasianalytic_cube_ball_lower_bound
