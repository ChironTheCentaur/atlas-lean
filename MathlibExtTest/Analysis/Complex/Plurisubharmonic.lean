/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.Plurisubharmonic

/-!
# Tests for `MathlibExt.Analysis.Complex.Plurisubharmonic`
-/

open MathlibExt.Analysis.Complex.Plurisubharmonic

/--
info: 'MathlibExt.Analysis.Complex.Plurisubharmonic.continuousOn_diskPoissonExt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_diskPoissonExt

/--
info: 'MathlibExt.Analysis.Complex.Plurisubharmonic.isSubharmonic_of_laplacian_nonneg_compl_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSubharmonic_of_laplacian_nonneg_compl_singleton

/--
info: 'MathlibExt.Analysis.Complex.Plurisubharmonic.isSubharmonic_of_laplacian_nonneg_off_real_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isSubharmonic_of_laplacian_nonneg_off_real_axis

/--
info: 'MathlibExt.Analysis.Complex.Plurisubharmonic.isPlurisubharmonic_of_secondDeriv_nonneg_off_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPlurisubharmonic_of_secondDeriv_nonneg_off_real

/--
info: 'MathlibExt.Analysis.Complex.Plurisubharmonic.isPlurisubharmonic_of_dim_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPlurisubharmonic_of_dim_one
