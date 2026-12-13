/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.HormanderPaleyWiener

/-!
# Tests for `MathlibExt.Analysis.Complex.HormanderPaleyWiener`
-/

open MathlibExt.Analysis.Complex.HormanderPaleyWiener

/--
info: 'MathlibExt.Analysis.Complex.HormanderPaleyWiener.leviForm_nonneg_of_contDiff_isPlurisubharmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leviForm_nonneg_of_contDiff_isPlurisubharmonic

/--
info: 'MathlibExt.Analysis.Complex.HormanderPaleyWiener.leviForm_log_norm_sq_add_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms leviForm_log_norm_sq_add_ge

/--
info: 'MathlibExt.Analysis.Complex.HormanderPaleyWiener.exists_subseq_tendsto_entire_of_locally_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_subseq_tendsto_entire_of_locally_bounded

/--
info: 'MathlibExt.Analysis.Complex.HormanderPaleyWiener.fourier_fourierInv_eq_of_entire_exp_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_fourierInv_eq_of_entire_exp_type
