/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import WantedExt.Algebra.DescartesSignPatternRealizabilityAMR21Problem0012Wanted

open MathlibExt.Algebra.DescartesSignPatternRealizabilityAMR21Problem0012Wanted

example : ¬ mixedAdmissiblePairsRealizable :=
  mixedAdmissiblePairsRealizable_refuted

/--
info: 'MathlibExt.Algebra.DescartesSignPatternRealizabilityAMR21Problem0012Wanted.mixedAdmissiblePairsRealizable_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mixedAdmissiblePairsRealizable_refuted
