/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLDT

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLDT

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.exists_fourier_coeffs_log_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_fourier_coeffs_log_norm

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.exists_shrunken_good_set' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shrunken_good_set

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.exists_coprime_rat_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_coprime_rat_approx

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAvalanche.ldt_almostMathieu' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ldt_almostMathieu

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLDT
