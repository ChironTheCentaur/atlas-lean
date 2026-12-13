/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuDifferenceEq

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.norm_sq_boxTrunc_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_boxTrunc_eq

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.norm_sq_almostMathieuCLM_sub_smul_boxTrunc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_almostMathieuCLM_sub_smul_boxTrunc_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.mem_spectrum_almostMathieuCLM_of_small_boundary_ratio' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_spectrum_almostMathieuCLM_of_small_boundary_ratio

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.mem_spectrum_almostMathieuCLM_of_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_spectrum_almostMathieuCLM_of_summable

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.mem_spectrum_almostMathieuCLM_of_bounded_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_spectrum_almostMathieuCLM_of_bounded_solution
