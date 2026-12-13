/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuSymmetry

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.staggerCLM_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms staggerCLM_mul_self

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.staggerCLM_conj_almostMathieuCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms staggerCLM_conj_almostMathieuCLM

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.spectrum_almostMathieuCLM_eq_neg_add_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectrum_almostMathieuCLM_eq_neg_add_half

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.neg_spectrum_almostMathieuCLM_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_spectrum_almostMathieuCLM_of_irrational

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.neg_mem_spectrum_almostMathieuCLM_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_mem_spectrum_almostMathieuCLM_iff
