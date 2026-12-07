/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuWronskian

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.wronskian_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_const

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.tendsto_zero_of_ellTwo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_zero_of_ellTwo

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.wronskian_eq_zero_of_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wronskian_eq_zero_of_eigen

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.eq_zero_of_differenceEq_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_differenceEq_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.eigen_eq_smul_of_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigen_eq_smul_of_eigen

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.exists_real_eigen_of_eigen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_real_eigen_of_eigen
