/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunov

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.almostMathieuCocycle_neg_add_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms almostMathieuCocycle_neg_add_half

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovSum_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovSum_neg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_neg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.norm_almostMathieuTransferMatrix_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_almostMathieuTransferMatrix_le

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_le_log' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_le_log

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_pos
