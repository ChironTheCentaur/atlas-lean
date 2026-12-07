/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCocycleSymplectic

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.almostMathieuCocycle_symplectic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms almostMathieuCocycle_symplectic

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.norm_almostMathieuCocycle_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_almostMathieuCocycle_inv

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.continuous_lyapunovSum_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lyapunovSum_joint

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.upperSemicontinuous_lyapunovExponent_joint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upperSemicontinuous_lyapunovExponent_joint

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.upperSemicontinuous_lyapunovExponent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upperSemicontinuous_lyapunovExponent
