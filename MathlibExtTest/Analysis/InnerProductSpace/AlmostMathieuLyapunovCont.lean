/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont.exists_coprime_rat_approx_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_coprime_rat_approx_ge

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont.continuousAt_lyapunovExponent_joint_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_lyapunovExponent_joint_of_irrational

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont.continuous_lyapunovExponent_energy_of_irrational' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_lyapunovExponent_energy_of_irrational

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLyapunovCont
