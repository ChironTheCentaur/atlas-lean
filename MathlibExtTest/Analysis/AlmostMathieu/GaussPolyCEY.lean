/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.AlmostMathieu.GaussPolyCEY

namespace MathlibExtTest.Analysis.AlmostMathieu.GaussPolyCEY

open MathlibExt.Analysis.AlmostMathieu

/--
info: 'MathlibExt.Analysis.AlmostMathieu.norm_qBinom_odd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_qBinom_odd

/--
info: 'MathlibExt.Analysis.AlmostMathieu.norm_qBinom_even' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms norm_qBinom_even

/--
info: 'MathlibExt.Analysis.AlmostMathieu.add_pow_of_qComm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms add_pow_of_qComm

/--
info: 'MathlibExt.Analysis.AlmostMathieu.trace_weyl_conjTranspose_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_weyl_conjTranspose_mul

/--
info: 'MathlibExt.Analysis.AlmostMathieu.cey_eigenvalue_gap_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cey_eigenvalue_gap_ge

/--
info: 'MathlibExt.Analysis.AlmostMathieu.cey_eigenvalues₀_gap_ge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms cey_eigenvalues₀_gap_ge

end MathlibExtTest.Analysis.AlmostMathieu.GaussPolyCEY
