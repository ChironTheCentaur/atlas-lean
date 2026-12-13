/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.abs_chambersQReal_le_of_mem_spectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_chambersQReal_le_of_mem_spectrum

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isTotallyDisconnected_spectrum_of_cey_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTotallyDisconnected_spectrum_of_cey_approx

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.liouville_ten_martini_of_exp_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_ten_martini_of_exp_approx

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.super_liouville_ten_martini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms super_liouville_ten_martini

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuLiouvilleTenMartini
