/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuCriticalTenMartini

namespace MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuCriticalTenMartini

open MathlibExt.Analysis.InnerProductSpace.AlmostMathieu

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.volume_real_spectrum_critical_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_spectrum_critical_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.volume_real_spectrum_critical_abs_one_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_real_spectrum_critical_abs_one_eq_zero

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.isTotallyDisconnected_spectrum_critical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTotallyDisconnected_spectrum_critical

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieu.critical_ten_martini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms critical_ten_martini

end MathlibExtTest.Analysis.InnerProductSpace.AlmostMathieuCriticalTenMartini
