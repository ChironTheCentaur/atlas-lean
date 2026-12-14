/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral

/-! Tests for `MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral`. -/

set_option autoImplicit false

namespace MathlibExtTest.RieszThorinGeneral

/--
info: 'MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral.norm_integral_mul_le_interp_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.FunctionalAnalysis.RieszThorinGeneral.norm_integral_mul_le_interp_general

end MathlibExtTest.RieszThorinGeneral
