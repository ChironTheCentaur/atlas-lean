/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchSmallFactors3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchSmallFactors3D`
-/

namespace MathlibExtTest.LaunchSmallFactors3D

open MathlibExt.Analysis.Scattering.LaunchSmallFactors3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSmallFactors3D.abs_kernelTensorVec_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_kernelTensorVec_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSmallFactors3D.abs_inv_add_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_inv_add_sub_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchSmallFactors3D.abs_ratio_pow_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_ratio_pow_sub_one_le

end MathlibExtTest.LaunchSmallFactors3D
