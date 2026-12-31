/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

/-!
# Tests for `VecThinCapTransfer3D`
-/

open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapTransfer3D

public section

namespace VecThinCapTransfer3DTest

/-- `v5` has exactly the frozen statement `V5Statement` of #1632. -/
theorem v5_shape : V5Statement := v5

end VecThinCapTransfer3DTest

/-- info: 'MathlibExt.Analysis.Scattering.VecThinCapTransfer3D.v5' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms v5

/-- info: 'MathlibExt.Analysis.Scattering.VecThinCapTransfer3D.chord_eq_of_match' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chord_eq_of_match

/-- info: 'MathlibExt.Analysis.Scattering.VecThinCapTransfer3D.vecChordTransform_pullField_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vecChordTransform_pullField_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.VecThinCapTransfer3D.hybridInjectivity_of_coercivity'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hybridInjectivity_of_coercivity
