/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3

/-!
# Axiom Verification for `ConformalMetricLie3` (AH79B rung 2b)
-/

set_option autoImplicit false

namespace MathlibExtTest.LinearAlgebra.Matrix.ConformalMetricLie3

open MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3

/-- info: 'MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3.adjugate_confCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adjugate_confCond

/-- info: 'MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3.fderiv_apply_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_apply_eq_sum

/-- info: 'MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3.metricLie_fieldOfCovector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms metricLie_fieldOfCovector

/-- info: 'MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3.metricLie_adjugate_confCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms metricLie_adjugate_confCond

end MathlibExtTest.LinearAlgebra.Matrix.ConformalMetricLie3
