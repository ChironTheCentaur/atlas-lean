/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3

/-!
# Tests for `MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3`
-/

open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.adjugate_add_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjugate_add_smul

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_one

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_mul_add_adjugate_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_mul_add_adjugate_mul

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_eq_zero_iff

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_injective

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_gaugeAlg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_gaugeAlg

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.hasDerivAt_adjugate_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_adjugate_apply

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dirDerivMat_adjugate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirDerivMat_adjugate

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.metricLie_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms metricLie_neg

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.dAdj_condGauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dAdj_condGauge

/--
info: 'MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3.eq_condGauge_of_dAdj_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_condGauge_of_dAdj_eq

