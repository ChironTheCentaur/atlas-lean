/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature

/-!
# Tests for `MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature

open MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.exp_nodeAngle_eq_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_nodeAngle_eq_pow

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.sum_exp_nodeAngle_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_exp_nodeAngle_eq

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.quadSymbol_eq_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadSymbol_eq_of_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.norm_quadWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_quadWeight_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.norm_quadSymbol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_quadSymbol_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.exp_sub_quad_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_sub_quad_eq

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.norm_exp_sub_quad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_sub_quad_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tsum_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_tail_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tailTerm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailTerm_nonneg

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.summable_tailTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_tailTerm

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tsum_int_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_int_tail_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tailBound_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailBound_nonneg

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.summable_tailBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_tailBound

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tailBound_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tailBound_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.summable_tailTerm_natAbs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_tailTerm_natAbs

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.quadError_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadError_eq

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.norm_planarWave_sub_quad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planarWave_sub_quad_le

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.tendsto_quadError' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_quadError

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.quadError_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadError_nonneg

/--
info: 'MathlibExt.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature.quadError_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadError_mono

end MathlibExtTest.Analysis.SpecialFunctions.PlanarJacobiAngerQuadrature
