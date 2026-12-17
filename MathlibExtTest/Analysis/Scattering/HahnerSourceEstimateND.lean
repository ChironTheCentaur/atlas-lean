/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HahnerSourceEstimateND

/-!
# Tests for `MathlibExt.Analysis.Scattering.HahnerSourceEstimateND`

Axiom hygiene checks for Hähner's torus estimate with a source term (rung E2 of the explicit
resolvent bound).
-/

namespace MathlibExtTest.Analysis.Scattering.HahnerSourceEstimateND

open MathlibExt.Analysis.Scattering.HahnerSourceEstimateND

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.sq_mul_integral_le_of_mFourierCoeff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_integral_le_of_mFourierCoeff_eq

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.sq_add_le_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_add_le_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.torus_estimate_of_mFourierCoeff_relation_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms torus_estimate_of_mFourierCoeff_relation_source

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.hahnerSourceWeight_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerSourceWeight_pos

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.hahnerSourceConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerSourceConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.symbol_gap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symbol_gap_eq

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.integral_testExp_eq_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_testExp_eq_source

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.integral_comp_cubeRep_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_cubeRep_real

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.integral_comp_affineChart_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_affineChart_real

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.integral_norm_sq_le_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_le_of_forall

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.integral_norm_sq_le_of_isVeryWeakSchrodingerSourceSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_norm_sq_le_of_isVeryWeakSchrodingerSourceSol

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.helmholtz_source_estimate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_source_estimate

/--
info: 'MathlibExt.Analysis.Scattering.HahnerSourceEstimateND.helmholtz_source_estimate_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_source_estimate_3D

end MathlibExtTest.Analysis.Scattering.HahnerSourceEstimateND
