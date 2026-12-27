/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

set_option autoImplicit false

/-! # Axiom verification tests for `NonVacuousDKSUAnisotropicCalderon3D` (AH58) -/

open MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.cta_bdry_value_determination_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cta_bdry_value_determination_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.attenuated_geodesic_flow_transport_solution_of_vanishing_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms attenuated_geodesic_flow_transport_solution_of_vanishing_xray

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.liouville_flow_invariance_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_flow_invariance_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.geodesic_flow_poincare_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_flow_poincare_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.nonvacuous_dksu_curved_anisotropic_calderon_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_dksu_curved_anisotropic_calderon_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.nonvacuous_dksu_curved_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_dksu_curved_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousDKSUAnisotropicCalderon3D.nonvacuous_dksu_curved_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_dksu_curved_calderon_3D_capstone
