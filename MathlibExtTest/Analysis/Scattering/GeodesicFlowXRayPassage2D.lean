/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesic_flow_transport_solution_of_vanishing_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_flow_transport_solution_of_vanishing_xray

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesic_xray_injective_integral_data_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_xray_injective_integral_data_2D

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.pestov_uhlmann_2tensor_xray_injective_integral_data_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_uhlmann_2tensor_xray_injective_integral_data_2D

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.paternain_salo_uhlmann_tensor_xray_integral_data_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paternain_salo_uhlmann_tensor_xray_integral_data_2D

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.flat_metric_satisfies_flow_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_metric_satisfies_flow_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.hypConfFactor_satisfies_flow_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hypConfFactor_satisfies_flow_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.GeodesicFlowXRayPassage2D.geodesic_flow_xray_passage_2D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_flow_xray_passage_2D_capstone
