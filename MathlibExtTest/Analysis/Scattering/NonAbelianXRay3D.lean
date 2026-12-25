/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianXRay3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NonAbelianXRay3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naTransport_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naTransport_add

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naTransport_unitary

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naTransport_gaugePullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naTransport_gaugePullback

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.scatteringData_gaugeInvariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scatteringData_gaugeInvariant

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naQuotient_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naQuotient_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naWeightedIntegral_eq_zero_of_scattering_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naWeightedIntegral_eq_zero_of_scattering_eq

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.affine_vanish_on_open_metricSphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms affine_vanish_on_open_metricSphere

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naRegular_locks_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naRegular_locks_gauge

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naRegular_propagate_along_geodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naRegular_propagate_along_geodesic

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.normalGauge_kills_normal_component' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normalGauge_kills_normal_component

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.boundaryJet_algebraic_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boundaryJet_algebraic_step

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naBoundaryJets_eq_all_orders' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naBoundaryJets_eq_all_orders

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.naFlatTransport_boundaryJets_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naFlatTransport_boundaryJets_zero

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianXRay3D.nonAbelian_su2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonAbelian_su2_witness
