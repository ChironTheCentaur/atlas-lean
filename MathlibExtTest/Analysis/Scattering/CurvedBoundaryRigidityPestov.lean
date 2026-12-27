/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

/-!
# Verification Test Twin: Curved Boundary Rigidity & 2D Pestov Tensor Tomography (AH38)

Verifies type-checking and strict standard-axiom hygiene (`[propext, Classical.choice, Quot.sound]`)
for all 25 public theorems of `CurvedBoundaryRigidityPestov.lean`, including Santaló's formula,
global nonlinear Mukhometov (1977) conformal boundary rigidity & `O(√ε)` stability in 2D/3D,
exact curved 1-form stability & rigidity, Guillemin–Kazhdan (1980) mode energy identity,
Paternain–Salo–Uhlmann (2013) all-order `m`-tensor solenoidal injectivity, and Pestov–Uhlmann
(2005) curved 2D linearized boundary rigidity under `K ≤ 0`.
-/

open MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov

#check curved_boundary_rigidity_pestov_capstone
#check @santalo_volume_identity_2D
#check @mukhometov_conformal_stability_2D
#check @mukhometov_conformal_boundary_rigidity_2D
#check @mukhometov_conformal_stability_and_rigidity_3D
#check @pestov_1form_exact_stability_2D
#check @pestov_1form_potential_rigidity_2D
#check @pestov_guillemin_kazhdan_mode_identity_2D
#check @paternain_salo_uhlmann_tensor_xray_injective_2D
#check @pestov_uhlmann_2tensor_solenoidal_injective_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.isothermalGeodesic_speed_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermalGeodesic_speed_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.isothermalGeodesic_speed_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermalGeodesic_speed_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.isothermalGeodesic_riemCurveLen_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isothermalGeodesic_riemCurveLen_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.hasDerivAt_along_isothermalGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_along_isothermalGeodesic

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.integral_vfX_along_isothermalGeodesic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_vfX_along_isothermalGeodesic

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.liouville_divergence_flux_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_divergence_flux_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.santalo_integral_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_integral_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.santalo_volume_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms santalo_volume_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.mukhometov_conformal_defect_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_defect_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.neg_geodesicBdryFlux_le_of_incoming_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_geodesicBdryFlux_le_of_incoming_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.mukhometov_conformal_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.mukhometov_conformal_boundary_rigidity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_boundary_rigidity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.mukhometov_conformal_stability_and_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_stability_and_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.pestov_1form_exact_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_1form_exact_stability_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.pestov_1form_potential_rigidity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_1form_potential_rigidity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.vfX_modeLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vfX_modeLift

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.pestov_guillemin_kazhdan_mode_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_guillemin_kazhdan_mode_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.guillemin_kazhdan_energy_mono_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms guillemin_kazhdan_energy_mono_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.etaMinus_zero_implies_zero_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms etaMinus_zero_implies_zero_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.fourierZeroMode_vfX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierZeroMode_vfX

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.fourier_mode_recurrence_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_mode_recurrence_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.modeEnergy_etaMinus_tendsto_zero_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms modeEnergy_etaMinus_tendsto_zero_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.paternain_salo_uhlmann_tensor_xray_injective_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms paternain_salo_uhlmann_tensor_xray_injective_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.pestov_uhlmann_2tensor_solenoidal_injective_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pestov_uhlmann_2tensor_solenoidal_injective_2D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedBoundaryRigidityPestov.curved_boundary_rigidity_pestov_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curved_boundary_rigidity_pestov_capstone
