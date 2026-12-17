/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D

/-!
# Acoustic–Elastodynamic Fluid–Solid Tomography in 3D: API & Axiom Checks

Verifies every theorem of
`MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D` and confirms each
depends only on the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D

open MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.hasDerivAt_cphase_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_cphase_line

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.pd_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_two

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.pd_two_I' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_two_I

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.pd_pd_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_two

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.sq_csqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_csqrt

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.qf_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qf_sq

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.qP_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qP_sq

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.qS_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qS_sq

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.dispersion_P' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_P

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.dispersion_S' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dispersion_S

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.mu_kS2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mu_kS2

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.pd_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pressure

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.pd_pd_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_pressure

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.helmholtz_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_pressure

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.navier_solidDisp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms navier_solidDisp

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.cphase_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cphase_plane

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.interface_point_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interface_point_iff

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.interface_iff_system' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interface_iff_system

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.system_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms system_iff

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.interface_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms interface_iff

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.transS_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transS_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.one_add_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_add_refl

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.csqrt_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms csqrt_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.energy_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_identity

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.transDet_pos_of_precritical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transDet_pos_of_precritical

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.precritical_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms precritical_q

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.energy_balance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_balance

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.kS2_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kS2_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.refl_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms refl_normal

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.transP_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transP_normal

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.transS_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms transS_normal

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.normal_incidence_shear_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_incidence_shear_invisible

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.normal_incidence_not_identifiable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_incidence_not_identifiable

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.normal_reflection_impedance_only' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_reflection_impedance_only

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recovery

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.lame_density_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lame_density_unique

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.recoverable_of_precritical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms recoverable_of_precritical

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.exists_recoverable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_recoverable

/--
info: 'MathlibExt.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D.fluid_solid_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fluid_solid_tomography

end MathlibExtTest.Analysis.Scattering.AcousticElastodynamicFluidSolidTomography3D
