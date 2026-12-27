/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D

/-!
# Axiom-Hygiene Tests for `PiezoelectricCoupledWaveTomography3D` (Track S, rung S1)

Every theorem of the quasi-static piezoelectric module (plane-wave reduction, stiffening
`c̄ = c + e²/κ`, mechanical-data obstruction, open/short-circuit separation, coupled Born block
form, Born obstruction and separation) depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D

open MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.pd_pd_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_pd_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.sum_sq_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_sq_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.lap_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lap_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.gradDiv_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradDiv_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.divg_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms divg_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.slap_scalarWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slap_scalarWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.phase_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms phase_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.norm_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.dotDir_dirAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dotDir_dirAmp

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.exists_ne_zero_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_ne_zero_coord

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.PZMedium.cbar_sub_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PZMedium.cbar_sub_M

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.PZMedium.M_le_cbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms PZMedium.M_le_cbar

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.ndir_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ndir_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.ndir_ndir_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ndir_ndir_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.mechEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mechEq_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.dotDir_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dotDir_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.gaussEq_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaussEq_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.solves_planeWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms solves_planeWave_iff

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.nd_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nd_self

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.exists_ne_zero_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_ne_zero_of_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.axis_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axis_longitudinal

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.axis_transverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axis_transverse

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.perp_unstiffened' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms perp_unstiffened

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.zero_eq_scalarWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms zero_eq_scalarWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.short_axis_longitudinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms short_axis_longitudinal

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.mechVisible_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mechVisible_iff

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.mech_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mech_obstruction

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.scale_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scale_invisible

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.christoffel_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms christoffel_axis

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.axis_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axis_obstruction

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.axis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms axis_witness

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.kap_invisible_of_e_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms kap_invisible_of_e_zero

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.piezo_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms piezo_separation

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.pd_flux_scalarWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_flux_scalarWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.scalar_planeWave_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms scalar_planeWave_iff

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.weakDensity_perturb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weakDensity_perturb

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.bornForm_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornForm_symm

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.pd_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_const_mul

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.bornForm_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornForm_natural

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.bornForm_natural_invisible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornForm_natural_invisible

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.hasDerivAt_cbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_cbar

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.phase_mul_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms phase_mul_phase

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.gradDot_scalarWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradDot_scalarWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.integrable_kernel_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_kernel_mul

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.bornForm_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornForm_planeWave

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.born_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms born_separation

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.bornFreq_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bornFreq_parallel

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.inner_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inner_parallel

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_fourier_of_integrable

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.born_unique_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms born_unique_fourier

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.born_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms born_unique

/-- info: 'MathlibExt.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D.piezoelectric_born_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms piezoelectric_born_tomography

end MathlibExtTest.Analysis.Scattering.PiezoelectricCoupledWaveTomography3D
