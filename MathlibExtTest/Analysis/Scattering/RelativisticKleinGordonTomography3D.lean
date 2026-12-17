/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D`
-/

open MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgOperator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgOperator_eq

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.massShell_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms massShell_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgEffPot_sub_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgEffPot_sub_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgEffPot_add_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgEffPot_add_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.potential_eq_of_pm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms potential_eq_of_pm

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.scalar_eq_of_pm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalar_eq_of_pm

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_pm_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_pm_unique

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_reduction_to_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_reduction_to_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgEffPot_ambiguousScalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgEffPot_ambiguousScalar

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.single_frequency_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms single_frequency_not_injective

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgEffPot_sub_kgLinPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgEffPot_sub_kgLinPot

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgLinPot_sub_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgLinPot_sub_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgLinPot_add_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgLinPot_add_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.linear_model_scalar_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_model_scalar_error

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.planeWave_eq_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_eq_cgo

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.planeWave_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.laplacian_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgOperator_const_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgOperator_const_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_const_dispersion_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_const_dispersion_iff

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_free_massShell_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_free_massShell_iff

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.const_background_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms const_background_recovery

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgWavenumber_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgWavenumber_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.bornAmp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.integrable_phase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_phase_mul

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.bornAmp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_add

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.bornAmp_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_sub

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.bornAmp_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.integrable_kgEffPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_kgEffPot

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgBornData_sub_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgBornData_sub_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kgBornData_add_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kgBornData_add_neg

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.fourier_potential_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_potential_eq

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.fourier_scalarSq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_scalarSq_eq

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.noisy_potential_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_potential_bound

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.noisy_scalarSq_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noisy_scalarSq_bound

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.norm_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.linear_model_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_model_floor

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.linear_model_floor_forward' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linear_model_floor_forward

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.exists_unit_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_pair

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.ae_eq_of_fourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_fourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_ball_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_ball_recovery

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.exists_freq_covering' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_freq_covering

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.kg_born_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kg_born_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.RelativisticKleinGordonTomography3D.relativistic_klein_gordon_tomography_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms relativistic_klein_gordon_tomography_capstone
