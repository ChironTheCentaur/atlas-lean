/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D

open MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.inversion_eq_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_eq_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.invFactor_eq_kAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invFactor_eq_kAmp

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.kAmp_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kAmp_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.sqrt_invCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_invCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.laplacian_sqrt_invCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_sqrt_invCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.liouvillePot_invCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePot_invCond

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.harmonicAt_kAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmonicAt_kAmp

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.harmonicAt_kAmp_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms harmonicAt_kAmp_add

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.liouvillePot_eq_zero_of_eventually' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePot_eq_zero_of_eventually

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.liouvillePot_invCond_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePot_invCond_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.sq_kelvinWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_kelvinWeight

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.kelvinWeight_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvinWeight_pos

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.differentiableAt_kelvinWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_kelvinWeight

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.gradient_mul'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_mul'

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.kelvin_energy_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kelvin_energy_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.setIntegral_kelvin_schrodinger_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_kelvin_schrodinger_energy

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.continuous_laplacian_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.continuous_capHatPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_capHatPot

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.isOpen_openCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isOpen_openCollar

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.capHatPot_eq_zero_of_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capHatPot_eq_zero_of_collar

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.witnessBump_eq_zero_of_mem_openCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witnessBump_eq_zero_of_mem_openCollar

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.unitCollarWitness_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCollarWitness_pos

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.unitCollarWitness_planeCapMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCollarWitness_planeCapMap

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.unitCollarWitness_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCollarWitness_collar

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.unitCollarWitness_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCollarWitness_centre

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.contDiff_unitCollarWitness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_unitCollarWitness

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapKelvinSchrodinger3D.unitCollarWitness_not_robin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCollarWitness_not_robin
