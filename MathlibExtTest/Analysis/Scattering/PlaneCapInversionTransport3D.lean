/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D

open MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.invFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invFactor_pos

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.invFactor_mul_invFactor_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invFactor_mul_invFactor_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inner_fderiv_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fderiv_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inner_fderiv_inversion_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_fderiv_inversion_left

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.abs_det_fderiv_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_det_fderiv_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.gradient_comp_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradient_comp_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inner_gradient_comp_inversion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_gradient_comp_inversion

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.setIntegral_invCond_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_invCond_energy

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_apply_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_apply_coord

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_coord_one_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_coord_one_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_coord_two_sub_level' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_coord_two_sub_level

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_ball

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_exterior

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.inversion_capPole_antipode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_capPole_antipode

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.hasFDerivAt_invFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_invFactor

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_invFactor_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invFactor_apply

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.hasFDerivAt_inversion_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_inversion_explicit

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_inversion_apply'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_inversion_apply'

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_invCond_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invCond_apply

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_invCond_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invCond_plane

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.norm_inversion_of_plane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inversion_of_plane

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_invCond_cap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invCond_cap_eq

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.fderiv_invCond_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_invCond_cap

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.robin_of_fderiv_invCond_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robin_of_fderiv_invCond_cap

/--
info: 'MathlibExt.Analysis.Scattering.PlaneCapInversionTransport3D.invCond_invCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms invCond_invCond
