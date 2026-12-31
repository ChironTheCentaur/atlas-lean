/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CapFieldBdry3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CapFieldBdry3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.CapFieldBdry3D

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_memLp_measureF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_memLp_measureF

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_sq

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.sq

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.locallyIntegrableOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.locallyIntegrableOn

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.comp_inv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.comp_inv

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_testField'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_testField

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_dsF_testField'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_dsF_testField

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_of_tendsto'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.memLp_of_tendsto

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.capPot_weak'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.capPot_weak

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_bound

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_bound3'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_bound3

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_covOf_cf_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_covOf_cf_le

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_conjGrad_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_conjGrad_le

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_weakGradCov_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.norm_weakGradCov_le

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.covOf_cf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.covOf_cf

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.weakGradCov'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.weakGradCov

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.eField'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.eField

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.locallyIntegrableOn_of_vanish_off'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.locallyIntegrableOn_of_vanish_off

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_vanish_off'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.L2Loc.of_vanish_off

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.shellBdry_of_vanish_off'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.shellBdry_of_vanish_off

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.shellBdry_cutE_extend'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.shellBdry_cutE_extend

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.capField_class'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.capField_class

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.capPot_class'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.capPot_class

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_apply

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_symm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_symm

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_e'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.symBil_e

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.toSym6_unsym'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.toSym6_unsym

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.ds_of_frameRead'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.ds_of_frameRead

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.ds_of_frameRead_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.ds_of_frameRead_ae

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.ae_volume_of_ae_measureF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.ae_volume_of_ae_measureF

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.capField_eq_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.capField_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.capRead_supp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.capRead_supp

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.fromCap_cap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.fromCap_cap

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.fromCap_of_geom'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.fromCap_of_geom

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.ηKorn_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.ηKorn_pos

/--
info: 'MathlibExt.Analysis.Scattering.CapFieldBdry3D.chartAt_korn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CapFieldBdry3D.chartAt_korn

end MathlibExtTest.Analysis.Scattering.CapFieldBdry3D
