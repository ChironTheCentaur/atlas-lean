/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D`
-/

open MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.linDtNVanishesAt_iff_bilin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linDtNVanishesAt_iff_bilin

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.linearized_aniso_kernel_subset_gauge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_kernel_subset_gauge_3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.linearized_aniso_kernel_eq_gauge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearized_aniso_kernel_eq_gauge_3D

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.dksu_conformal_closure_of_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dksu_conformal_closure_of_xray

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.ah92_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ah92_capstone

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.jacMat_eq_gaugeJac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacMat_eq_gaugeJac

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.condGauge_eq_gaugeDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condGauge_eq_gaugeDir

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.gaugeInKernel_of_ah79b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugeInKernel_of_ah79b

/--
info: 'MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D.ah92_capstone_of_ah79b' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ah92_capstone_of_ah79b

