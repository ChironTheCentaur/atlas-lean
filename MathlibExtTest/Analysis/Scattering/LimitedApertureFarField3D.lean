/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitedApertureFarField3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LimitedApertureFarField3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.LimitedApertureFarField3D

open MathlibExt.Analysis.Scattering.LimitedApertureFarField3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_exp_le_exp_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_exp_le_exp_norm

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_cos_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_sin_le_exp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sin_le_exp

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_circleExponent_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circleExponent_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_circleKernel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circleKernel_le

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.hasDerivAt_circleKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_circleKernel

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.continuous_circleKernel_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_circleKernel_inner

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.circleKernel_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circleKernel_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.circleFun_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circleFun_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.differentiable_circleFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_circleFun

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.norm_cos_smul_add_sin_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_smul_add_sin_smul

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.exists_greatCircle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_greatCircle

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.eq_zero_on_sphere_of_cap_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_on_sphere_of_cap_integral

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.clm_planeWaveL2_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clm_planeWaveL2_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.clm_planeWave_eq_zero_of_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms clm_planeWave_eq_zero_of_cap

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.farFieldData_eq_pairCLM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_eq_pairCLM

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.farFieldData_eq_obsFunctional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_eq_obsFunctional

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.farFieldData_eq_incFunctional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_eq_incFunctional

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.eq_of_caps_of_functional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_caps_of_functional

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.exists_obsFunctional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_obsFunctional

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.exists_incFunctional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_incFunctional

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.farFieldData_eq_of_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_eq_of_caps

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureFarField3D.limitedAperture_uniqueness_of_passive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAperture_uniqueness_of_passive

end MathlibExtTest.Analysis.Scattering.LimitedApertureFarField3D
