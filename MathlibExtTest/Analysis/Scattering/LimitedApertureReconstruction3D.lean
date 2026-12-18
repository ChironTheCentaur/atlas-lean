/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D`

Axiom hygiene checks: every theorem of the module depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.LimitedApertureReconstruction3D

open MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.iteratedDeriv_comp_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iteratedDeriv_comp_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.taylorExt_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorExt_congr

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.taylorExt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms taylorExt_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.gc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gc_spec

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.neg_circlePt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms neg_circlePt

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.eventually_circlePt_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eventually_circlePt_cap

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.exists_entire_clm_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_entire_clm_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.circleFun_add_two_pi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms circleFun_add_two_pi

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.norm_cos_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cos_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.norm_sin_le_exp_abs_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sin_le_exp_abs_im

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.norm_circleKernel_le_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circleKernel_le_strip

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.norm_circleFun_le_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circleFun_le_strip

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.norm_circleFun_le_of_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_circleFun_le_of_arc

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.obsExt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obsExt_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.incExt_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms incExt_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.capExtend_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capExtend_eq

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.obsExt_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms obsExt_congr

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.incExt_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms incExt_congr

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.capExtend_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capExtend_congr

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.exists_obsFunctional_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_obsFunctional_single

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.exists_incFunctional_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_incFunctional_single

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.farFieldData_capExtend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldData_capExtend

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.capReconstruction_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capReconstruction_congr

/--
info: 'MathlibExt.Analysis.Scattering.LimitedApertureReconstruction3D.limitedAperture_dataOnly_reconstruction_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms limitedAperture_dataOnly_reconstruction_3D

end MathlibExtTest.Analysis.Scattering.LimitedApertureReconstruction3D
