/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SchifferPompeiuProblem

namespace MathlibExtTest.Analysis.Scattering.SchifferPompeiuProblem

open MathlibExt.Analysis.Scattering.SchifferPompeiuProblem

/-! Axiom audit tests for `SchifferPompeiuProblem` (`AH47`). -/

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.domainFourier_comp_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms domainFourier_comp_isometry

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.not_hasPompeiuProperty_of_zero_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_hasPompeiuProperty_of_zero_sphere

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.box_schiffer_overdetermined_implies_zero_sphere_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_schiffer_overdetermined_implies_zero_sphere_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_domainFourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball3D_domainFourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.exists_infinite_schiffer_ball_roots' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_infinite_schiffer_ball_roots

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_hasSchifferZeroSphere_of_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball3D_hasSchifferZeroSphere_of_root

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_not_hasPompeiuProperty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball3D_not_hasPompeiuProperty

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ball3D_explicit_schiffer_neumann_eigenfunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball3D_explicit_schiffer_neumann_eigenfunction

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.rectBox_domainFourier_eq_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rectBox_domainFourier_eq_prod

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.rectBox_no_schiffer_zero_sphere_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rectBox_no_schiffer_zero_sphere_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.rotatedBox_no_schiffer_zero_sphere_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotatedBox_no_schiffer_zero_sphere_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.boxSetND_no_schiffer_zero_sphere_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSetND_no_schiffer_zero_sphere_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.box_no_schiffer_overdetermined_eigenfunction_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_no_schiffer_overdetermined_eigenfunction_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ellipsoid_domainFourier_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoid_domainFourier_eq

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.ellipsoid_no_schiffer_zero_sphere_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ellipsoid_no_schiffer_zero_sphere_ND

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.two_ball_no_common_zero_sphere_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_ball_no_common_zero_sphere_3D

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.two_ball_pompeiu_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_ball_pompeiu_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.two_ball_quantitative_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_ball_quantitative_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.two_ball_pompeiu_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_ball_pompeiu_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.SchifferPompeiuProblem.schiffer_pompeiu_problem_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schiffer_pompeiu_problem_capstone

end MathlibExtTest.Analysis.Scattering.SchifferPompeiuProblem
