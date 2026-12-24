/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.jacobi_bootstrap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacobi_bootstrap

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.hasDerivAt_fderiv_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_fderiv_flow

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.hasDerivAt_jacobi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_jacobi

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.fderiv_cutoffField_eq_spray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_cutoffField_eq_spray

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.fderiv_conformalSpray_bowl_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_conformalSpray_bowl_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.norm_bowl_acc_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bowl_acc_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.norm_fderiv_bowl_snd_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_bowl_snd_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.eq_zero_of_polar_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_polar_error

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_fderiv_expPolar_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_fderiv_expPolar_injective

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_noConjugatePointsOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_noConjugatePointsOn

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_noConjugatePointsOn_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_noConjugatePointsOn_ball

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.mukhometov_conformal_rigidity_3D_bowl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mukhometov_conformal_rigidity_3D_bowl
