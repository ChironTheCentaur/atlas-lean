/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CutoffTestIdentity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CutoffTestIdentity3D`

Axiom hygiene checks for the cutoff test identity (noisy dual Runge, step R3b).
-/

namespace MathlibExtTest.Analysis.Scattering.CutoffTestIdentity3D

open MathlibExt.Analysis.Scattering.CutoffTestIdentity3D

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.iteratedFDeriv_two_eq_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iteratedFDeriv_two_eq_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.laplacian_eq_sum_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_sum_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.contDiff_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.laplacian_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mul

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.continuous_laplacian_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_laplacian_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.integrable_of_bound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_bound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.norm_mul_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.exists_bound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.fderiv_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.fderiv_fderiv_apply_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_apply_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.laplacian_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.cutoffCommutator_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffCommutator_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.cutoffCommutator_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffCommutator_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.cutoffCommutator_eq_zero_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoffCommutator_eq_zero_of_gt

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.norm_cutoffCommutator_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cutoffCommutator_le

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity3D.cutoff_test_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutoff_test_identity

end MathlibExtTest.Analysis.Scattering.CutoffTestIdentity3D
