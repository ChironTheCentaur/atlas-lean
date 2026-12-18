/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

public import MathlibExt.Analysis.Scattering.CutoffTestIdentity2D

/-!
# 2D cutoff test identity: API checks

Every declaration of `CutoffTestIdentity2D` uses only the standard axioms.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.iteratedFDeriv_two_eq_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.iteratedFDeriv_two_eq_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_eq_sum_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_eq_sum_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.contDiff_fderiv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.contDiff_fderiv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_mul

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.continuous_laplacian_of_contDiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.continuous_laplacian_of_contDiff

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.integrable_of_bound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.integrable_of_bound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.norm_mul_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.norm_mul_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.exists_bound_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.exists_bound_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.fderiv_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.fderiv_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.fderiv_fderiv_apply_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.fderiv_fderiv_apply_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.laplacian_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_isOpen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_isOpen

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_lt

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_gt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoffCommutator_eq_zero_of_gt

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.norm_cutoffCommutator_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.norm_cutoffCommutator_le

/--
info: 'MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoff_test_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CutoffTestIdentity2D.cutoff_test_identity
