/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TiltStabilityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.TiltStabilityWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.exp_tilt_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_tilt_le

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.riemDist_tilt_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_tilt_le

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.contDiff_cf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_cf

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.one_le_cf' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_le_cf

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.cf_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cf_le

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.cf_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cf_pos

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.exp_two_μt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_two_μt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.μt_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms μt_le

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.exp_tilt_le_μt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exp_tilt_le_μt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.isCometric_Gt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_Gt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.gLt_comp_Gt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gLt_comp_Gt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.gLt_link' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gLt_link

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.gt_isSymm' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gt_isSymm

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.contDiff_μt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_μt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.contDiff_gt_entry' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_gt_entry

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.bump_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bump_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.Gt_eq_off' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gt_eq_off

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.Gt_sub' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Gt_sub

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.continuous_gt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_gt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.abs_riemDist_gt_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_riemDist_gt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.perturbedMetric_ft' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms perturbedMetric_ft

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.ft_eq_zero' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ft_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.exists_riemDist_gt_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_riemDist_gt_ne

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.bump_metric_witness_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bump_metric_witness_tilt

/--
info: 'MathlibExt.Analysis.Scattering.TiltStabilityWitness3D.local_boundary_stability_tilt_ball_final_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_tilt_ball_final_nonvacuous
