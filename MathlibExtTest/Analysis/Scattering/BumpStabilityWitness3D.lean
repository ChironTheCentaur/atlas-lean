/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BumpStabilityWitness3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BumpStabilityWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.local_boundary_stability_hyperbolic_ball_final_nonvacuous' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms local_boundary_stability_hyperbolic_ball_final_nonvacuous

/--
info: 'MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.bump_metric_witness' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bump_metric_witness

/--
info: 'MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.exists_riemDist_gt_ne' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_riemDist_gt_ne

/--
info: 'MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.abs_riemDist_gt_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_riemDist_gt_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BumpStabilityWitness3D.riemDist_le_mul_of_riemSpeed_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms riemDist_le_mul_of_riemSpeed_le
