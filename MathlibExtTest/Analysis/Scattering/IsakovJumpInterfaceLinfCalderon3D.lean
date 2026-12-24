/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

open MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.singKernel_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singKernel_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.hasFDerivAt_fundSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_fundSol

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.norm_fderiv_fundSol_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_fundSol_sq

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.singKernel_eq_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singKernel_eq_sub

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.IsCorkscrewAt.inter_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsCorkscrewAt.inter_ball

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.isCorkscrewAt_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCorkscrewAt_ball

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.unitBallVol_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitBallVol_pos

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.volume_ball_R3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_ball_R3

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.blowConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blowConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.singKernel_lintegral_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singKernel_lintegral_lower

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.singKernel_lintegral_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms singKernel_lintegral_upper

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.isakov_pointwise_exclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_pointwise_exclusion

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.IsakovSingularData.false' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsakovSingularData.false

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.isakov_frontier_subset_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_frontier_subset_closure

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.ball_frontier_corkscrew' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_frontier_corkscrew

-- witness: the unit ball is corkscrew at every frontier point
example : ∀ x₀ ∈ frontier (Metric.ball (0 : R3) 1), ∃ κ r₀, κ ≤ 1 ∧
    IsCorkscrewAt (Metric.ball (0 : R3) 1) x₀ κ r₀ := ball_frontier_corkscrew

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpInterfaceLinfCalderon3D.isakovSingularData_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakovSingularData_of_far
