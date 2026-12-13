/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.CondensedMatter.IsingModel.Criticality.CrossDimStatMechBridge

namespace StatMech.Ising.Criticality.CrossDimBridgeTest

open StatMech.Ising.Criticality.CrossDimBridge

/--
info: 'StatMech.Ising.Criticality.CrossDimBridge.two_dim_exact_exponents_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_dim_exact_exponents_capstone

/--
info: 'StatMech.Ising.Criticality.CrossDimBridge.three_dim_ir_and_lambda7_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_dim_ir_and_lambda7_bridge

/--
info: 'StatMech.Ising.Criticality.CrossDimBridge.ising3d_island_cross_dim_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ising3d_island_cross_dim_separation

/--
info: 'StatMech.Ising.Criticality.CrossDimBridge.upper_critical_and_high_dim_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms upper_critical_and_high_dim_bridge

/--
info: 'StatMech.Ising.Criticality.CrossDimBridge.cross_dim_statmech_convergence_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cross_dim_statmech_convergence_capstone

-- Non-vacuity check: the numerical 3D Ising point `(0.5181489, 1.412625)` lies in the island box.
example : Ising3DBootstrapIslandBox (5181489 / 10000000) (1412625 / 1000000) := by
  unfold Ising3DBootstrapIslandBox; norm_num

-- Planted negative control: 4D Gaussian `(1/2, 1)` is outside the 3D Ising island box.
example : ¬ Ising3DBootstrapIslandBox (1 / 2) 1 := by
  unfold Ising3DBootstrapIslandBox; norm_num

end StatMech.Ising.Criticality.CrossDimBridgeTest
