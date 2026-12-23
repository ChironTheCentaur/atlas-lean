/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IsakovJumpUniquenessOuter3D

open MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.rungeOuterApprox_of_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rungeOuterApprox_of_outer

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.isoMat3_eq_one_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isoMat3_eq_one_on

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.isakov_jump_uniqueness_3D_H1_outer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_jump_uniqueness_3D_H1_outer

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.isPreconnected_compl_closedBall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPreconnected_compl_closedBall

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.outerRegion_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outerRegion_spec

/--
info: 'MathlibExt.Analysis.Scattering.IsakovJumpUniqueness3D.isakov_jump_uniqueness_3D_H1_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isakov_jump_uniqueness_3D_H1_ball
