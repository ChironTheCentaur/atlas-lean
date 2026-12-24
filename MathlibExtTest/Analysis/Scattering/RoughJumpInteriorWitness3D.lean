/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D

open MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.hasWeakGrad_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasWeakGrad_affine

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.memLp_comp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_affine

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.bI_habConductivityW13' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bI_habConductivityW13

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.gammaI_not_lipschitz_inside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gammaI_not_lipschitz_inside

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.volume_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms volume_face

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.WI_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WI_ae

/--
info: 'MathlibExt.Analysis.Scattering.RoughJumpInteriorWitness3D.rough_jump_interior_calderon_3D_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_jump_interior_calderon_3D_nonvacuous
