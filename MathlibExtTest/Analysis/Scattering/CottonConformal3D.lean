/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CottonConformal3D

/-!
# Axiom Hygiene Tests for `CottonConformal3D` (AH83 rung N4)
-/

open MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.chr2_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chr2_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.d_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms d_inv

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.two_mul_d_ginv_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_mul_d_ginv_x

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.weyl3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weyl3

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.ric4_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ric4_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.sch16_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sch16_symm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.scal4_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scal4_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.sch16_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sch16_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cotton32_conformal_01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cotton32_conformal_01

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cotton32_conformal_02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cotton32_conformal_02

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cotton32_conformal_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cotton32_conformal_12

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cotton32_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cotton32_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cy64_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cy64_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.det_cyAt_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cyAt_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.det_cyAt_eq_zero_of_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_cyAt_eq_zero_of_conformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.cottonDetConformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cottonDetConformal

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_smooth_not_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_smooth_not_isLCW
