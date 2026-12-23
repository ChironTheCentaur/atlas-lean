/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/-!
# Axiom Hygiene Tests for `LimitingCarlemanWeightObstruction3D` (AH83)
-/

open MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.pbracket_cta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pbracket_cta

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.isLCW_cta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isLCW_cta

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_cyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_cyAt

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_det_cyAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_det_cyAt

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_det_cy64_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_det_cy64_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_not_isLCW_of_necessity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_not_isLCW_of_necessity

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_cotton_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_cotton_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_det_cy64_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_det_cy64_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_isLCW

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.exists_cotton_ne_zero_isLCW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_cotton_ne_zero_isLCW

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_cy64_traceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_cy64_traceFree

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_cy64_traceFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_cy64_traceFree

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_cy64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_cy64

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_cy64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_cy64

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.prod_cotton32' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms prod_cotton32
