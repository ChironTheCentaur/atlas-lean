/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LimitingCarlemanWeightSmooth3D

/-!
# Axiom Hygiene Tests for `LimitingCarlemanWeightSmooth3D` (AH83 rung N5, part 2)
-/

open MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.dC_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dC_comm

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.dC_x' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dC_x

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.c3_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c3_sep

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.c3_units' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms c3_units

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.smoothCoord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothCoord

/--
info: 'MathlibExt.Analysis.Scattering.LimitingCarlemanWeightObstruction3D.nil_smooth_not_isLCW_of_cotton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nil_smooth_not_isLCW_of_cotton
