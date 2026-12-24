/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanRoughUCP3D

open MathlibExt.Analysis.Scattering.HabermanRoughUCP3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanRoughUCP3D.localize' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms localize

/--
info: 'MathlibExt.Analysis.Scattering.HabermanRoughUCP3D.vanish_out_of_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vanish_out_of_ball

/--
info: 'MathlibExt.Analysis.Scattering.HabermanRoughUCP3D.ball_subset_zeroSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ball_subset_zeroSet

/--
info: 'MathlibExt.Analysis.Scattering.HabermanRoughUCP3D.unique_continuation_rough' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unique_continuation_rough
