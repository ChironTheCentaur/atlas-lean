/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanThm53Uncond3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habGradPart_holds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGradPart_holds

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.habermanGoodFrames_of_memLp_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanGoodFrames_of_memLp_three

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D.haberman_w13_calderon_3D_of_memLp_three_conditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms haberman_w13_calderon_3D_of_memLp_three_conditional
