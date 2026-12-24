/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanLocalSource3D

open MathlibExt.Analysis.Scattering.HabermanLocalSource3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalSource3D.HabLocSol.apply_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HabLocSol.apply_weak

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalSource3D.HabLocSol.apply_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HabLocSol.apply_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanLocalSource3D.habLocSol_green' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLocSol_green
