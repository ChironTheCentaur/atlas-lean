/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D

open MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D.memLp_six_of_weakGrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_six_of_weakGrad

/--
info: 'MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D.CondLocSol.apply_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms CondLocSol.apply_weak

/--
info: 'MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D.habLocSol_of_cond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLocSol_of_cond

/--
info: 'MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D.unique_continuation_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms unique_continuation_conductivity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanConductivityUCP3D.gradient_continuation_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gradient_continuation_conductivity
