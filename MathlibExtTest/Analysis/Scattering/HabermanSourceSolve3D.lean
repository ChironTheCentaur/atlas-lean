/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanSourceSolve3D

open MathlibExt.Analysis.Scattering.HabermanSourceSolve3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.srcV_weakEq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms srcV_weakEq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.habLocSol_of_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLocSol_of_identity

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.eLpNorm_realise_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_realise_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.eLpNorm_realiseGrad_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_realiseGrad_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.exists_habSource_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_habSource_fixed

/--
info: 'MathlibExt.Analysis.Scattering.HabermanSourceSolve3D.exists_habSource_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_habSource_solution
