/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanKelvin3D

open MathlibExt.Analysis.Scattering.HabermanKelvin3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanKelvin3D.integral_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_kelvin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanKelvin3D.gradient_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gradient_kel

/--
info: 'MathlibExt.Analysis.Scattering.HabermanKelvin3D.hasWeakGrad_kel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasWeakGrad_kel

/--
info: 'MathlibExt.Analysis.Scattering.HabermanKelvin3D.covariant_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms covariant_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanKelvin3D.habLocSol_kelvin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLocSol_kelvin
