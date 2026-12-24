/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanCapVanishing3D

open MathlibExt.Analysis.Scattering.HabermanCapVanishing3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCapVanishing3D.exists_habFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_habFrame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCapVanishing3D.weakGrad_ae_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms weakGrad_ae_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCapVanishing3D.cutoff_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutoff_vanish

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCapVanishing3D.vanish_across_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vanish_across_sphere
