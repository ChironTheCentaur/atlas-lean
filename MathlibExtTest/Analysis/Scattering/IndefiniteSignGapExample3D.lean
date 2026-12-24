/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D

open MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D

/--
info: 'MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D.gapCup_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gapCup_admissible

/--
info: 'MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D.gs_region_step_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gs_region_step_fails

/--
info: 'MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D.gsDef25_layers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gsDef25_layers

/--
info: 'MathlibExt.Analysis.Scattering.IndefiniteSignGapExample3D.gs_step_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gs_step_counterexample
