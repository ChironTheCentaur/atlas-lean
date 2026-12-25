/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabClosed3D

open MathlibExt.Analysis.Scattering.W12StabClosed3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabClosed3D.finalBound_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finalBound_mono

/--
info: 'MathlibExt.Analysis.Scattering.W12StabClosed3D.stability_w12_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stability_w12_closed
