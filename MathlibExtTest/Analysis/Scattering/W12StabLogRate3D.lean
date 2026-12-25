/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabLogRate3D

open MathlibExt.Analysis.Scattering.W12StabLogRate3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabLogRate3D.stability_w12_log_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stability_w12_log_rate

/--
info: 'MathlibExt.Analysis.Scattering.W12StabLogRate3D.pw_rateF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pw_rateF

/--
info: 'MathlibExt.Analysis.Scattering.W12StabLogRate3D.finalBoundSmooth_monoA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finalBoundSmooth_monoA

/--
info: 'MathlibExt.Analysis.Scattering.W12StabLogRate3D.finalBoundSmooth_eq_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms finalBoundSmooth_eq_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.W12StabLogRate3D.pw_dataT' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms pw_dataT
