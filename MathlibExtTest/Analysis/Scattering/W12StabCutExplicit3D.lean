/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.W12StabCutExplicit3D

open MathlibExt.Analysis.Scattering.W12StabCutExplicit3D

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.cutN_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cutN_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isCut_molChi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isCut_molChi

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.expW_habF_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms expW_habF_eq

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.isMeasurableAnisoElliptic_habW12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isMeasurableAnisoElliptic_habW12

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.stability_w12_closed_explicit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stability_w12_closed_explicit

/--
info: 'MathlibExt.Analysis.Scattering.W12StabCutExplicit3D.stability_w12_example_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stability_w12_example_closed
