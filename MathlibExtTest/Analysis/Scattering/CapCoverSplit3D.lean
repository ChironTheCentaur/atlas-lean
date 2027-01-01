/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverSplit3D

/-!
# Tests for `CapCoverSplit3D`: axiom guards

Non-vacuity (a chart with `capOK` in each direction of a level) is proved with the glue, which needs it.
-/

namespace MathlibExtTest.CapCoverSplit3D

open MathlibExt.Analysis.Scattering.CapCoverSplit3D

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverSplit3D.fromCap_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms fromCap_caps

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverSplit3D.classBridge_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms classBridge_caps

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverSplit3D.capOK_mkCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms capOK_mkCap

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverSplit3D.glue_of_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms glue_of_le

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverSplit3D.agree_on_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms agree_on_overlap

end MathlibExtTest.CapCoverSplit3D
