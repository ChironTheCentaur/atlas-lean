/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D

/-! Axiom checks for `AdjacentFaceLocalCurrent3D` (AH106a Theorem B, rung B2). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.LocalCurrent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.LocalCurrent

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.faceBall_vanishes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.faceBall_vanishes

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.bilin_one_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.bilin_one_congr

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.localCurrent_of_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLocalCurrent3D.localCurrent_of_layer
