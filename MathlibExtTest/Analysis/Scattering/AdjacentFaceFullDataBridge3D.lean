/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D

/-! Axiom checks for `AdjacentFaceFullDataBridge3D` (adjacent-face log stability, PS2). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.layersClose_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.layersClose_mono

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.localDtNClose_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.localDtNClose_mono

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.localDtNClose_univ_of_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.localDtNClose_univ_of_full

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.log_stability_of_layersClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceFullDataBridge3D.log_stability_of_layersClose
