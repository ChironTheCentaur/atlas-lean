/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D

/-! Axiom checks for `AdjacentFaceLogStability3D` (adjacent-face log stability, PS3: final theorem). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.sqrt_le_slopeConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.sqrt_le_slopeConst

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceLogStability3D.adjacent_face_calderon_log_stability_nonvacuous
