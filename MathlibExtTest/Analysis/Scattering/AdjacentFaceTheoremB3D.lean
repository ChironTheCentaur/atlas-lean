/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D

/-! Axiom checks for `AdjacentFaceTheoremB3D` (AH106a Theorem B, rungs B4 + B5). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.pairing_eq_sepOut_of_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.pairing_eq_sepOut_of_face

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.edgeTestData_of_patches' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.edgeTestData_of_patches

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere_nonvacuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceTheoremB3D.adjacent_face_calderon_unique_anywhere_nonvacuous
