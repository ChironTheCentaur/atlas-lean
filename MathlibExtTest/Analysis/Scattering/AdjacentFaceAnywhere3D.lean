/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D

/-! Axiom checks for `AdjacentFaceAnywhere3D` (AH106a Theorem B, rung B0). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.EdgeTestData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.EdgeTestData

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.edgeTestData_of_localDtNClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.edgeTestData_of_localDtNClose

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.exists_edgeF_product_bound_of_edgeData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.exists_edgeF_product_bound_of_edgeData

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.adjacent_face_calderon_unique_of_edgeData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceAnywhere3D.adjacent_face_calderon_unique_of_edgeData
