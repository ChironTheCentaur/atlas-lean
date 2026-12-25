/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D

/-! Axiom checks for `AdjacentFaceCurrentContinuation3D` (AH106a Theorem B, rung B3). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.face_eq_zero_of_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.face_eq_zero_of_integral

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.CurrentWitness.current_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.CurrentWitness.current_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.curOf_eq_curOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.curOf_eq_curOf

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_of_curOf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_of_curOf_eq

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_of_face_values' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_of_face_values

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_sepOut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceCurrentContinuation3D.pairing_eq_sepOut
