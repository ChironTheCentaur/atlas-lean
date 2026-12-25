/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D

/-! Axiom checks for `OppositeFaceAffineLayerGauge3D` (AH106a, opposite and adjacent faces). -/

open MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.bilin_iso_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_iso_smul

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.pairing_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_smul

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.pairing_eq_of_ratio_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_eq_of_ratio_gauge

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.constClassOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constClassOf

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.sqrt63_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt63_bounds

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.class63' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms class63

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.sq63' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sq63

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.not_mem_of_faces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_mem_of_faces

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.opposite_face_gauge_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms opposite_face_gauge_witness

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qP

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qM

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.face_of_mem_ball_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms face_of_mem_ball_centre

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qP_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qP_face

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.qM_face' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qM_face

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.isBoxBdryPoint_qP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_qP

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.isBoxBdryPoint_qM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_qM

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.opposite_face_disjoint_not_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms opposite_face_disjoint_not_unique

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.affineFn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affineFn

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.affineFn_add_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affineFn_add_single

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.exists_face_moves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_face_moves

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.slopes_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slopes_zero

/-- info: 'MathlibExt.Analysis.Scattering.OppositeFaceAffineLayerGauge3D.adjacent_face_ratio_gauge_trivial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adjacent_face_ratio_gauge_trivial
