/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D

/-! Axiom checks for `SameFaceAffineLayerGauge3D` (AH106a, ninth rung: the same-face gauge). -/

open MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.boxPoint_b3_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxPoint_b3_coord

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.isBoxBdryPoint_boxPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_boxPoint

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.vanishesBoxBdryR_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesBoxBdryR_of

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.vanishesOffPatch_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesOffPatch_apply

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.bilin_one_eq_zero_of_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_one_eq_zero_of_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.layerSupported_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms layerSupported_zero

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.pairing_eq_of_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_eq_of_gauge

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.localDtNClose_zero_of_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms localDtNClose_zero_of_gauge

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.AffineLayerClass.mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AffineLayerClass.mono

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.constClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms constClass

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.same_face_gauge_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms same_face_gauge_witness

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.pD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pD

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.pN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pN

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.abs_sub_lt_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_sub_lt_of_mem_ball

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.face_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms face_of_mem_ball

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.isBoxBdryPoint_pD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_pD

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.isBoxBdryPoint_pN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_pN

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.disjoint_balls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_balls

/-- info: 'MathlibExt.Analysis.Scattering.SameFaceAffineLayerGauge3D.same_face_disjoint_not_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms same_face_disjoint_not_unique
