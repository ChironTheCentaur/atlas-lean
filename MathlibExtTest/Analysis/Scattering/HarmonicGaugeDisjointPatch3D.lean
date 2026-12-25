/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D

/-! Axiom checks for `HarmonicGaugeDisjointPatch3D` (SEP-RB, harmonic gauge for disjoint patches). -/

open MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.isoMat3_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isoMat3_one

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.contDiff_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.secondDeriv_eq_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms secondDeriv_eq_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.laplacian_eq_sum_gradVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_eq_sum_gradVec

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.integrable_h1c_mul_cont' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_h1c_mul_cont

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.vanishesBoxBdryR_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms vanishesBoxBdryR_mul

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeDens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeDens

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeDens_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeDens_eq

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.integrable_gaugeDens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_gaugeDens

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.integrable_gaugeTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integrable_gaugeTerm

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm_eq_sum

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.continuous_gaugeForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_gaugeForm

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm_sub

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm_embH1_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm_embH1_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gaugeForm_eq_zero_of_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gaugeForm_eq_zero_of_mem

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.invC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms invC

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.bilin_mul_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bilin_mul_gauge

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.mul_lift_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mul_lift_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.pairing_eq_of_harmonic_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pairing_eq_of_harmonic_gauge

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.localDtNClose_zero_of_harmonic_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms localDtNClose_zero_of_harmonic_gauge

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.lowClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.highClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms highClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.softClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms softClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.contDiff_softClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_softClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.lowClamp_of_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lowClamp_of_ge

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.le_lowClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms le_lowClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.highClamp_of_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms highClamp_of_le

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.highClamp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms highClamp_le

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.le_highClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms le_highClamp

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.softClamp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms softClamp_eq

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.softClamp_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms softClamp_bnd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.wCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms wCoef

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cPoly

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.γW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms γW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.contDiff_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_coord

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.contDiff_cPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_cPoly

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.contDiff_cW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_cW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cW_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cW_bnd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cW_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cW_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.γW_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms γW_bnd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.one_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms one_bnd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.continuous_γW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms continuous_γW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cPoly_bnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cPoly_bnd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cW_eq_cPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cW_eq_cPoly

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.sqrt_γW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_γW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.gradVec_cPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gradVec_cPoly

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.laplacian_cPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_cPoly

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.boxSetND_subset_closedBox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxSetND_subset_closedBox

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.laplacian_cW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms laplacian_cW

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.adjacent_face_harmonic_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adjacent_face_harmonic_witness

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.qa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qa

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.qb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qb

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.qc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qc

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.qd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qd

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.isBoxBdryPoint_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isBoxBdryPoint_top

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.cPoly_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms cPoly_mixed

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.affine_mixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms affine_mixed

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.witness_not_affine_on_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_not_affine_on_boundary

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.witness_not_affineLayer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms witness_not_affineLayer

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.qN1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms qN1

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.face1_of_mem_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms face1_of_mem_ball

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.disjoint_qP_qN1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_qP_qN1

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.DataDetermine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms DataDetermine

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.not_dataDetermine_of_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms not_dataDetermine_of_witness

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.adjacent_face_disjoint_not_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms adjacent_face_disjoint_not_unique

/-- info: 'MathlibExt.Analysis.Scattering.HarmonicGaugeDisjointPatch3D.disjoint_patch_not_unique_any_placement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_patch_not_unique_any_placement
