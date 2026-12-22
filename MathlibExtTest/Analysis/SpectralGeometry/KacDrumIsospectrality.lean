/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality

/-!
# Tests and axiom guards for `KacDrumIsospectrality` (AH50)

Checks that every public theorem of `KacDrumIsospectrality` depends only on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.card_conj_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_conj_fiber

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.conjInCount_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conjInCount_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.card_filter_conj_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_filter_conj_mem

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.sum_conjInCount' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_conjInCount

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.AlmostConjugate.card_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms AlmostConjugate.card_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.conj_mem_iff_smul_coe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conj_mem_iff_smul_coe

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.card_coe_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms card_coe_fiber

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.conjInCount_eq_card_fixedBy_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conjInCount_eq_card_fixedBy_mul

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.sunada_card_fixedBy_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sunada_card_fixedBy_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.charpoly_eq_of_intertwine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms charpoly_eq_of_intertwine

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gwwN_mul_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gwwN_mul_inv

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gwwD_mul_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gwwD_mul_inv

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gwwN_intertwine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gwwN_intertwine

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gwwD_intertwine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gwwD_intertwine

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.castQ_smul_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms castQ_smul_one

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.lap_intertwine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lap_intertwine

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gww_neumann_isospectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gww_neumann_isospectral

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gww_dirichlet_isospectral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gww_dirichlet_isospectral

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gww_boundary_counts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gww_boundary_counts

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gwwPt_common_fix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gwwPt_common_fix

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.gww_not_equivalent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gww_not_equivalent

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.quad_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quad_congr

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.torusMult_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms torusMult_congr

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.torusIsospectral_of_isometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms torusIsospectral_of_isometric

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.thetaPlus_term_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms thetaPlus_term_le

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.exp_neg_pi_mul_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exp_neg_pi_mul_lt_one

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.summable_thetaPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms summable_thetaPlus

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.thetaPlus_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms thetaPlus_nonneg

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.thetaPlus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms thetaPlus_le

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.tsum_int_eq_thetaPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tsum_int_eq_thetaPlus

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.jacobi_thetaPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms jacobi_thetaPlus

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.sqrt_mul_thetaPlus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_mul_thetaPlus

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.intervalHeatTrace_eq_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms intervalHeatTrace_eq_tsum

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.intervalHeatTrace_weyl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms intervalHeatTrace_weyl

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.intervalHeatTrace_remainder_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms intervalHeatTrace_remainder_le

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.tendsto_thetaPlus_inv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_thetaPlus_inv_zero

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.sqrt_mul_intervalHeatTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sqrt_mul_intervalHeatTrace

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.tendsto_sqrt_mul_intervalHeatTrace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_sqrt_mul_intervalHeatTrace

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.boxHeatTrace_tendsto_volume' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxHeatTrace_tendsto_volume

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.boxHeatTrace_volume_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxHeatTrace_volume_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectEig_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectEig_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGround_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGround_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGround_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGround_le

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGround_add_gap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGround_add_gap_le

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGround_add_gap_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGround_add_gap_mem

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGap_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGap_pos

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rectGround_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rectGround_mem

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.spec_ground_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms spec_ground_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.spec_gap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms spec_gap_eq

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.inv_sq_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inv_sq_inj

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rect_spectral_rigidity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rect_spectral_rigidity

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.rect_inverse_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rect_inverse_stability

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.boxEig_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms boxEig_lipschitz

/-- info: 'MathlibExt.Analysis.SpectralGeometry.KacDrumIsospectrality.kac_drum_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms kac_drum_capstone
