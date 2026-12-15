/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND`

Axiom hygiene (one `#guard_msgs` guard per theorem: exactly `[propext, Classical.choice,
Quot.sound]`) and small regression checks for the optimal-experimental-design module.
-/

namespace MathlibExtTest.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND

open MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.posSemidef_fisher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posSemidef_fisher

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.trace_transpose_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_transpose_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.trace_fisher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_fisher

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frobSq_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frobSq_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frobSq_sub_smul_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_sub_smul_one

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.card_mul_frobSq_sub_sq_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_mul_frobSq_sub_sq_trace

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.sq_trace_le_card_mul_frobSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_trace_le_card_mul_frobSq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.isTight_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTight_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.sq_trace_eq_card_mul_frobSq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_trace_eq_card_mul_frobSq_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.sub_mul_inv_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sub_mul_inv_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.trace_sub_mul_inv_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_sub_mul_inv_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.posSemidef_sub_mul_inv_mul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posSemidef_sub_mul_inv_mul_sub

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.card_sq_le_trace_mul_trace_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_sq_le_trace_mul_trace_inv

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.card_sq_eq_trace_mul_trace_inv_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms card_sq_eq_trace_mul_trace_inv_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.isTight_of_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTight_of_eigenvalues

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.eigenvalues_of_isTight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalues_of_isTight

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.isTight_iff_eigenvalues' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isTight_iff_eigenvalues

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.trace_eq_sum_eigenvalues_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_eq_sum_eigenvalues_real

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.det_eq_prod_eigenvalues_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_eq_prod_eigenvalues_real

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.det_le_trace_div_card_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_le_trace_div_card_pow

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.det_eq_trace_div_card_pow_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms det_eq_trace_div_card_pow_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.minEig_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minEig_le

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.le_maxEig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_maxEig

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.minEig_le_trace_div_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minEig_le_trace_div_card

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.eigenvalues_eq_of_sum_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalues_eq_of_sum_eq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.minEig_eq_trace_div_card_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minEig_eq_trace_div_card_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.minEig_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minEig_pos

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.one_le_condNum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_le_condNum

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.condNum_eq_one_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condNum_eq_one_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frameOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frameOp_eq_fisher' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameOp_eq_fisher

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.trace_frameOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_frameOp

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frobSq_frameOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frobSq_frameOp

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.welch_frame_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms welch_frame_potential

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.welch_frame_potential_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms welch_frame_potential_eq_iff

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.welch_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms welch_coherence

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frameOp_stdBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameOp_stdBasis

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frameOp_icosaFrameOf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameOp_icosaFrameOf

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.frameOp_icosaFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms frameOp_icosaFrame

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.icosaFrameOf_norm_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms icosaFrameOf_norm_sq

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.icosaFrameOf_equiangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms icosaFrameOf_equiangular

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.icosaFrame_equiangular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms icosaFrame_equiangular

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.welch_ratio_icosa' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms welch_ratio_icosa

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.tight_isOptimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_isOptimal

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.fisher_tight_isOptimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fisher_tight_isOptimal

/--
info: 'MathlibExt.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND.optimalExperimentalDesignSensorPlacementTomographyND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optimalExperimentalDesignSensorPlacementTomographyND

/-! Regression checks. -/

example : frameOp (fun i : Fin 4 => (Pi.single i (1 : ℝ) : Fin 4 → ℝ)) = 1 :=
  frameOp_stdBasis

example : IsTight (frameOp (icosaFrameOf 2)) :=
  ⟨_, frameOp_icosaFrameOf 2⟩

example : IsTight (frameOp icosaFrame) :=
  ⟨_, frameOp_icosaFrame⟩

end MathlibExtTest.Analysis.Scattering.OptimalExperimentalDesignSensorPlacementTomographyND
