/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND

/-!
# Axiom-Hygiene Tests for `CompressedSensingSparseScattererL1TomographyND`

Verifies that every theorem of the compressed-sensing sparse-scatterer module (null-space property
⇔ exact basis-pursuit recovery, coherence ⇒ robust null-space property, `ℓ¹` stability and
noisy support recovery, the ISTA `O(1/k)` rate, unit Born columns, and the `2 × 4` partial-DFT
witness) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND

open MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.meas_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meas_sub

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.meas_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meas_neg

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.l1On_add_compl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1On_add_compl

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.l1On_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1On_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.eq_zero_of_l1_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_l1_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.norm_le_l1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_l1

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.supp_restrict_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms supp_restrict_subset

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.l1_split_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1_split_le

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.bp_unique_of_nsp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bp_unique_of_nsp

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.nsp_of_bp_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsp_of_bp_unique

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.nsp_iff_bp_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsp_iff_bp_unique

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.isBPSolution_iff_of_nsp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isBPSolution_iff_of_nsp

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.nsp_of_robustNSP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsp_of_robustNSP

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.inner_meas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_meas

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.norm_coord_le_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_coord_le_coherence

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.robustNSP_of_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms robustNSP_of_coherence

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.rho_lt_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rho_lt_one

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.nsp_of_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nsp_of_coherence

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.l1_sub_le_of_robustNSP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms l1_sub_le_of_robustNSP

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.bpdn_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bpdn_error_le

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.sparse_scatterer_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sparse_scatterer_recovery

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.exact_support_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exact_support_recovery

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.threshold_eq_supp_of_l1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threshold_eq_supp_of_l1

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.threshold_support_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threshold_support_eq

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.soft_subgrad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms soft_subgrad

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.sqn_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqn_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.lsq_expand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsq_expand

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.ista_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ista_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.ista_key' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ista_key

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.ista_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ista_descent

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.ista_telescope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ista_telescope

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.ista_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ista_rate

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.meas_bornCol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms meas_bornCol

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.norm_bornCol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornCol

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.unitCols_bornCol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unitCols_bornCol

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.exp_pi_half_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exp_pi_half_mul

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.wcol_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wcol_apply

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.wcol_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wcol_inner

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.witness_unitCols' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_unitCols

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.witness_coherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_coherence

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.witness_coherence_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_coherence_lt

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.witness_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_recovery

/--
info: 'MathlibExt.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND.witness_two_sparse_collision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms witness_two_sparse_collision

end MathlibExtTest.Analysis.Scattering.CompressedSensingSparseScattererL1TomographyND
