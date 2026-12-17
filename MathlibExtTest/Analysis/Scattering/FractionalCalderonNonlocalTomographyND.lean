/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND

/-!
# Tests for `MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND`

Axiom hygiene for every theorem of the fractional Calderón module: the fractional symbol, the
`L^∞` potential operator, the exterior value problem and its DtN pairing, the nonlocal
Alessandrini identity, Runge density, uniqueness, Fourier-mode recovery, stability, the toy
witness and the capstone. Each must depend only on `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MathlibExtTest.Analysis.Scattering.FractionalCalderonNonlocalTomographyND

open MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_zero

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_pos

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_smul

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_le_one_add_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_le_one_add_sq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracSymbol_le_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracSymbol_le_weight

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracEnergy_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracEnergy_symm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fracEnergy_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fracEnergy_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.mulOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.mulOp_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_ae

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.norm_mulOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mulOp_le

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.mulOp_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulOp_sub

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.inner_mulOp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mulOp_comm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.inner_mulOp_self_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mulOp_self_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.eq_zero_of_mulOp_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_zero_of_mulOp_const

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.realInnerL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms realInnerL_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.form_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.form_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.form_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.form_symm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.formV_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.formV_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.isCoercive_formV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.isCoercive_formV

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.exists_solve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.exists_solve

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.eq_zero_of_formV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.eq_zero_of_formV

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.corrector_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.corrector_spec

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_sub_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_sub_mem

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_weak

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_unique

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_congr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_congr

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_add

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.sol_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.sol_smul

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.dtn_eq_form_sol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.dtn_eq_form_sol

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.dtn_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.dtn_symm

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.dtn_congr_left' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.dtn_congr_left

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.dtn_congr_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.dtn_congr_right

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.dtn_of_mem_W' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.dtn_of_mem_W

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.alessandrini' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.alessandrini

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.mem_rungeSpace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.mem_rungeSpace

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.runge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.runge

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.eq_zero_of_inner_dense' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.eq_zero_of_inner_dense

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.tendsto_dtn_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.tendsto_dtn_sub

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.exists_runge_seq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.exists_runge_seq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.stability

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.stability_eps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.stability_eps

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.memLp_of_continuous_abs_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_of_continuous_abs_le_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.continuous_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_phase

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.memLp_cos_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_cos_phase

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.memLp_sin_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_sin_phase

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.inner_mulOp_toLp_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_mulOp_toLp_one

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.integrable_mul_trig' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_mul_trig

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fourierCoeff_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeff_eq

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.cosCoeff_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cosCoeff_sub

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.sinCoeff_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sinCoeff_sub

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fourierCoeff_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourierCoeff_sub

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.tendsto_cosCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.tendsto_cosCoeff

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.NonlocalModel.tendsto_sinCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms NonlocalModel.tendsto_sinCoeff

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.toyB0_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toyB0_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.toySingle_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toySingle_apply

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.toyModel_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toyModel_coercive

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.toyModel_UCP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toyModel_UCP

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.lp_const_one_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lp_const_one_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.toy_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toy_witness

/--
info: 'MathlibExt.Analysis.Scattering.FractionalCalderonNonlocalTomographyND.fractional_calderon_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fractional_calderon_capstone

end MathlibExtTest.Analysis.Scattering.FractionalCalderonNonlocalTomographyND
