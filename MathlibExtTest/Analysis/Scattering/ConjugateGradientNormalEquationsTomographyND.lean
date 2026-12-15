/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND

/-!
# Axiom-Hygiene Tests for `ConjugateGradientNormalEquationsTomographyND`

Verifies that every theorem of the CGLS / CGNE normal-equations module (Track T, rung T3) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND

open MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_sq

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_eq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_eq_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_add_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_sub_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_sub_comm

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.eucl_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eucl_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.dotProduct_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dotProduct_normal

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.energyNorm_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energyNorm_normal

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.posDef_normal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms posDef_normal

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.normal_rhs_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_rhs_sub

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.normal_lsSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_lsSol

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.resid_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resid_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.lsSol_resid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsSol_resid_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.krylov_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms krylov_mono

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.self_mem_krylov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms self_mem_krylov

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.mulVec_mem_krylov'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mulVec_mem_krylov'

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.aeval_mulVec_mem_krylov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aeval_mulVec_mem_krylov

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.mem_krylov_self_of_posDef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_krylov_self_of_posDef

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_sub_mem_krylov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_sub_mem_krylov

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_resid_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_resid_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_resid_succ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_resid_succ_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_resid_antitone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_resid_antitone

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_error_le_chebyshev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_error_le_chebyshev

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.sqrt_sq_div_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sqrt_sq_div_sq

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_error_le_sv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_error_le_sv

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_resid_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_resid_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_eq_lsSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_eq_lsSol

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.landweber_sub_mem_krylov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_sub_mem_krylov

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_resid_le_landweber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_resid_le_landweber

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgls_error_le_landweber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgls_error_le_landweber

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.resid_le_at_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resid_le_at_dim

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.morozovIndex_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms morozovIndex_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.resid_morozovIndex_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resid_morozovIndex_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.lt_resid_of_lt_morozovIndex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_resid_of_lt_morozovIndex

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.morozov_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms morozov_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.posDef_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.posDef_gram

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.gram_inv_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.gram_inv_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.mulVec_mnSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.mulVec_mnSol

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.mnSol_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.mnSol_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.energyNorm_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.energyNorm_gram

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.cgne_error_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.cgne_error_le

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.cgne_error_le_sv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.cgne_error_le_sv

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.Craig.cgne_eq_mnSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Craig.cgne_eq_mnSol

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgRate_le_landweberRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgRate_le_landweberRate

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cgRate_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgRate_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.cg_bound_le_of_iterations' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cg_bound_le_of_iterations

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.landweber_iterations_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_iterations_lower

/--
info: 'MathlibExt.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND.quadratic_speedup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadratic_speedup

end MathlibExtTest.Analysis.Scattering.ConjugateGradientNormalEquationsTomographyND
