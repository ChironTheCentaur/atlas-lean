/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/-!
# Axiom-Hygiene Tests for `SquareIntegrableContrastUniqueContinuation3DND`

Verifies that every theorem of the DT closure link-1 `L²`-contrast module
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

open MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.ae_norm_le_tsum_norm_mFourierCoeff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_norm_le_tsum_norm_mFourierCoeff

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.sq_tsum_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_tsum_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.ae_eq_zero_of_mFourierCoeff_relation_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_mFourierCoeff_relation_split

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.hahnerSymbol_re_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerSymbol_re_three

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.hahnerSymbol_im_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerSymbol_im_three

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.latticeWeight_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms latticeWeight_pos

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.odd_sq_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms odd_sq_bounds

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.inv_sq_sum_le_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_sq_sum_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.inv_far_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_far_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.inv_near_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_near_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.inv_normSq_hahnerSymbol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_hahnerSymbol_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.latticeWeight_rpow_neg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms latticeWeight_rpow_neg_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.summable_latticeWeight_rpow_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_latticeWeight_rpow_neg

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.summable_latticeWeight_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_latticeWeight_inv

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.boxIndicator_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxIndicator_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.summable_boxIndicator_and_tsum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_boxIndicator_and_tsum_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.summable_prod3_and_tsum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_prod3_and_tsum

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.summable_and_tsum_inv_normSq_hahnerSymbol_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_and_tsum_inv_normSq_hahnerSymbol_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.exists_integral_sq_norm_tail_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_integral_sq_norm_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.ae_eq_zero_of_isVeryWeakSchrodingerSol_split_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_isVeryWeakSchrodingerSol_split_of_forall

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.ae_eq_zero_of_isVeryWeakSchrodingerSol_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_isVeryWeakSchrodingerSol_split

/--
info: 'MathlibExt.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND.helmholtz_unique_continuation_L2_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_unique_continuation_L2_3D

end MathlibExtTest.Analysis.Scattering.SquareIntegrableContrastUniqueContinuation3DND
