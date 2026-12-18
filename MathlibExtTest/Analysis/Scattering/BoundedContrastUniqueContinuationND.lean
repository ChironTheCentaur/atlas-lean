/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/-!
# Axiom-Hygiene Tests for `BoundedContrastUniqueContinuationND`

Verifies that every theorem of the bounded-contrast unique continuation module (DT closure link 1, rung R4)
depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.BoundedContrastUniqueContinuationND

open MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.ae_eq_zero_of_mFourierCoeff_relation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_mFourierCoeff_relation

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.measurableSet_unitCube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableSet_unitCube

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.cubeRep_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cubeRep_mem

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.measurePreserving_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.measurableEmbedding_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableEmbedding_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.coe_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coe_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.integral_comp_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.mFourierCoeff_comp_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourierCoeff_comp_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.memLp_comp_cubeRep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_comp_cubeRep

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.mFourier_neg_coe_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mFourier_neg_coe_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.chartScale_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartScale_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.chartScale_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartScale_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.measurableEmbedding_affineChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurableEmbedding_affineChart

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.measurePreserving_affineChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurePreserving_affineChart

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.integral_comp_affineChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_comp_affineChart

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.hahnerSymbol_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerSymbol_im

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.two_pi_mul_le_norm_hahnerSymbol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms two_pi_mul_le_norm_hahnerSymbol

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.hahnerExp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hahnerExp_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.laplacian_cexp_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_cexp_affine

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.chartInv_affineChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chartInv_affineChart

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.testExp_eq_cexp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms testExp_eq_cexp

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.testLin_basisFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms testLin_basisFun

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.laplacian_testExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_testExp

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.contDiff_testExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_testExp

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.testExp_affineChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms testExp_affineChart

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.integral_testExp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_testExp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.boxSide_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSide_pos

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.mem_unitCube_of_affineChart_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_unitCube_of_affineChart_mem

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.ae_eq_zero_of_isVeryWeakSchrodingerSol_of_forall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_isVeryWeakSchrodingerSol_of_forall

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.ae_eq_zero_of_isVeryWeakSchrodingerSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_zero_of_isVeryWeakSchrodingerSol

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.helmholtz_unique_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_unique_continuation

/--
info: 'MathlibExt.Analysis.Scattering.BoundedContrastUniqueContinuationND.helmholtz_unique_continuation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz_unique_continuation_3D

end MathlibExtTest.Analysis.Scattering.BoundedContrastUniqueContinuationND
