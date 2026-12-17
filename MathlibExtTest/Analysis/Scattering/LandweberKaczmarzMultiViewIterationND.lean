/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND

/-!
# Axiom-Hygiene Tests for `LandweberKaczmarzMultiViewIterationND`

Verifies that every theorem of the nonlinear Landweber / loping Landweber–Kaczmarz module (Track R,
rung R4) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND

open MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.tangentialCone_linear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangentialCone_linear

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.norm_deriv_le_of_tangentialCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_deriv_le_of_tangentialCone

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.norm_sub_le_of_tangentialCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_le_of_tangentialCone

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweberStep_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweberStep_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.descent_of_step' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms descent_of_step

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.one_sub_two_mul_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sub_two_mul_pos

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.lkConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lkConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweberStep_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweberStep_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweber_discrepancy_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_discrepancy_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweber_discrepancy_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_discrepancy_stop

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweber_exact_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_exact_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.abs_inner_landweberStep_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_inner_landweberStep_le

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweber_tendsto_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_tendsto_solution

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.LopingKaczmarz.lkStep_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LopingKaczmarz.lkStep_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.LopingKaczmarz.lkIter_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LopingKaczmarz.lkIter_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.LopingKaczmarz.lkIter_discrepancy_stop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LopingKaczmarz.lkIter_discrepancy_stop

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.LopingKaczmarz.lkIter_exact_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms LopingKaczmarz.lkIter_exact_descent

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.norm_sub_adjoint_comp_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_adjoint_comp_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.linearLandweber_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearLandweber_rate

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.continuousAt_of_tangentialCone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousAt_of_tangentialCone

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.tendsto_landweberIter_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_landweberIter_data

/--
info: 'MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND.landweber_discrepancy_regularization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms landweber_discrepancy_regularization

end MathlibExtTest.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND
