/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D

/-!
# Bounded-contrast CGO solutions: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimNeumannCGO2D

open MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.fderiv_dbar_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.fderiv_dbar_apply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.laplacian_eq_four_dz_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.laplacian_eq_four_dz_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.contDiff_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.contDiff_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.eq_dInv_of_neumann' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.eq_dInv_of_neumann

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.integrable_lp_mul_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.integrable_lp_mul_bdd

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.integrable_of_bdd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.integrable_of_bdd

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumann_cgo_weak_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumann_cgo_weak_pde

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannSol_cgo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannSol_cgo

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.norm_mulOp_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.norm_mulOp_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.norm_bukhgeimPhase_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.norm_bukhgeimPhase_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_of_lipschitz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_of_lipschitz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.ae_norm_bukhgeimPhase_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.ae_norm_bukhgeimPhase_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_innerMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_innerMult

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_outerMult' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_mulOp_outerMult

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannOp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannInit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannInit

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannInit_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannInit_affine

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannSol_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.neumannSol_affine

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannSol_centre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannSol_centre

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannSol' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimNeumannCGO2D.continuous_neumannSol

end MathlibExtTest.Analysis.Scattering.BukhgeimNeumannCGO2D
