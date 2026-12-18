/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

/-!
# Bukhgeim CGO Weak PDE on a Disc: API Checks

Verifies the main theorems of `MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D` and confirms
they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimCGOWeakPDE2D

open MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.fderiv_apply_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.fderiv_apply_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.polar_integrand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.polar_integrand_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_angular_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_angular_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_radial

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbar_div_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbar_div_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_schurOp_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_schurOp_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_cauchyKernel_mul_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_cauchyKernel_mul_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_conjCauchyKernel_mul_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_conjCauchyKernel_mul_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbarInv_mul_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbarInv_mul_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dInv_mul_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dInv_mul_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_twistedDbarInv_mul_dbar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_twistedDbarInv_mul_dbar

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dbar_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dbar_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dz_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dz_mul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dbar_eq_zero_of_differentiableAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dbar_eq_zero_of_differentiableAt

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dz_conj_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.dz_conj_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.laplacian_eq_four_dbar_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.laplacian_eq_four_dbar_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.contDiff_dz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.contDiff_dz

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbar_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.integral_dbar_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeimPhase_neg_mul_cgoExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeimPhase_neg_mul_cgoExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeimPhase_mul_conj_cgoExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeimPhase_mul_conj_cgoExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.cgo_weak_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.cgo_weak_pde

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeim_cgo_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimCGOWeakPDE2D.bukhgeim_cgo_solution

end MathlibExtTest.Analysis.Scattering.BukhgeimCGOWeakPDE2D
