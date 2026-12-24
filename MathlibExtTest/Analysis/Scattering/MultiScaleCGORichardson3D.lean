/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D

/-!
# Tests and axiom guards for `MultiScaleCGORichardson3D` (AH18)

Verifies that every headline theorem in `MultiScaleCGORichardson3D` depends strictly on
the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.sum_richardsonWeight_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_richardsonWeight_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.sum_richardsonWeight_mul_dyadicNode_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_richardsonWeight_mul_dyadicNode_pow

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.sum_abs_richardsonWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_abs_richardsonWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.norm_richardson_cancel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_richardson_cancel_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.abs_sqrt_one_add_sub_sqrtPoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_one_add_sub_sqrtPoly_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.norm_faddeevInvCoeff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_faddeevInvCoeff_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.norm_inv_faddeevEigG_sub_expansion_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inv_faddeevEigG_sub_expansion_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.tsum_inv_latWeight3_pow_four_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tsum_inv_latWeight3_pow_four_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.inWeightedWiener_l1Conv_and_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inWeightedWiener_l1Conv_and_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.smoothClass_mem_weightedWiener' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smoothClass_mem_weightedWiener

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.inWeightedWiener_cgoExpCoeff_and_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inWeightedWiener_cgoExpCoeff_and_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.cgoRemainderG_expansion_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cgoRemainderG_expansion_3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.norm_richardsonCgoPairing_sub_fourier_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_richardsonCgoPairing_sub_fourier_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiScaleCGORichardson3D.multiscale_cgo_richardson_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiscale_cgo_richardson_3D_capstone

#check @multiscale_cgo_richardson_3D_capstone
