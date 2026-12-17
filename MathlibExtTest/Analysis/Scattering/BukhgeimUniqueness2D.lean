/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

/-!
# Bukhgeim Uniqueness in Two Dimensions: API Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimUniqueness2D

open MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.IsC1c.isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.IsC1c.isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eLpNorm_annulus_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eLpNorm_annulus_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_isC1c_approx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_isC1c_approx

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_of_eventually_largeTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_of_eventually_largeTau

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_twistedDbarInv_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_twistedDbarInv_le'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_dInv_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_dInv_le'

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.tendsto_twistedDbarInv_largeTau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.tendsto_twistedDbarInv_largeTau

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.tendsto_opNorm_twistedDbarInv_comp_dInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.tendsto_opNorm_twistedDbarInv_comp_dInv

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.cgoOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.cgoOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_cgoOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_cgoOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_le_two_mul_of_eq_apply_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_le_two_mul_of_eq_apply_add

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_smul

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_dInv_potentialOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_dInv_potentialOp_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_remainder_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_remainder_decay

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.rpow_two_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.rpow_two_half

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_integral_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.norm_integral_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_integral_phase_mul_twistedDbarInv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_norm_integral_phase_mul_twistedDbarInv_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isC1c_sub

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.memLp_conj_lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.memLp_conj_lp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eLpNorm_conj_lp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eLpNorm_conj_lp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_pairing_sub_moment_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_pairing_sub_moment_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeimMoment_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeimMoment_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_zero_of_moment_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_zero_of_moment_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isWeakSol_cgoExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isWeakSol_cgoExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isWeakSol_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.isWeakSol_conj

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.cgoExp_mul_conj_cgoExp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.cgoExp_mul_conj_cgoExp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_nnreal_bound_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_nnreal_bound_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_of_cgo_orthogonal_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_of_cgo_orthogonal_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeim_uniqueness_of_isLipc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeim_uniqueness_of_isLipc

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_nnreal_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.exists_nnreal_bound

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_of_cgo_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.eq_of_cgo_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeim_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimUniqueness2D.bukhgeim_uniqueness

end MathlibExtTest.Analysis.Scattering.BukhgeimUniqueness2D
