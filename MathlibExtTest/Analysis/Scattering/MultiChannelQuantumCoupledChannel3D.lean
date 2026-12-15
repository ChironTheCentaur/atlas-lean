/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D

/-!
# Multi-channel quantum coupled-channel scattering: axiom checks

Confirms every theorem of
`MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D` depends only on the
standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D

open MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.chanK_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chanK_pos_iff

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.chanK_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chanK_sq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.chanK_sq_sub_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms chanK_sq_sub_sq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.openChannels_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms openChannels_mono

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.closed_decay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closed_decay

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.hasDerivAt_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.deriv2_expPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms deriv2_expPhase

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.coordLap_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordLap_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.conjTranspose_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conjTranspose_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.mul_conjTranspose_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_conjTranspose_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.isUnit_one_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.isUnit_one_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnit_one_add

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.commute_one_sub_one_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commute_one_sub_one_add

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.nonsing_inv_mul_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonsing_inv_mul_comm

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.cayleyS_mem_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayleyS_mem_unitary

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.cayleyS_transpose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayleyS_transpose

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.cayleyS_sub_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayleyS_sub_one

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.cayleyS_I_smul_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cayleyS_I_smul_one

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_bornPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornPhase

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.continuous_bornPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_bornPhase

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.integrable_bornPhase_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_bornPhase_mul

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornAmp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornAmp_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_conj

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornAmp_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_bornAmp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_bornAmp_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_smul_add_smul_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_add_smul_sq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.exists_unit_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_eq_one_of_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_eq_one_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.exists_unit_transfer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_unit_transfer

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.fourier_eq_bornAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_bornAmp

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.exists_transfer_of_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transfer_of_annulus

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.fourier_eq_of_bornAmp_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_eq_of_bornAmp_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_fourier_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fourier_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.exists_energy_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_energy_annulus

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.fourier_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.eq_of_fourier_eq_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_fourier_eq_of_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.eq_of_bornAmp_eq_energies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_bornAmp_eq_energies

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.norm_smul_sub_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_smul_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.tendsto_div_norm_smul_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_div_norm_smul_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.tendsto_norm_smul_sub_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_norm_smul_sub_sub

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornPhase_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornPhase_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.tendsto_bornField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_bornField

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.coordLap_const_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordLap_const_mul

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.free_coupled_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms free_coupled_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornK_isHermitian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornK_isHermitian

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.bornS_mem_unitary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornS_mem_unitary

/--
info: 'MathlibExt.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D.multiChannelQuantumCoupledChannel3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiChannelQuantumCoupledChannel3D

end MathlibExtTest.Analysis.Scattering.MultiChannelQuantumCoupledChannel3D
