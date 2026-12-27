/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D

/-!
# 3D Dirac Spinor Inverse Scattering: API & Axiom Checks

Verifies every theorem of `MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D` and
confirms each depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.DiracSpinorInverseScattering3D

open MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_00' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_00

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_01' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_01

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_02' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_02

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_10' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_10

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_11' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_11

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_12' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_12

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_20

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_21' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_21

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm_22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm_22

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_anticomm

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.alpha_beta_anticomm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alpha_beta_anticomm

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.beta_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms beta_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.sym_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sym_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_algebra

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.differentiableAt_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pd

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pd_comm

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_dirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_dirac

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_dirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_dirac

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_add

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_const_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_const_smul

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_smul

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_add

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_const_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_const_smul

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_smul

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.differentiable_dirac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_dirac

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_squared_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_squared_potential

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_resolvent_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_resolvent_factor

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.lsSpinor_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lsSpinor_solves

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pd_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_pw

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_pw

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.energy_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_sq

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.symR_mul_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symR_mul_self

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.symR_spinorAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms symR_spinorAmp

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.dirac_pw_spinorAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dirac_pw_spinorAmp

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.ftI_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ftI_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.pw_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pw_overlap

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.bornAmp_potential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornAmp_potential

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.spinorAmp_e0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spinorAmp_e0

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.inner_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.overlap_one_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overlap_one_re

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.overlap_beta_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overlap_beta_re

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.norm_le_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_energy

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.le_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_energy

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.three_sq_le_energy_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_sq_le_energy_prod

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.three_sq_le_norm_overlap_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_sq_le_norm_overlap_one

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.three_sq_le_norm_overlap_beta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_sq_le_norm_overlap_beta

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.overlap_one_massless_backscatter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overlap_one_massless_backscatter

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.overlap_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms overlap_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.born_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_recovery

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.born_recovery_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_recovery_stable

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.integrable_ftI_integrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_ftI_integrand

/--
info: 'MathlibExt.Analysis.Scattering.DiracSpinorInverseScattering3D.born_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_uniqueness

end MathlibExtTest.Analysis.Scattering.DiracSpinorInverseScattering3D
