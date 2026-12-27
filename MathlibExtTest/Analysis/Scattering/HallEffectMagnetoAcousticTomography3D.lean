/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D

/-!
# Axiom-Hygiene Tests for `HallEffectMagnetoAcousticTomography3D` (Track U, rung U2)

Every theorem of the MAT-MI module (source identity `∇·(σE × B₀) = ∇σ·(E × B₀)`,
constant-conductivity and single/two-experiment obstructions, self-consistent invisible witness,
three-experiment gradient and conductivity recovery, Fourier-side acoustic forward map, window
source recovery and the capstone) depends only on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D

open MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.lorentz_perp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lorentz_perp

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_sub_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_sub_mul

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_mul

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_eq_dot_curl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_eq_dot_curl

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_pd

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_pd_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_pd_comm

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiable_pd

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.current_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms current_apply

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.differentiable_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiable_current

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_current

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.curl_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms curl_current

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_current

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_add_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_add_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_parallel

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_eq_iff

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.linFun_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms linFun_apply

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_linFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_linFun

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.contDiff_linPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_linPot

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.efield_linPot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms efield_linPot

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_affine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_affine

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pd_exp_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_exp_coord

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.differentiable_sigmaW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiable_sigmaW

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_sigmaW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_sigmaW

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.invisible_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms invisible_witness

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.two_experiments_insufficient' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms two_experiments_insufficient

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.dataMatrix_mulVec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dataMatrix_mulVec

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_recover

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.fderiv_eq_zero_of_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_eq_zero_of_grad

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.grad_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms grad_sub

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.sigma_unique_up_to_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sigma_unique_up_to_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.sources_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sources_eq_iff

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.sigma_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sigma_unique

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.design_det' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms design_det

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.waveKernel_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms waveKernel_eq

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.waveKernel_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms waveKernel_zero

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.hasDerivAt_waveKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_waveKernel

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.hasDerivAt_cosPart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_cosPart

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pressureHat_ode' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pressureHat_ode

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.waveKernel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms waveKernel_pos

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.waveKernel_sphere_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms waveKernel_sphere_zero

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.readTime_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms readTime_mem

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.fourier_source_recover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fourier_source_recover

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.source_unique_of_pressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms source_unique_of_pressure

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.pressure_add_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pressure_add_const

/-- info: 'MathlibExt.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D.mat_mi_tomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mat_mi_tomography

end MathlibExtTest.Analysis.Scattering.HallEffectMagnetoAcousticTomography3D
