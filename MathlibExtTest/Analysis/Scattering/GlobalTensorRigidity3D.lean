/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D`

* `isPotAE_zero_of_empty` on a model: `Ω_1 = ∅` for `x̃ = 0` on `ℝ`.
* Axiom guards for every theorem of the module.
-/

namespace MathlibExtTest.Analysis.Scattering.GlobalTensorRigidity3D

open Set MathlibExt.Analysis.Scattering MathlibExt.Analysis.Scattering.TensorLayerStripping3D
open MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D

example : TauChartFamily3D.IsPotAE (MeasureTheory.volume : MeasureTheory.Measure ℝ)
    (fun _ : ℝ => (0 : ℝ)) (fun _ _ => (1 : ℝ)) (fun _ => True) (fun _ => (0 : ℝ)) 1
    (0 : ℝ → ℝ) :=
  isPotAE_zero_of_empty (by ext p; simp [Omega]) trivial

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.isPotAE_zero_of_empty'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.isPotAE_zero_of_empty

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.global_tensor_rigidity'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.global_tensor_rigidity

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.capWrapper_of_split'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.capWrapper_of_split

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ae_closedShell_of_ae_shell'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ae_closedShell_of_ae_shell

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.global_tensor_rigidity_true'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.global_tensor_rigidity_true

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.omega_shellXt_top'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.omega_shellXt_top

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_add

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsG_eq_dsE'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsG_eq_dsE

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.edsE_eq_zero_of_basis'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.edsE_eq_zero_of_basis

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_eq_zero_iff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnAE_dsE'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnAE_dsE

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.chrBil_symm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.chrBil_symm

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnTau_shell_dsE'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnTau_shell_dsE

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.bilin_eq_sum_basis'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.bilin_eq_sum_basis

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.measurable_famWindow'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.measurable_famWindow

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_BFw_conjDown'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_BFw_conjDown

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_normalFn_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_normalFn_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_normalFn_ae'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.nullG_normalFn_ae

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ntOfLin_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ntOfLin_apply

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.normalUpperBound_ntOfLin'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.normalUpperBound_ntOfLin

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.admE_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.admE_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.admE_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.admE_add

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_add

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_sub

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_admSub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_admSub

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_uc'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_uc

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_cutoff'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_congr_pt'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.dsE_congr_pt

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.glue_of_agree'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.glue_of_agree

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.L2Loc.clm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.L2Loc.clm

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_collar_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_collar_zero

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.constBallE_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.constBallE_mem

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.constBallE_not_mem'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.constBallE_not_mem

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.ds_eq_zero_off'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.ds_eq_zero_off

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.supp_of_potential'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.supp_of_potential

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_shellAdm_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellBdry_shellAdm_sub

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellXt_nonpos_or'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.shellXt_nonpos_or

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnTau_shellAdm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ucOnTau_shellAdm

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.NormalKernelCoVAE.toCoV'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.NormalKernelCoVAE.toCoV

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.chordNull_of_nullG'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.chordNull_of_nullG

/--
info: 'MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.layer_of_geod'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.GlobalTensorRigidity3D.ShellData.layer_of_geod

end MathlibExtTest.Analysis.Scattering.GlobalTensorRigidity3D
