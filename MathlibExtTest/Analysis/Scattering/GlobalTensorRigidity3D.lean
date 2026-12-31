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

end MathlibExtTest.Analysis.Scattering.GlobalTensorRigidity3D
