/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D`

An axiom guard, and the theorem applied to the Euclidean pair with `R = 1 < R' = 2`: every
hypothesis other than the injectivity (the output of `V6`) is discharged, the lens data on the
larger sphere by the chord itself and the flow by `euclidChordFlow` on the larger shell.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D

/-- The Euclidean pair on the shells `1/2 ≤ ‖x‖ ≤ 1` (data) and `1/2 ≤ ‖x‖ ≤ 2` (exits), with the
injectivity at the exit sphere as the only input. -/
example (hinj : CollarGradInjectivityExit euclid3D (fun _ _ _ => 0)
      (euclidChordFlow (1 / 2) 2).DΦ₂ (1 / 2) 1 2) :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 := by
  obtain ⟨hb, -, hconf, hf, -⟩ := v7_hyps_euclid (1 / 2) 1 2
  exact v7_of_lensData_exit (by norm_num) (by norm_num) (by norm_num) one_pos hb hb hconf hf
    (fun _ _ => rfl) (euclidChordFlow (1 / 2) 2)
    (fun γ γ' γ'' T hγ _ _ => ⟨γ, γ', γ'', hγ, rfl, rfl, rfl, rfl⟩) hinj

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D.v7_of_lensData_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms v7_of_lensData_exit

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapRigidityExit3D.v7' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms v7

/-- `v7` on the Euclidean pair, from the lens data on the smaller sphere `S_1` only. -/
example (hinj : CollarGradInjectivityExit euclid3D (fun _ _ _ => 0)
      (euclidChordFlow (1 / 2) 2).DΦ₂ (1 / 2) 1 2) :
    ∀ z ∈ outerShell3D (1 / 2) 1, (fun _ : E3 => (0 : ℝ)) z = 0 := by
  obtain ⟨hb, hconv, hconf, hf, hlens⟩ := v7_hyps_euclid (1 / 2) 1 2
  exact v7 _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num) one_pos hb hb
    hconv hconf hf (fun _ _ => rfl) (euclidChordFlow (1 / 2) 2) hlens hinj
