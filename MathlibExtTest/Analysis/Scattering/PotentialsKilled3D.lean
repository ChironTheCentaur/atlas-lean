/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PotentialsKilled3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PotentialsKilled3D`
-/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PotentialsKilled3D

/-- The control value at `F = 0` is `4`. -/
example (χ : ℝ → ℝ) :
    (modelFamily 1 1 0 χ).BF 0 ((modelChart 1 1 0).dsF 0 ctrlV) ctrlZ 0 0 = 4 := by
  rw [control_BF]; simp

/-- The control curve is in the region at `t = 0` and not at `t = 1`. -/
example (χ : ℝ → ℝ) : (modelFamily 1 1 0 χ).γ ctrlZ 0 0 0 ∈ (modelChart 1 1 0).region ∧
    (modelFamily 1 1 0 χ).γ ctrlZ 0 0 1 ∉ (modelChart 1 1 0).region := by
  rw [ctrl_in, ctrl_in]; norm_num

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsKilled3D.BF_dsF_eq_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BF_dsF_eq_sub

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsKilled3D.BF_dsF_eq_zero_of_exit'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms BF_dsF_eq_zero_of_exit

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsKilled3D.control_BF_ne_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms control_BF_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsKilled3D.potSpace_killed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms potSpace_killed
