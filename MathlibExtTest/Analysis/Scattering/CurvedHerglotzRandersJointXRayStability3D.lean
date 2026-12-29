/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D

set_option autoImplicit false

open Set Real MeasureTheory
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzOneFormShellXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzSym2TensorXRayStability3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLinearizedRandersRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)
local notation "u₀" => (EuclideanSpace.single (0 : Fin 3) (1 : ℝ) : E3)
local notation "u₁" => (EuclideanSpace.single (1 : Fin 3) (1 : ℝ) : E3)

/-! Test twin of `CurvedHerglotzRandersJointXRayStability3D`: the joint headline for
`n = 1 + 10 r²` in `ℝ³`, the witness in the unit ball of `ℝ³`, and exact axiom checks. -/

/-- Joint shell stability, `n = 1 + 10 r²`, `R = 1`, `r₀ = 1/2`: the radial derivative `n'` it
produces is the derivative of `n`. -/
example : ∃ n' : ℝ → ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (quadIndex 1 10) (n' r) r :=
  let ⟨n', hn', _⟩ := curved_herglotz_randers_joint_shell_stability_3D (r₀ := 1 / 2) one_pos
    (quadIndex_isC2SimpleHerglotzRadial (c₀ := 1) (c₁ := 10) one_pos one_pos (by norm_num))
    ⟨by norm_num, by norm_num⟩ 1 1 1 2 1 1 1 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  ⟨n', hn'⟩

/-- Witness in the unit ball of `ℝ³`, `r₀ = 1/2`, `a = e₁`, `b = e₂`: both parts are non-zero
and both conclusions hold. -/
example : ∀ ε' : ℝ, 0 < ε' → ∃ ε > 0, ∃ t > 0,
    tanMetric ε ((1 / 2 : ℝ) • u₁) u₀ u₀ = ε * (1 / 2) ^ 2 ∧
    ‖shellTangential (fun _ : E3 => t • u₀) 1 ((1 / 2 : ℝ) • u₁)‖ = t * 1 / (1 / 2) := by
  intro ε' hε'
  obtain ⟨n', -, h⟩ := randers_joint_shell_example_3D (r₀ := 1 / 2) (a := u₀) (b := u₁)
    one_pos ⟨by norm_num, by norm_num⟩ (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left])
  obtain ⟨-, -, ε, hε, t, ht, -, -, -, -, -, hval, hnorm, -, -⟩ := h ε' hε'
  exact ⟨ε, hε, t, ht, hval, hnorm⟩

/-! ### Axiom checks -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D.reverseCurve_in_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms reverseCurve_in_shell

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D.randers_data_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms randers_data_split

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D.curved_herglotz_randers_joint_shell_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms curved_herglotz_randers_joint_shell_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzRandersJointXRayStability3D.randers_joint_shell_example_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms randers_joint_shell_example_3D
