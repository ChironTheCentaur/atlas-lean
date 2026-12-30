/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D`
-/

open MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D
open Metric Set

/--
info: 'MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D.dist_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_radial

/--
info: 'MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D.exists_shell_subset_of_cover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shell_subset_of_cover

/--
info: 'MathlibExt.Analysis.Scattering.LensCoverCollarInjectivity3D.exists_shell_eq_zero_of_lenses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_shell_eq_zero_of_lenses

/-- Non-vacuity: a field that is `1` deep inside (`‖z‖ ≤ 1/2`) and `0` near the unit sphere meets
the lens hypothesis with lenses `ball p (1/4)`, and the headline returns a shell on which it
vanishes, although it does not vanish on the whole ball. -/
example : ∃ δ > 0, ∃ δ' > 0, δ' ≤ δ ∧
    ((fun _ : ℝ => True) δ → ∀ z : EuclideanSpace ℝ (Fin 3), 1 - δ' ≤ ‖z‖ → ‖z‖ ≤ 1 →
      (if ‖z‖ ≤ 1 / 2 then (1 : ℝ) else 0) = 0) := by
  refine exists_shell_eq_zero_of_lenses one_pos (fun _ => True) (fun _ _ _ h => h)
    (fun z : EuclideanSpace ℝ (Fin 3) => if ‖z‖ ≤ 1 / 2 then (1 : ℝ) else 0)
    (fun p => ball p (1 / 4)) (fun _ => 1) fun p hp => ⟨isOpen_ball, mem_ball_self (by norm_num),
      one_pos, fun _ z hz _ => ?_⟩
  rw [mem_sphere_zero_iff_norm] at hp
  rw [mem_ball, dist_eq_norm] at hz
  have h1 : ‖p‖ ≤ ‖z‖ + ‖z - p‖ := by
    calc ‖p‖ = ‖z - (z - p)‖ := by simp
      _ ≤ ‖z‖ + ‖z - p‖ := norm_sub_le _ _
  have : ¬ ‖z‖ ≤ 1 / 2 := by intro h; linarith
  split_ifs; rfl

/-- The field of the previous example does not vanish at the centre. -/
example : (if ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 / 2 then (1 : ℝ) else 0) ≠ 0 := by simp
