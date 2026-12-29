/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D

set_option autoImplicit false

open Set Real InnerProductGeometry
  MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
  MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D

/-! Test twin of `CurvedHerglotzLensRigidity3D`: statement re-checks in `ℝ³`, the hypotheses of
the main theorems met by a strongly curved medium, and exact axiom checks. -/

/-- The orthonormal pair of `ℝ³` used below. -/
example : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 ∧
    ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 ∧
    inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) = 0 :=
  ⟨by simp, by simp, by simp [EuclideanSpace.inner_single_left]⟩

/-- `lens_rigidity_3D_of_one_distance` applies to `n₁ = n₂ = 1 + 10 r²` in `ℝ³`, with a real
scattered pair at inclination `π/4`. -/
example : EqOn (quadIndex 1 10) (quadIndex 1 10) (Icc 0 1) := by
  have h := quadIndex_isSimpleHerglotzRadial (R := 1) (c₀ := 1) (c₁ := 10) one_pos one_pos
    (by norm_num)
  have hα : π / 4 ∈ Ioo 0 (π / 2) := ⟨by positivity, by linarith [pi_pos]⟩
  obtain ⟨x, y, hx, hy, hang⟩ := exists_sphere_pair_angle' (R := 1) one_pos
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
    (by simp) (by simp) (by simp [EuclideanSpace.inner_single_left]) (scatAngle_mem one_pos h hα)
  exact lens_rigidity_3D_of_one_distance one_pos (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) (by simp) (by simp)
    (by simp [EuclideanSpace.inner_single_left]) h h (fun _ _ _ _ hr => hr) hα
    ⟨hx, hy, hang⟩ rfl

example {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (h : IsSimpleHerglotzRadial n R)
    (hRR : n R = 1 + 10 * R ^ 2)
    (hrel : ∀ x y : EuclideanSpace ℝ (Fin 3), ∀ α ∈ Ioo 0 (π / 2),
      lensRel n R x α y → lensRel (quadIndex 1 10) R x α y) :
    ∀ r ∈ Icc 0 R, n r = 1 + 10 * r ^ 2 :=
  quadIndex_lens_rigidity_3D_example hR h hRR hrel

example : (quadIndex 1 10 1 ≠ quadIndex 3 30 1) :=
  (quadIndex_lens_ambiguity (V := EuclideanSpace ℝ (Fin 3)) one_pos).2.2.2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.rayAngle_scaleIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rayAngle_scaleIdx

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.rayTime_scaleIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rayTime_scaleIdx

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.scatAngle_scaleIdx' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms scatAngle_scaleIdx

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_rigidity_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_rigidity_normalized

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_rigidity_up_to_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_rigidity_up_to_scale

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_data_scaling_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_data_scaling_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_rigidity_3D_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_rigidity_3D_normalized

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.lens_rigidity_3D_of_one_distance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms lens_rigidity_3D_of_one_distance

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.rayTime_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms rayTime_pos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.quadIndex_lens_ambiguity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_lens_ambiguity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedHerglotzLensRigidity3D.quadIndex_lens_rigidity_3D_example' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms quadIndex_lens_rigidity_3D_example
