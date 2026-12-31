/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D`
-/

open MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.lensCapCoercivity_euclid_capWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lensCapCoercivity_euclid_capWeight

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.reflL_reflL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reflL_reflL

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.lt_norm_of_notMem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lt_norm_of_notMem

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.integrable_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_line

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.vecChordTransform_euclid_snd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecChordTransform_euclid_snd

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.abs_line_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_line_le

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.vecCapForm_euclid_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecCapForm_euclid_eq

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.vecLensCapCoercivity_euclidFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecLensCapCoercivity_euclidFlow

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.vecLensCapCoercivity_euclidFlow_glue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecLensCapCoercivity_euclidFlow_glue

/--
info: 'MathlibExt.Analysis.Scattering.FlatVecLensCapCoercivity3D.collarGradInjectivity_euclidFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarGradInjectivity_euclidFlow

/-- End to end on a concrete shell `1 ≤ ‖x‖ ≤ 2`: no hypothesis is left. -/
example : CollarGradInjectivity euclid3D (fun _ _ _ => 0) (euclidChordFlow 1 2).DΦ₂ 1 2 :=
  collarGradInjectivity_euclidFlow one_pos one_lt_two

/-- The glue form V6 consumes: flow package on `(r₀, R)`, estimate on the shell `r_c - 2η`. -/
example {r₀ R r_c d η : ℝ} {p : E3} (hR : 0 < R) (hrR : r_c ≤ R) (hp : ‖p‖ = r_c)
    (hd : 0 ≤ d) (hη : 0 < η) (hr₀ : 0 ≤ r₀) (h2 : 2 * η ≤ r_c - r₀) :
    VecLensCapCoercivity euclid3D (fun _ _ _ => 0) (euclidChordFlow r₀ R).DΦ₂ (r_c - 2 * η) R p d
      r_c η :=
  vecLensCapCoercivity_euclidFlow_glue hR hrR hp hd hη (by linarith)

/-- **The instance V6 consumes**: the lower face of the cap at depth `η` above `r₀ = r - 2η`. -/
example {R r d η : ℝ} {x₀ : E3} (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hη : 0 < η) (h2 : 2 * η ≤ r) :
    VecLensCapCoercivity euclid3D (fun _ _ _ => 0) (euclidChordFlow (r - 2 * η) R).DΦ₂
      (r - 2 * η) R x₀ d r η :=
  vecLensCapCoercivity_euclidFlow hR hrR hx hd (by linarith) (by linarith)

/-- Non-vacuity on a concrete cap (`R = r = 1`, `x₀ = e₀`, `d = 0`, `η = 1/4`, `r₀ = 1/2`): the
estimate comes with positive `h₀` and `c`. -/
example : ∃ h₀ c : ℝ, 0 < h₀ ∧ 0 < c := by
  obtain ⟨_, _, h₀, c, _, _, hh₀, hc, -⟩ := vecLensCapCoercivity_euclidFlow (R := 1) (r := 1)
    (r₀ := 1 - 2 * (1 / 4)) (d := 0) (η := 1 / 4) (x₀ := EuclideanSpace.single 0 1) one_pos
    le_rfl (by simp) le_rfl (by norm_num) (by norm_num)
  exact ⟨h₀, c, hh₀, hc⟩

/-- `P_v` is an involution for a unit `v`: here `v = e₀`. -/
example (u : E3) : reflL (EuclideanSpace.single 0 1) (reflL (EuclideanSpace.single 0 1) u) = u :=
  reflL_reflL (by simp) u

/-- The chord bridge fires at the centre of the unit ball with no core (`r₀ = 0`). -/
example (F : E3 → E3) (hFm : Measurable F) (hFb : ∀ x, ‖F x‖ ≤ 1)
    (hFR : ∀ x : E3, 1 < ‖x‖ → F x = 0) :
    (vecChordTransform euclid3D (fun _ _ _ => 0) (euclidChordFlow 0 1).DΦ₂ 0 1 F 0
        (EuclideanSpace.single 0 1)).2 =
      reflL (EuclideanSpace.single 0 1)
        (∫ t : ℝ, F (0 + t • (EuclideanSpace.single 0 1 : E3))) :=
  vecChordTransform_euclid_snd one_pos (by simp) (by simp) (fun _ => norm_nonneg _) hFm hFb hFR
