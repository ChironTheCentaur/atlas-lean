/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverCones3D

/-!
# Tests for `CapCoverCones3D`: non-vacuity and controls
-/

namespace MathlibExtTest.CapCoverCones3D

open MathlibExt.Analysis.Scattering.CapCoverCones3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (Ψ s₀ e region)

/-- The cone of `e₀` at `γ = 1/2` contains `e₀` itself (the pieces are not empty). -/
theorem e0_mem_cone : (e 0 : E3) ∈ cone (e 0) (1 / 2) := by
  simp [cone, e, EuclideanSpace.inner_single_left, PiLp.norm_single]
  norm_num

/-- **Control**: at `γ = 1` no cone contains its own axis, so `exists_finite_dirs` needs
`γ < 1` (with `γ = 1` the cones are empty: `‖z‖ ≤ ⟪e, z⟫` only on the ray, never strictly). -/
theorem cone_one_empty (u : E3) (hu : ‖u‖ = 1) (z : E3) : z ∉ cone u 1 := by
  intro h
  simp only [cone, Set.mem_ofPred_eq, one_mul] at h
  have := real_inner_le_norm u z
  rw [hu, one_mul] at this
  linarith

/-- **Non-vacuity of (P1) with the explicit choices**: at `r = 1`, `d = 1`, `η = 1/10`, the
cone-annulus of `γ = 1 − (1+d)/(4 d r) η` and radii `(r − η/2, r + η/4)` lies in the cap region
(`η₂ = η/4`). -/
theorem p1_instance (O : E3 ≃ₗᵢ[ℝ] E3) :
    coneP (O (e 0)) (1 - (1 + 1) / (4 * 1 * 1) * (1 / 10)) (1 - 1 / 10 / 2) (1 + 1 / 10 / 4) ⊆
      Ψ O 1 1 (1 / 10) '' region O 1 1 (1 / 10) (1 / 10 / 4) := by
  have hs : 0 < s₀ (1 : ℝ) 1 (1 / 10) := by simp [s₀]; norm_num
  exact coneP_subset_image_region hs (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    le_rfl (corner_ok one_pos le_rfl one_pos le_rfl (by norm_num) (by norm_num))

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverCones3D.exists_finite_dirs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_finite_dirs

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverCones3D.isPreconnected_coneP_inter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPreconnected_coneP_inter

/--
info: 'MathlibExtTest.CapCoverCones3D.p1_instance' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms p1_instance

end MathlibExtTest.CapCoverCones3D
