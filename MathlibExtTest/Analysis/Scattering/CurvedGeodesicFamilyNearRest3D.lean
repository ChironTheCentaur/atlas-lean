/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D

/-!
# Tests for `CurvedGeodesicFamilyNearRest3D`

Axiom audit, a negative control (the coercivity hypothesis removed, the same closing term
fails), and an instance for the Euclidean metric.
-/

open MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric is a valid input. -/
example (x₁ : E3) :
    ∃ (C S P : Set (E3 × E3)) (δ : ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (r : ℝ),
      0 < r ∧ IsGeodesicFamily (fun _ => innerSL ℝ) Set.univ C S δ 2 φ P ∧
        Metric.ball ((x₁, 0) : E3 × E3) r ⊆ P :=
  exists_isGeodesicFamily_near_rest contDiff_const
    (fun _ => ⟨1, one_pos, fun u => by
      change 1 * ‖u‖ * ‖u‖ ≤ inner ℝ u u
      rw [real_inner_self_eq_norm_mul_norm, one_mul]⟩) x₁

/-- Negative control: without coercivity the closing term does not apply. -/
example {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} (hg : ContDiff ℝ 3 g) (hco : ∀ x, IsCoercive (g x))
    (x₁ : E3) :
    ∃ (C S P : Set (E3 × E3)) (δ : ℝ) (φ : E3 × E3 → ℝ → E3 × E3) (r : ℝ),
      0 < r ∧ IsGeodesicFamily g Set.univ C S δ 2 φ P ∧
        Metric.ball ((x₁, 0) : E3 × E3) r ⊆ P := by
  fail_if_success (clear hco; exact exists_isGeodesicFamily_near_rest hg ‹_› x₁)
  exact exists_isGeodesicFamily_near_rest hg hco x₁

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D.exists_isGeodesicFamily_near_rest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_isGeodesicFamily_near_rest

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGeodesicFamilyNearRest3D.hasDerivAt_twoFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_twoFlow
