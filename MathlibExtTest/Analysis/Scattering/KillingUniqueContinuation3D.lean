/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D`
-/

open Set MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D

/-- Unique continuation on `ℝ³` coordinates (`EuclideanSpace ℝ (Fin 3)`), for a ball. -/
example (Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (c : EuclideanSpace ℝ (Fin 3))
    (hw : ContDiffOn ℝ 2 w (Metric.ball c 1)) (hΓ : ContDiffOn ℝ 1 Γ (Metric.ball c 1))
    (hK : KillingOn Γ w (Metric.ball c 1)) (hw0 : ∀ x ∈ Metric.ball c (1 / 2), w x = 0) :
    ∀ x ∈ Metric.ball c 1, w x = 0 :=
  hK.uniqueContinuation Metric.isOpen_ball (convex_ball c 1).isPreconnected hw hΓ
    Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    (Metric.nonempty_ball.2 (by norm_num)) hw0

/-- The control field vanishes on `(0,1)` and not at `5/2`. -/
example : ctrlW (1 / 2) = 0 ∧ ctrlW (5 / 2) ≠ 0 :=
  ⟨killing_uc_needs_connected.2.2.2.2.1 _ ⟨by norm_num, by norm_num⟩,
    killing_uc_needs_connected.2.2.2.2.2⟩

/--
info: 'MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D.KillingOn.uniqueContinuation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KillingOn.uniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D.KillingOn.eq_zero_of_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms KillingOn.eq_zero_of_smul

/--
info: 'MathlibExt.Analysis.Scattering.KillingUniqueContinuation3D.killing_uc_needs_connected'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms killing_uc_needs_connected
