/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KillingWeakRegularity3D`
-/

open Set MeasureTheory MathlibExt.Analysis.Scattering.KillingWeakRegularity3D

-- the norm on nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

/-- Weak unique continuation on `ℝ³` coordinates (`EuclideanSpace ℝ (Fin 3)`), for a ball, with
`H¹_loc` data entered as locally integrable `w` and weak gradient `G`. -/
example (Γ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (G : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (c : EuclideanSpace ℝ (Fin 3)) (hΓ : ContDiffOn ℝ 1 Γ (Metric.ball c 1))
    (hw : LocallyIntegrableOn w (Metric.ball c 1))
    (hG : LocallyIntegrableOn G (Metric.ball c 1))
    (hwG : HasWeakGradOn w G (Metric.ball c 1))
    (hK : ∀ᵐ x ∂volume.restrict (Metric.ball c 1), ∀ u v,
      G x u v + G x v u = 2 * w x (Γ x u v))
    (hw0 : ∀ᵐ x ∂volume.restrict (Metric.ball c (1 / 2)), w x = 0) :
    ∀ᵐ x ∂volume.restrict (Metric.ball c 1), w x = 0 :=
  killing_weak_uniqueContinuation hΓ Metric.isOpen_ball (convex_ball c 1).isPreconnected
    hw hG hwG hK Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num))
    (Metric.nonempty_ball.2 (by norm_num)) hw0

/-- The control: all hypotheses but connectedness hold, and the conclusion fails. -/
example : ¬ ∀ᵐ x ∂volume.restrict ctrlU, ctrlW x = 0 :=
  killing_weak_uc_needs_connected.2.2.2.2.2.2.2.2.2.2

/--
info: 'MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.killing_weak_uniqueContinuation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms killing_weak_uniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.WeakSys.uniqueContinuation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WeakSys.uniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.KillingWeakRegularity3D.killing_weak_uc_needs_connected'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms killing_weak_uc_needs_connected
