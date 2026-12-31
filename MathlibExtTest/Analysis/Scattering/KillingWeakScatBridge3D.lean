/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D`
-/

open Set MeasureTheory
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D
open MathlibExt.Analysis.Scattering.KillingWeakRegularity3D
open MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D

-- the norm on nested continuous linear maps needs one more pending level
set_option maxSynthPendingDepth 3

/-- Non-vacuity: on the model chart (coordinate coframe), an `H¹`-type field on a ball in the
region with weak `dsF = 0` that vanishes on a smaller ball vanishes on the ball. -/
example (a₁ a₂ b F : ℝ) (c : EuclideanSpace ℝ (Fin 3))
    (hc : Metric.ball c 1 ⊆ (modelChart a₁ a₂ b).region) (v : EuclideanSpace ℝ (Fin 3) → Vec3C)
    (Dv : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ)
    (hv : ∀ j, LocallyIntegrableOn (fun z => v z j) (Metric.ball c 1))
    (hD : ∀ j, LocallyIntegrableOn (Dv j) (Metric.ball c 1))
    (hvD : ∀ j, HasWeakGradOn (fun z => v z j) (Dv j) (Metric.ball c 1))
    (hdsF : ∀ᵐ z ∂volume.restrict (Metric.ball c 1), wdsF (modelChart a₁ a₂ b) F v Dv z = 0)
    (hv0 : ∀ᵐ z ∂volume.restrict (Metric.ball c (1 / 2)), v z = 0) :
    ∀ᵐ z ∂volume.restrict (Metric.ball c 1), v z = 0 :=
  wdsF_uniqueContinuation Metric.isOpen_ball hc (fun i => contDiffOn_stdCoframe i _) hv hD hvD
    ((isCoframe_modelChart a₁ a₂ b).mono (subset_univ _)) (convex_ball c 1).isPreconnected hdsF
    Metric.isOpen_ball (Metric.ball_subset_ball (by norm_num)) (Metric.nonempty_ball.2 (by norm_num))
    hv0

/--
info: 'MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF_uniqueContinuation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wdsF_uniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.KillingWeakScatBridge3D.wdsF_eq_dsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wdsF_eq_dsF
