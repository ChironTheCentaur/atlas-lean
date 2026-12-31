/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D`
-/

open Metric MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D

/-- Unique continuation for `dsF v = 0` on a ball of the model chart. -/
example (a₁ a₂ b F : ℝ) (c : E3) (hc : ball c 1 ⊆ (modelChart a₁ a₂ b).region)
    (v : E3 → Vec3C) (hv : ContDiffOn ℝ 2 v (ball c 1))
    (hd : ∀ z ∈ ball c 1, (modelChart a₁ a₂ b).dsF F v z = 0)
    (h0 : ∀ z ∈ ball c (1 / 2), v z = 0) : ∀ z ∈ ball c 1, v z = 0 :=
  ((isCoframe_modelChart a₁ a₂ b).mono (Set.subset_univ _)).dsF_uniqueContinuation isOpen_ball
    (convex_ball c 1).isPreconnected hc (fun i => contDiffOn_stdCoframe i _) F hv hd isOpen_ball
    (ball_subset_ball (by norm_num)) (nonempty_ball.2 (by norm_num)) h0

/-- The coordinate coframe evaluates the model frame to `δᵢⱼ`. -/
example (a₁ a₂ b : ℝ) (z : E3) :
    stdCoframe z 0 ((modelChart a₁ a₂ b).frame z 0) = 1 := by
  simpa using (isCoframe_modelChart a₁ a₂ b).dual z (Set.mem_univ z) 0 0

/--
info: 'MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D.IsCoframe.dsF_uniqueContinuation'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsCoframe.dsF_uniqueContinuation

/--
info: 'MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D.IsCoframe.dsF_eq_zero_iff_killingOn'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms IsCoframe.dsF_eq_zero_iff_killingOn

/--
info: 'MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D.isCoframe_modelChart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCoframe_modelChart
