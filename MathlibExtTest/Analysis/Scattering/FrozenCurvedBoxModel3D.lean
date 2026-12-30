/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D

/-!
# Tests for `FrozenCurvedBoxModel3D`
-/

open MeasureTheory Real
open scoped ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.BasePointCutoffFrozenEllipticity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D

/-! ## The Euclidean twin -/

/-- The Euclidean frozen model is #1589's flat model: bend `1/2`, frame matrix `1`. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ z₀ : E3) (d : ℝ) :
    frozenBend euclidG euclidDg O x₀ d z₀ = (fun _ => 1 / 2) ∧ frozenA euclidG O z₀ = 1 :=
  ⟨frozenBend_euclid O x₀ d z₀, frozenA_euclid O z₀⟩

/-- Discrimination: the Euclidean bend is not `1`. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ z₀ : E3) (d : ℝ) :
    frozenBend euclidG euclidDg O x₀ d z₀ ≠ fun _ => 1 := by
  rw [frozenBend_euclid]
  intro h
  have := congrFun h 0
  norm_num at this

/-- `bendBounds_frozenBend` fires on the Euclidean metric (`κ = 1`), at every box centre with a
frame, and the frozen model there is `launchOp (1/2) ψ 1`. -/
example (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ z₀ : E3) (d : ℝ)
    (hO : O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1) :
    BendBounds (1 / 2) (bendUpper 1 0 ‖z₀ + d • x₀‖) (fun _ => (1 : ℝ) / 2) := by
  have := bendBounds_frozenBend (frozenMetricAt_euclid z₀) hO one_pos
    (dLevelConvex_euclid (d • x₀) z₀)
  rwa [frozenBend_euclid] at this

/-- Headline 3 used on the Euclidean metric with the exact model as the box form (`ε = 0`). -/
example : ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ∀ (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ z₀ : E3) (d : ℝ),
    O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 → ‖z₀ + d • x₀‖ ≤ 1 →
    ∀ u : 𝓢(E3, ℂ), modelConst (1 / 2) 1 / 2 * ∫ ξ, ‖𝓕 (u : E3 → ℂ) ξ‖ ^ 2 / √(1 + ‖ξ‖ ^ 2) ≤
      (∫ z, conj (u z) * launchOp (fun _ => 1 / 2) ψ 1 u z).re := by
  have hP : (1 : ℝ) / 2 / 2 ≤ bendUpper 1 0 1 := by norm_num [bendUpper]
  obtain ⟨S₀, hS₀⟩ := exists_frozen_box_coercive (κ := 1 / 2 * 2) one_pos le_rfl (by norm_num)
    (by norm_num [bendUpper])
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, -, -, -, -, h⟩ := hS₀ S hS
  refine ⟨ψ, fun O x₀ z₀ d hO hp u => ?_⟩
  have hconv : DLevelConvex euclidG euclidDg (d • x₀) z₀ (1 / 2 * 2) := by
    norm_num; exact dLevelConvex_euclid _ _
  have := h euclidG euclidDg O x₀ d z₀ (frozenMetricAt_euclid z₀) hO hconv hp
    (fun u => (∫ z, conj (u z) * launchOp (frozenBend euclidG euclidDg O x₀ d z₀) ψ
      (frozenA euclidG O z₀) u z).re) 0 (fun u => by simp) (by
        have := modelConst_pos (by norm_num : (0 : ℝ) < 1 / 2 * 2 / 2) (frozenA euclidG O z₀)
        linarith) u
  rw [frozenBend_euclid, frozenA_euclid] at this
  norm_num at this ⊢
  exact this

/-! ## Axiom guards -/

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_launch_cutoff_elliptic_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_launch_cutoff_elliptic_L2

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.norm_pairing_sq_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms norm_pairing_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.geoAcc_spec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms geoAcc_spec

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.hasDerivAt_inner_geodesic' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_inner_geodesic

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.g_horizVec_frozenA' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms g_horizVec_frozenA

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.bendBounds_frozenBend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bendBounds_frozenBend

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.box_coercive_of_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms box_coercive_of_remainder

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_box_coercive_of_remainder' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_box_coercive_of_remainder

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_box_coercive_of_remainder_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_box_coercive_of_remainder_L2

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_frozen_box_coercive' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frozen_box_coercive

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.frozenBend_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frozenBend_euclid
