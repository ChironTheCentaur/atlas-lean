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

/-! ## The global chart: an off-pole Euclidean instance -/

/-- Off the pole: the centre `p = (3, 0, 4)` is tilted, the unit chord direction
`w = (4/5, 0, -3/5)` is tangent to its level (`⟪p, w⟫ = 0`). In the global chart the chord is the
launch curve with bend `1/2` (the `τ² / 2`) and tangential frame `(4/5, 0) ≠ (1, 0)`. This is a
horizontal launch (`l = 0`); sloped launches carry an extra frame tilt (module doc). -/
example {h c τ : ℝ} (hh : 0 < h) :
    chart h c (!₂[3, 0, 4] + (√h * τ) • !₂[4 / 5, 0, -3 / 5]) =
      chart h c !₂[3, 0, 4] + τ • !₂[4 / 5, 0, 0] + (τ ^ 2 / 2) • EuclideanSpace.single 2 1 := by
  have hw : ‖(!₂[4 / 5, 0, -3 / 5] : E3)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    norm_num
  rw [chart_chord hh _ _ hw]
  have hi : inner ℝ (!₂[3, 0, 4] : E3) !₂[4 / 5, 0, -3 / 5] = 0 := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]; norm_num
  rw [hi]; simp

/-- The Euclidean global frame is bounded by `2` at every centre and for every pair of frames. -/
example (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (z₀ : E3) :
    MathlibExt.Analysis.Scattering.FixedLambdaAnisoCutoffScalarNormal3D.frobSq (globalA euclidG O₀ O z₀) ≤ 2 := by
  simpa using frobSq_globalA_le (O₀ := O₀) (O := O) (frozenMetricAt_euclid z₀)

/-- Headline 5 used on the Euclidean metric, in one global chart `O₀`, at ANY centre `z₀` with a
local frame, with the exact model as the box form (`ε = 0`). -/
example : ∃ S₀ : ℝ, ∀ S, S₀ ≤ S → ∃ ψ : ℝ → ℝ, ∀ (O₀ O : E3 ≃ₗᵢ[ℝ] E3) (x₀ z₀ : E3) (d h c Mb ρ₁ : ℝ),
    O (z₀ + d • x₀) = ‖z₀ + d • x₀‖ • EuclideanSpace.single 2 1 → ‖z₀ + d • x₀‖ ≤ 1 →
    0 < h → 0 ≤ d → 0 < ρ₁ → 0 ≤ Mb → ∀ F, BoxFun O₀ x₀ d h Mb ρ₁ F →
      globalConst 1 1 / 2 * hNegHalfSq (boxU h c O₀ x₀ d F) ≤
        (∫ ζ, conj (boxU h c O₀ x₀ d F ζ) * launchOp (frozenBend euclidG euclidDg O x₀ d z₀) ψ
          (globalA euclidG O₀ O z₀) (boxU h c O₀ x₀ d F) ζ).re := by
  obtain ⟨S₀, hS₀⟩ := exists_frozen_box_coercive_global_L2 (c₀ := 1) (M := 0) (κ := 1) (P := 1)
    one_pos le_rfl one_pos (by norm_num [bendUpper])
  refine ⟨S₀, fun S hS => ?_⟩
  obtain ⟨ψ, -, -, -, -, H⟩ := hS₀ S hS
  refine ⟨ψ, fun O₀ O x₀ z₀ d h c Mb ρ₁ hO hp hh hd hρ₁ hMb F hF => ?_⟩
  have hh3 : h ^ 3 ≠ 0 := pow_ne_zero 3 hh.ne'
  have := H euclidG euclidDg O₀ O x₀ d z₀ (frozenMetricAt_euclid z₀) hO
    (dLevelConvex_euclid (d • x₀) z₀) hp (fun _ => True)
    (fun G => h ^ 3 * (∫ ζ, conj (boxU h c O₀ x₀ d G ζ) *
      launchOp (frozenBend euclidG euclidDg O x₀ d z₀) ψ (globalA euclidG O₀ O z₀)
        (boxU h c O₀ x₀ d G) ζ).re) h c Mb ρ₁ 0 hh hd hρ₁ hMb
    (fun G _ => by simp [inv_mul_cancel_left₀ hh3])
    (by have := globalConst_pos (c₀ := 1) one_pos one_pos; linarith) F trivial hF
  rwa [inv_mul_cancel_left₀ hh3] at this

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

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.frobSq_globalA_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frobSq_globalA_le

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_frozen_box_coercive_global' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frozen_box_coercive_global

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.exists_frozen_box_coercive_global_L2' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_frozen_box_coercive_global_L2

/-- info: 'MathlibExt.Analysis.Scattering.FrozenCurvedBoxModel3D.chart_chord_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chart_chord_euclid
