/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import Mathlib
import MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-!
# Tests for `FlatCapLineForm3D`
-/

open MeasureTheory Set
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D

/-! ## Smoke tests -/

/-- A nonempty cap (`d = 0`, `r = 1`, `η = 1/2`, core `r₀ = 1/4`, `R = 2`) on which the line form
applies at `h = 1/8` for every weight supported on slopes `l² ≤ h`. -/
example : (EuclideanSpace.single 0 1 : E3) ∈ lensCap (EuclideanSpace.single 0 1) 0 1 (1 / 2) ∧
    ∀ (W : ℝ → E3 → Dir → ℝ),
      (∀ z ∈ lensCap (EuclideanSpace.single 0 1) 0 1 (1 / 2), ∀ w, W (1 / 8) z w ≠ 0 →
        inner ℝ (z + (0 : ℝ) • (EuclideanSpace.single 0 1 : E3)) (launch euclidG z w) ^ 2 ≤
          1 ^ 2 * (1 / 8)) →
      ∀ F : E3 → ℝ, (∀ z ∉ lensCap (EuclideanSpace.single 0 1) 0 1 (1 / 2), F z = 0) →
        capForm euclidG euclidDg (1 / 4) 2 (EuclideanSpace.single 0 1) 0 1 (1 / 2) W (1 / 8) F =
          ∫ z, Real.exp (2 * capDepth (EuclideanSpace.single 0 1) 0 1 (1 / 2) z / (1 / 8)) *
            F z * ∫ w : Dir, W (1 / 8) z w * (∫ t : ℝ, F (z + t • (w : E3)))
              ∂(volume : Measure E3).toSphere := by
  refine ⟨⟨by simp, by norm_num⟩, fun W hW F hF => ?_⟩
  exact capForm_euclid (by norm_num) (by norm_num) (by simp) le_rfl (by norm_num) (by norm_num)
    (by norm_num) hW hF

/-- A cap with `d = 1` (so it depends on `x₀ = e₀`): `r = 1`, `η = 1/2`, `r₀ = 1/4`, `R = 2`,
`h = 1/8`, `S = 1`. Here `(5/4)² + 1/8 ≤ (3/2)²`. -/
example : (EuclideanSpace.single 0 1 : E3) ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 2) ∧
    ∀ (W : ℝ → E3 → Dir → ℝ),
      (∀ z ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 2), ∀ w, W (1 / 8) z w ≠ 0 →
        inner ℝ (z + (1 : ℝ) • (EuclideanSpace.single 0 1 : E3)) (launch euclidG z w) ^ 2 ≤
          1 ^ 2 * (1 / 8)) →
      ∀ F : E3 → ℝ, (∀ z ∉ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 2), F z = 0) →
        capForm euclidG euclidDg (1 / 4) 2 (EuclideanSpace.single 0 1) 1 1 (1 / 2) W (1 / 8) F =
          ∫ z, Real.exp (2 * capDepth (EuclideanSpace.single 0 1) 1 1 (1 / 2) z / (1 / 8)) *
            F z * ∫ w : Dir, W (1 / 8) z w * (∫ t : ℝ, F (z + t • (w : E3)))
              ∂(volume : Measure E3).toSphere := by
  have hn : ‖(EuclideanSpace.single 0 1 : E3) + (1 : ℝ) • EuclideanSpace.single 0 1‖ = 2 := by
    rw [one_smul, ← two_smul ℝ, norm_smul]; simp
  refine ⟨⟨by simp, by rw [hn]; norm_num⟩, fun W hW F hF => ?_⟩
  exact capForm_euclid (by norm_num) (by norm_num) (by simp) zero_le_one (by norm_num)
    (by norm_num) (by norm_num) hW hF

/-- An admissible weight that is not zero: the indicator of the small slopes `l² ≤ h`. It meets the
support hypothesis of `capForm_euclid` (with `S = 1`), and for `d = 1`, `x₀ = e₀` it is `1` at the
point `z = e₀` of the cap in the tangent direction `e₁`. -/
example (h : ℝ) (hh : 0 ≤ h) :
    let x₀ : E3 := EuclideanSpace.single 0 1
    let W : ℝ → E3 → Dir → ℝ := fun h z w =>
      if inner ℝ (z + (1 : ℝ) • x₀) (w : E3) ^ 2 ≤ h then 1 else 0
    (∀ z w, W h z w ≠ 0 → inner ℝ (z + (1 : ℝ) • x₀) (launch euclidG z w) ^ 2 ≤ 1 ^ 2 * h) ∧
      W h x₀ ⟨EuclideanSpace.single 1 1, by simp⟩ = 1 := by
  intro x₀ W
  refine ⟨fun z w hw => ?_, ?_⟩
  · rw [launch_euclid z (mem_sphere_zero_iff_norm.1 w.2), one_pow, one_mul]
    by_contra hc
    exact hw (by simp only [W]; split_ifs; rfl)
  · simp [W, x₀, EuclideanSpace.inner_single_right, hh]

/-! ## Controls -/

/-- `capDepth_add_smul` needs a unit direction: with `w = 2 e₀` it fails. -/
example : ¬ ∀ t : ℝ, capDepth (0 : E3) 0 1 (1 / 2) (0 + t • EuclideanSpace.single 0 2) =
    capDepth (0 : E3) 0 1 (1 / 2) 0 +
      t * inner ℝ ((0 : E3) + (0 : ℝ) • (0 : E3)) (EuclideanSpace.single 0 2) + t ^ 2 / 2 := by
  intro h
  have := h 1
  simp [capDepth] at this
  norm_num at this

/-- The clearance condition is used: the line through the origin does not clear the core. -/
example :
    ¬ (1 / 4 : ℝ) ≤ ‖(EuclideanSpace.single 0 1 : E3) + (-1 : ℝ) • EuclideanSpace.single 0 1‖ := by
  simp

/-! ## Axioms -/

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.collarMetricBounds_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms collarMetricBounds_euclid

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.shellGeodesicOn_line' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shellGeodesicOn_line

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.capDepth_add_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capDepth_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.chordIntegral_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chordIntegral_euclid

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.le_norm_add_smul' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms le_norm_add_smul

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.capForm_euclid' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_euclid

/-- info: 'MathlibExt.Analysis.Scattering.FlatCapLineForm3D.capForm_euclid_conj' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capForm_euclid_conj
