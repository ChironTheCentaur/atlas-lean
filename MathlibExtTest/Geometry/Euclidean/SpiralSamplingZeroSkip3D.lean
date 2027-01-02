/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Geometry.Euclidean.SpiralSamplingZeroSkip3D
import Mathlib.Tactic.NormNum

/-!
# Tests for `SpiralSamplingZeroSkip3D`: axiom guards and non-vacuity checks

Confirms that all 26 public theorem exports of `SpiralSamplingZeroSkip3D` depend only on
`[propext, Classical.choice, Quot.sound]`, and checks concrete numerical non-vacuity witnesses
for curvature error tightness, 1D/2D spacing thresholds, unique nearest-sheet recovery, and
concentric-shell sheet-skip counterexamples.
-/

set_option autoImplicit false

namespace MathlibExtTest.Geometry.Euclidean.SpiralSamplingZeroSkip3D

open MathlibExt.Geometry.Euclidean.SpiralSamplingZeroSkip3D

private theorem touch {P : Prop} (_ : P) : True := trivial

/-- Concrete non-vacuity: parabolic arc with `K = 8, h = 1` attains exact midpoint error `1`. -/
example :
    parabolicArc 8 1 0 = 0 ∧
      parabolicArc 8 1 1 = 0 ∧
      (∀ t : ℝ, ‖deriv (deriv (parabolicArc 8 1)) t‖ = 8) ∧
      ‖parabolicArc 8 1 (1 / 2)‖ = 1 := by
  have h := chord_error_tight (K := 8) (h := 1) (by norm_num)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  rw [h.2.2.2]
  norm_num

/-- Concrete non-vacuity: 1D fiber spacing threshold at `d_min = 2, δ = 1/4, κ_max = 1, h = 1`. -/
example : (1 / 4 : ℝ) + (1 / 8) * (2 * 1) * 1 ^ 2 < 2 / 2 :=
  chord_spacing_lt_half_separation_two_kappa (h := 1) (d_min := 2) (δ := 1 / 4) (κ_max := 1)
    (by norm_num) (by norm_num) ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

/-- Concrete non-vacuity: 2D quad-grid threshold at `d_min = 4, δ = 1/2, κ_max = 1, h = 1`. -/
example : (1 / 2 : ℝ) + (1 / 2) * (2 * 1) * (1 / Real.sqrt 2) ^ 2 < 4 / 2 :=
  quad_spacing_lt_half_separation (h := 1) (d_min := 4) (δ := 1 / 2) (κ_max := 1)
    (by norm_num) (by norm_num) ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

/-- Concrete non-vacuity: unique nearest-sheet recovery for two parallel sheets separated by `2`. -/
example :
    let e0 : E3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let φ : Bool → Unit → E3 := fun b _ => match b with
      | true => (2 : ℝ) • e0
      | false => 0
    let y : E3 := (1 / 2 : ℝ) • e0
    ∀ ⦃j : Bool⦄, ‖y - φ j ()‖ ≤ ‖y - φ false ()‖ → j = false := by
  intro e0 φ y
  have he0 : ‖e0‖ = 1 := (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 0
  have hsep : ∀ ⦃j k : Bool⦄, j ≠ k → (2 : ℝ) ≤ ‖φ k () - φ j ()‖ := by
    intro j k hjk
    cases j <;> cases k
    · exact absurd rfl hjk
    · dsimp only [φ]
      rw [sub_zero, norm_smul, he0, mul_one, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_rfl
    · dsimp only [φ]
      rw [zero_sub, norm_neg, norm_smul, he0, mul_one, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact le_rfl
    · exact absurd rfl hjk
  have herr : ‖y - φ false ()‖ < (2 : ℝ) / 2 := by
    dsimp only [y, φ]
    rw [sub_zero, norm_smul, he0, mul_one, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num
  exact nearest_sheet_unique_of_half_separation (φ := φ) (u := ()) (d_min := 2) hsep herr

/-- Concrete non-vacuity: boundary tie at `d_min = 2` and strict sheet skip at `E = 3/2`. -/
example :
    (∃ (S_out S_in : Set E3) (p_minus p_plus p_mid q_mid : E3),
      (∀ p ∈ S_out, ∀ q ∈ S_in, (2 : ℝ) ≤ ‖p - q‖) ∧
      p_minus ∈ S_out ∧ p_plus ∈ S_out ∧ p_mid ∈ S_out ∧ q_mid ∈ S_in ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = 2 / 2 ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ = 2 / 2) ∧
    (∃ (S_out S_in : Set E3) (p_minus p_plus p_mid q_mid : E3),
      (∀ p ∈ S_out, ∀ q ∈ S_in, (2 : ℝ) ≤ ‖p - q‖) ∧
      p_minus ∈ S_out ∧ p_plus ∈ S_out ∧ p_mid ∈ S_out ∧ q_mid ∈ S_in ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖ = 3 / 2 ∧
      ‖chordInterp 0 1 p_minus p_plus (1 / 2) - q_mid‖ <
        ‖chordInterp 0 1 p_minus p_plus (1 / 2) - p_mid‖) :=
  ⟨sheet_skip_boundary_tie (by norm_num),
    sheet_skip_concentric_shells (d_min := 2) (E := 3 / 2) (by norm_num) (by norm_num)
      (by norm_num)⟩

/-- Combined axiom guard covering all 26 public theorem exports of `SpiralSamplingZeroSkip3D` in
one traversal. -/
theorem all_exports_axiom_guard :
    True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧
      True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True ∧ True :=
  ⟨touch @chordInterp_left,
    touch @chordInterp_right,
    touch @hasDerivAt_chordInterp,
    touch @chord_error_bound_Icc,
    touch @chord_interpolation_error_le,
    touch @chordInterp_error_le,
    touch @norm_sub_taylor1_le,
    touch @sum_weighted_norm_sq_sub_eq,
    touch @simplex_barycentric_quadratic_error_le,
    touch @quad_cell_mem_closedBall,
    touch @value_normal_hnet_error_le,
    touch @zero_sheet_skip_of_half_separation,
    touch @nearest_sheet_unique_of_half_separation,
    touch @chord_spacing_lt_half_separation,
    touch @chord_spacing_lt_half_separation_two_kappa,
    touch @quad_spacing_lt_half_separation,
    touch @hnet_spacing_lt_half_separation,
    touch @zero_sheet_skip_of_chord_spacing,
    touch @zero_sheet_skip_of_linear_chord_spacing,
    touch @zero_sheet_skip_of_simplex_spacing,
    touch @zero_sheet_skip_of_quad_spacing,
    touch @zero_sheet_skip_of_hnet_spacing,
    touch @deriv2_parabolicArc,
    touch @chord_error_tight,
    touch @sheet_skip_boundary_tie,
    touch @sheet_skip_concentric_shells⟩

/--
info: 'MathlibExtTest.Geometry.Euclidean.SpiralSamplingZeroSkip3D.all_exports_axiom_guard'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_exports_axiom_guard

end MathlibExtTest.Geometry.Euclidean.SpiralSamplingZeroSkip3D
