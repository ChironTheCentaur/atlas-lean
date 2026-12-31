/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/

module

import MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
import Mathlib

open Set
open scoped ContDiff
open MathlibExt.Analysis.Scattering.ShortBoundaryChords3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.ConformalChordFlowOfMetric3D (PointwiseCoercive)
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (euclid3D)

/-! Axiom audits are run by the gate script (`herglotz-d1/br-nl/a1/a1a2/gate/gate_a1a2.sh`),
which greps the printed axiom lists. -/

namespace MathlibExtTest.ShortBoundaryChords3D

/-- Euclidean three-space. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## Non-vacuity: the Euclidean metric satisfies every hypothesis -/

theorem euclid_contDiff : ContDiff ℝ ∞ euclid3D := contDiff_const

theorem euclid_coercive : PointwiseCoercive euclid3D := fun _ =>
  ⟨1, one_pos, fun w => by
    change 1 * ‖w‖ ^ 2 ≤ inner ℝ w w
    rw [real_inner_self_eq_norm_sq, one_mul]⟩

theorem euclid_symm : IsSymmForm euclid3D := fun _ a b => real_inner_comm b a

theorem euclid_deriv : IsDerivField euclid3D (fun _ _ _ => 0) := fun _ _ _ =>
  hasFDerivAt_const _ _

theorem euclid_convex (R : ℝ) : BoundaryStrictlyConvex euclid3D (fun _ _ _ => 0) R := by
  intro z v a _ _ hv ha
  have ha0 : a = 0 := by
    have h := ha a
    simp only [euclid3D, koszulForm, zero_apply, mul_zero, sub_zero,
      add_zero] at h
    exact inner_self_eq_zero.mp h
  have hv' : inner ℝ v v = (1 : ℝ) := hv
  rw [ha0, inner_zero_right, add_zero, ← real_inner_self_eq_norm_sq, hv']
  exact one_pos

/-- The unit vector `e_i`. -/
noncomputable def e (i : Fin 3) : 𝔼 := EuclideanSpace.single i 1

theorem norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e]

theorem inner_e01 : inner ℝ (e 0) (e 1) = (0 : ℝ) := by
  simp [e, EuclideanSpace.inner_single_left]

/-- **Control (non-vacuity).** Short Euclidean chords of the shell `0 ≤ ‖z‖ ≤ 1` enter at `e₀`
nearly in the direction `e₁`. -/
theorem euclid_short_chord :
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ),
      IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' 0 1 T ∧
      γ (-T) = e 0 ∧ ‖γ T‖ = 1 ∧ T < 1 / 10 ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - e 0‖ < 1 / 10 ∧ ‖γ' t - e 1‖ < 1 / 10 :=
  exists_short_chord_near_tangent_smooth (r₀ := 0) (R := 1) one_pos one_pos euclid_contDiff
    euclid_coercive euclid_symm euclid_deriv (euclid_convex 1) (norm_e 0) inner_e01
    (by change inner ℝ (e 1) (e 1) = (1 : ℝ); rw [real_inner_self_eq_norm_sq, norm_e]; norm_num)
    (by norm_num)

theorem euclid_metric (R : ℝ) : IsMetricOnBall euclid3D R :=
  ⟨euclid_symm, fun _ _ v hv => by
    change 0 < inner ℝ v v
    exact real_inner_self_pos.2 hv⟩

/-- **Control (non-vacuity), ball version.** The same with coercivity on the closed ball only. -/
theorem euclid_short_chord_ball :
    ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ),
      IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' 0 1 T ∧
      γ (-T) = e 0 ∧ ‖γ T‖ = 1 ∧ T < 1 / 10 ∧
      ∀ t ∈ Icc (-T) T, ‖γ t - e 0‖ < 1 / 10 ∧ ‖γ' t - e 1‖ < 1 / 10 :=
  exists_short_chord_near_tangent_ball (r₀ := 0) (R := 1) one_pos one_pos contDiff_const
    (euclid_metric 1) euclid_deriv (euclid_convex 1) (norm_e 0) inner_e01
    (by change inner ℝ (e 1) (e 1) = (1 : ℝ); rw [real_inner_self_eq_norm_sq, norm_e]; norm_num)
    (by norm_num)

/-- The `ShortChords` corollary for the Euclidean metric. -/
theorem euclid_shortChords :
    ∀ z u : 𝔼, ‖z‖ = 1 → inner ℝ u z = 0 → euclid3D z u u = 1 → ∀ ε : ℝ, 0 < ε →
      ∃ (γ γ' γ'' : ℝ → 𝔼) (T : ℝ),
        IsUnitShellGeodesic3D euclid3D (fun _ _ _ => 0) γ γ' γ'' (1 / 2) 1 T ∧
        ‖γ (-T)‖ = 1 ∧ ‖γ T‖ = 1 ∧ ‖γ (-T) - z‖ < ε ∧ ‖γ' (-T) - u‖ < ε ∧ T < ε :=
  shortChords_of_convex (by norm_num) one_pos euclid_contDiff (euclid_metric 1) euclid_deriv
    (euclid_convex 1)

end MathlibExtTest.ShortBoundaryChords3D
