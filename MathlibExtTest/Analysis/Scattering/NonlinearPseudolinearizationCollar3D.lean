/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D

/-!
# Tests for `NonlinearPseudolinearizationCollar3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), a counterexample showing that the metric
hypotheses alone do not give uniqueness, and smoke tests on `outerShell3D (1/2) 1`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MeasureTheory Set Filter Topology

/-! ## Negative controls -/

example {h : E3 → ℝ} {r_c δ M₂ : ℝ} {z : E3} (hh : ContDiff ℝ 2 h) (hδr : δ < r_c)
    (hvan : ∀ z, r_c ≤ ‖z‖ → h z = 0) (hM : ∀ z, r_c - δ ≤ ‖z‖ → norm₂ h z ≤ M₂)
    (hz : r_c - δ ≤ ‖z‖) (hz' : ‖z‖ ≤ r_c) : ‖h z‖ ≤ M₂ / 2 * δ ^ 2 := by
  fail_if_success
    (clear hvan
     refine (collar_taylor_smallness_3D (r_c := r_c) ?_ ?_ ?_ ?_ ?_ ?_).1 <;> assumption)
  fail_if_success
    (clear hM
     refine (collar_taylor_smallness_3D (r_c := r_c) ?_ ?_ ?_ ?_ ?_ ?_).1 <;> assumption)
  fail_if_success
    (clear hz
     refine (collar_taylor_smallness_3D (r_c := r_c) ?_ ?_ ?_ ?_ ?_ ?_).1 <;> assumption)
  refine (collar_taylor_smallness_3D (r_c := r_c) ?_ ?_ ?_ ?_ ?_ ?_).1 <;> assumption

example {r₀ r_c c₀ C M₁ M K M₂ c : ℝ} (hr₀ : r₀ < r_c) (hr : 0 < r_c) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM₁ : 0 ≤ M₁) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M₁ * r_c < 1)
    (hM₂0 : 0 < M₂) (hc : 0 < c) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₀ →
      ∀ (g₁ g₂ : Form3D) (Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ),
        CollarMetricBounds g₁ Dg₁ r₀ r_c c₀ C M₁ → CollarMetricBounds g₂ Dg₂ r₀ r_c c₀ C M →
        DerivLipschitz Dg₂ r_c K → (ContDiff ℝ 2 fun z => g₂ z - g₁ z) →
        (∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z) →
        (∀ z, r_c - δ ≤ ‖z‖ → norm₂ (fun z => g₂ z - g₁ z) z ≤ M₂) →
        SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ →
        (∀ B : ℝ, 0 ≤ B →
          (∀ (γ γ' γ'' : ℝ → E3) (τ : ℝ), IsCollarRay3D g₁ Dg₁ γ γ' γ'' r₀ r_c δ τ →
            |∫ t in (-τ)..τ, (g₂ (γ t) (γ' t) (γ' t) - g₁ (γ t) (γ' t) (γ' t))| ≤ B * τ) →
          ∀ z, r_c - δ ≤ ‖z‖ → ‖z‖ ≤ r_c → c * ‖g₂ z - g₁ z‖ ≤ B) →
        ∀ z, r_c - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  fail_if_success
    (clear hc
     have := nonlinear_collar_absorption_into_normal_coercivity_3D (c := c) hr₀ hr hc₀ hC hM₁ hM
       hK0 hconv hM₂0 (by assumption))
  fail_if_success
    (clear hconv
     have := nonlinear_collar_absorption_into_normal_coercivity_3D (M₁ := M₁) hr₀ hr hc₀ hC hM₁ hM
       hK0 (by assumption) hM₂0 hc)
  obtain ⟨δ₀, h0, -, H⟩ := nonlinear_collar_absorption_into_normal_coercivity_3D hr₀ hr hc₀ hC hM₁
    hM hK0 hconv hM₂0 hc
  refine ⟨δ₀, h0, fun δ hδ hδ₀ g₁ g₂ Dg₁ Dg₂ hg₁ hg₂ hK hh hvan hD2 htt hcoer z hz => ?_⟩
  fail_if_success
    (clear hδ₀
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hK
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hvan
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hD2
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear htt
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hcoer
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hz
     refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  refine H δ ?_ ?_ g₁ g₂ Dg₁ Dg₂ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption

/-! ## The metric hypotheses alone do not give uniqueness -/

-- `bumpForm3D` and the Euclidean metric satisfy every metric hypothesis and agree for `‖z‖ ≥ 1`,
-- but differ in every collar, so equal travel times and linear stability cannot both be dropped.
example : ∃ M K : ℝ, 0 ≤ M ∧ 0 ≤ K ∧
    CollarMetricBounds flatForm3D (fun _ _ _ => 0) (1 / 2) 1 1 2 0 ∧
    CollarMetricBounds bumpForm3D bumpDeriv3D (1 / 2) 1 1 2 M ∧ DerivLipschitz bumpDeriv3D 1 K ∧
    (ContDiff ℝ 2 fun z => bumpForm3D z - flatForm3D z) ∧
    (∀ z, 1 ≤ ‖z‖ → bumpForm3D z = flatForm3D z) ∧
    ∀ δ : ℝ, 0 < δ → δ < 1 → ∃ z, 1 - δ ≤ ‖z‖ ∧ bumpForm3D z ≠ flatForm3D z := by
  obtain ⟨M, K, h1, h2, h3, h4, h5, h6, h7, -⟩ := bump_pseudolinearization_witness_3D
  refine ⟨M, K, h1, h2, h3, h4, h5, h6, h7, fun δ hδ hδ1 => ?_⟩
  have hn : ‖(EuclideanSpace.single 0 (1 - δ) : E3)‖ = 1 - δ := by
    simp [abs_of_pos (sub_pos.2 hδ1)]
  refine ⟨EuclideanSpace.single 0 (1 - δ), hn.ge, fun h => ?_⟩
  have e := congrArg (fun T : E3 →L[ℝ] E3 →L[ℝ] ℝ => T !₂[0, 0, 1] !₂[0, 0, 1]) h
  simp only [bumpForm3D_apply, flatForm3D_apply] at e
  have hpos : 0 < ballCutoff (EuclideanSpace.single 0 (1 - δ)) :=
    Real.smoothTransition.pos_of_pos (by rw [hn]; nlinarith)
  simp at e
  linarith

/-! ## Smoke tests on `outerShell3D (1/2) 1` -/

-- The energy bound applies to the two different metrics along their common chord.
example : ∃ M K : ℝ, ∀ W, 0 ≤ W →
    |∫ t in (-(1 / 2) : ℝ)..(1 / 2), (bumpForm3D (chord t) (chordVel t) (chordVel t)
      - flatForm3D (chord t) (chordVel t) (chordVel t))|
      ≤ 2 * (1 / 2) * (quadConst 1 2 M K 1 * W ^ 2) := by
  obtain ⟨M, K, h1, h2, h3, h4, h5, -, -, h8, h9, -⟩ := bump_pseudolinearization_witness_3D
  exact ⟨M, K, fun W hW => (geodesic_energy_pseudolinearization_3D one_pos one_pos zero_le_two
    le_rfl h1 h2 h3 h4 h5 h8.toIsUnitShellGeodesic3D h9 rfl rfl).1 W
      fun t _ => by simpa using hW⟩

-- The chord is a ray of the collar `3/4 ≤ ‖z‖ ≤ 1`, and the duration bound applies.
example : (1 / 2 : ℝ) ^ 2 ≤ 2 * 1 / convexConst 1 2 0 1 * (1 / 4) :=
  collar_ray_duration one_pos two_pos le_rfl (by norm_num) (by norm_num) flatForm3D_bounds
    chord_flatRay

-- All hypotheses of the absorption theorem hold together for equal metrics.
example : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ z : E3, 1 - δ₀ ≤ ‖z‖ → flatForm3D z = flatForm3D z := by
  obtain ⟨δ₀, h0, -, H⟩ := nonlinear_collar_absorption_holder_3D (r₀ := 1 / 2) (r_c := 1)
    (c₀ := 1) (C := 2) (M₁ := 0) (M := 0) (K := 0) (M₂ := 1) (A := 0) (θ := 1) (α := 1) (K₀ := 1)
    (by norm_num) one_pos one_pos two_pos le_rfl le_rfl le_rfl (by norm_num) le_rfl one_pos le_rfl
    one_pos (by norm_num) zero_le_one
  have hz : ∀ z : E3, flatForm3D z - flatForm3D z = 0 := fun z => by
    ext u v; exact sub_self (flatForm3D z u v)
  refine ⟨δ₀, h0, H δ₀ h0 le_rfl _ _ _ _ flatForm3D_bounds flatForm3D_bounds ?_ ?_ (fun _ _ => rfl)
    ?_ (flat_absorption_hypotheses δ₀).1 ?_ (flat_absorption_hypotheses δ₀).2⟩
  · intro x _ y _ a b d; simp
  · exact contDiff_of_eq_zero hz
  · intro z _; rw [norm₂_eq_zero hz]; exact zero_le_one
  · intro B _ z _; rw [zero_mul]; exact (norm₁_eq_zero hz z).le

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.collar_taylor_smallness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_taylor_smallness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.collar_landau_interpolation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_landau_interpolation

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.energy_sub_le_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms energy_sub_le_quadratic

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.geodesic_endpoint_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_endpoint_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.geodesic_energy_pseudolinearization_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geodesic_energy_pseudolinearization_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.collar_ray_duration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_ray_duration

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.collar_ray_remainder_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_ray_remainder_sup

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.nonlinear_collar_absorption_holder_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_collar_absorption_holder_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.nonlinear_collar_absorption_into_normal_coercivity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_collar_absorption_into_normal_coercivity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.bump_pseudolinearization_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bump_pseudolinearization_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D.flat_absorption_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flat_absorption_hypotheses
