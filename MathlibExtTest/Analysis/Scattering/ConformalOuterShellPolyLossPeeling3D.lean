/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D

/-!
# Tests for `ConformalOuterShellPolyLossPeeling3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and a smoke test with a positive loss `m`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz LinearCollarStability)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D
open Set

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {f : E3 → ℝ} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M K α m : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)} (hr₀ : 0 < r₀) (hrR : r₀ < R)
    (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hk : 2 ≤ k) (hα : 0 < α) (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hm : m < (2 * k - 1) * α - k)
    (hext : HasConformalShellExtension g₁ g₂ f Dg₁ Dg₂ r₀ R c₀ C M K k)
    (h𝓠 : ∀ q : E3 → ℝ, (∀ z ∈ outerShell3D r₀ R, q z = Real.exp (2 * f z) - 1) → q ∈ 𝓠)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarPolyStability g₁ Dg₁ r₀ R k α m 𝓠) (z : E3)
    (hz : z ∈ outerShell3D r₀ R) : f z = 0 ∧ g₂ z = g₁ z := by
  fail_if_success
    (clear hm
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  fail_if_success
    (clear hαk
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  fail_if_success
    (clear hext
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  fail_if_success
    (clear hlens
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  fail_if_success
    (clear hstab
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  fail_if_success
    (clear hconv
     refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
         (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
       assumption)
  refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (𝓠 := 𝓠) (α := α) (m := m)
      (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;>
    assumption

/-- The order-`k` Taylor bound needs the vanishing outside the ball. -/
example {h : E3 → ℝ} {k : ℕ} {r_c ρ Λ : ℝ} (hh : ContDiff ℝ k h) (hρ : 0 < ρ)
    (hvan : ∀ z, r_c ≤ ‖z‖ → h z = 0) (hΛ : ∀ z, ρ ≤ ‖z‖ → ‖iteratedFDeriv ℝ k h z‖ ≤ Λ)
    (z : E3) (hz : ρ ≤ ‖z‖) (hz' : ‖z‖ ≤ r_c) : ‖h z‖ ≤ Λ * (r_c - ‖z‖) ^ k := by
  fail_if_success
    (clear hvan
     exact norm_le_mul_pow_of_vanishing (by assumption) hρ (by assumption) hΛ z hz hz')
  exact norm_le_mul_pow_of_vanishing hh hρ hvan hΛ z hz hz'

/-! ## Smoke tests -/

/-- A positive loss is allowed: with `k = 3` and `α = 3/4` the bound is `m < 3/4`. -/
example : (1 / 2 : ℝ) < (2 * (3 : ℕ) - 1) * (3 / 4) - (3 : ℕ) := by norm_num

example : ((3 : ℕ) : ℝ) ≤ 2 * ((3 : ℕ) - 1) * (3 / 4) := by norm_num

/-- The weakened hypothesis is met, for every `m ≥ 0`, in the one-sign Euclidean case. -/
example : ScalarCollarPolyStability euclid3D (fun _ _ _ => 0) (1 / 2) 1 3 ((3 : ℕ) / (3 + 1))
    (1 / 2) (signedFunctions (1 / 2) 1) :=
  euclid_scalarCollarPolyStability_signed (by norm_num) (by norm_num) (by norm_num)

-- All hypotheses of the polynomial-loss rigidity theorem hold together (`k = 3`, `α = 3/4`,
-- `m = 1/2`), with the stability hypothesis proved for functions of one sign. The pair is
-- `g₂ = g₁`, as the conclusion requires.
example : ∀ z ∈ outerShell3D (1 / 2) 1, (0 : ℝ) = 0 ∧ euclid3D z = euclid3D z := by
  have hs := euclid_scalarCollarPolyStability_signed (r₀ := 1 / 2) (R := 1) (m := 1 / 2)
    (by norm_num) (k := 3) (by norm_num) (by norm_num)
  refine conditional_conformal_outer_shell_rigidity_polyLoss_3D (f := fun _ => 0)
    (𝓠 := signedFunctions (1 / 2) 1) (α := (3 : ℕ) / (3 + 1)) (m := 1 / 2) (by norm_num)
    (by norm_num) one_pos one_pos le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (euclid_conformal_hypotheses 3)
    (fun q hq => Or.inl fun z hz => ?_) (euclid_hypotheses 3).2 hs
  rw [hq z hz]; simp

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.norm_le_mul_pow_of_vanishing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_mul_pow_of_vanishing

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.nonlinear_collar_absorption_polyLoss_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_collar_absorption_polyLoss_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.scalarCollarPolyStability_of_holder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarCollarPolyStability_of_holder

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.exists_next_layer_of_polyStability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_next_layer_of_polyStability

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.conditional_conformal_outer_shell_rigidity_polyLoss_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conditional_conformal_outer_shell_rigidity_polyLoss_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellPolyLossPeeling3D.euclid_scalarCollarPolyStability_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_scalarCollarPolyStability_signed
