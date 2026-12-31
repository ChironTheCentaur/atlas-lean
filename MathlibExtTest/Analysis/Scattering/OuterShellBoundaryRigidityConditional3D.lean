/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D

/-!
# Tests for `OuterShellBoundaryRigidityConditional3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and smoke tests on `outerShell3D (1/2) 1`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz SameCollarTravelTimes)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MeasureTheory Set Filter Topology

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α : ℝ} {k : ℕ}
    {𝓗 : Set Form3D} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hext : HasShellExtension g₁ g₂ Dg₁ Dg₂ r₀ R c₀ C M K k)
    (hgauge : ∀ z ∈ outerShell3D r₀ R, ∀ w : E3, (g₂ z - g₁ z) z w = 0)
    (h𝓗 : ∀ h : Form3D, (∀ z ∈ outerShell3D r₀ R, h z = g₂ z - g₁ z) → h ∈ 𝓗)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : LinearCollarHolderStability g₁ Dg₁ r₀ R k α 𝓗) (z : E3)
    (hz : z ∈ outerShell3D r₀ R) : g₂ z = g₁ z := by
  fail_if_success
    (clear hconv
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hαk
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hext
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hgauge
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear h𝓗
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hlens
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hstab
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hz
     refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
       hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  refine conditional_outer_shell_rigidity_3D (𝓗 := 𝓗) (α := α) (Dg₁ := Dg₁) (Dg₂ := Dg₂) hr₀ hrR
    hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ r_c R c₀ C M K δ : ℝ}
    (hr₀ : 0 < r₀) (hrc : r₀ < r_c) (hrR : r_c ≤ R) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hh : ContDiff ℝ 2 fun z => g₂ z - g₁ z) (hvan : ∀ z, r_c ≤ ‖z‖ → g₂ z = g₁ z)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (hδ : δ < r_c - r₀) :
    SameCollarTravelTimes g₁ g₂ Dg₁ Dg₂ r₀ r_c δ := by
  fail_if_success
    (clear hvan
     refine sameCollarTravelTimes_of_lens hr₀ hrc hrR hc₀ hC hM hK0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
       assumption)
  fail_if_success
    (clear hlens
     refine sameCollarTravelTimes_of_lens hr₀ hrc hrR hc₀ hC hM hK0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
       assumption)
  fail_if_success
    (clear hδ
     refine sameCollarTravelTimes_of_lens hr₀ hrc hrR hc₀ hC hM hK0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
       assumption)
  fail_if_success
    (clear hK₂
     refine sameCollarTravelTimes_of_lens hr₀ hrc hrR hc₀ hC hM hK0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
       assumption)
  refine sameCollarTravelTimes_of_lens hr₀ hrc hrR hc₀ hC hM hK0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    assumption

/-! ## Smoke tests on `outerShell3D (1/2) 1` -/

-- All hypotheses of the rigidity theorem hold together, with the stability hypothesis proved for
-- the class of nonnegative perturbations (`k = 3`, `α = 3/4`).
example : ∀ z ∈ outerShell3D (1 / 2) 1, euclid3D z = euclid3D z := by
  have h := euclid_hypotheses (r₀ := 1 / 2) (R := 1) 3
  have hs := euclid_linearCollarHolderStability_nonneg (r₀ := 1 / 2) (R := 1) (by norm_num)
    (k := 3) (by norm_num)
  refine conditional_outer_shell_rigidity_3D (𝓗 := nonnegTensors (1 / 2) 1) (by norm_num)
    (by norm_num) one_pos one_pos le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h.1 (fun z _ w => ?_) (fun h hh z hz v => ?_) h.2 hs
  · exact sub_self (euclid3D z z w)
  · rw [hh z hz]; exact (sub_self (euclid3D z v v)).ge

-- The unconditional case applies.
example : ∀ z ∈ outerShell3D (1 / 2) 1, ∀ u w : E3, euclid3D z u w = inner ℝ u w := by
  have h := euclid_hypotheses (r₀ := 1 / 2) (R := 1) 3
  refine euclid_outer_shell_rigidity_of_ge_3D (k := 3) (by norm_num) (by norm_num) one_pos one_pos
    le_rfl le_rfl (by norm_num) le_rfl h.1 (fun z _ w => ?_) (fun z _ v => ?_) h.2
  · rw [euclid3D, innerSL_apply_apply]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq]

-- The class for which stability is proved contains nonzero tensors.
example : ∃ h ∈ nonnegTensors (1 / 2) 1, (∃ Λ, IsRadialGaugeTensor h (1 / 2) 1 3 Λ) ∧
    ∃ z ∈ outerShell3D (1 / 2) 1, h z ≠ 0 :=
  exists_nonzero_nonneg_gauge_tensor (by norm_num) (by norm_num) 3 (by norm_num)

-- The exponent condition is not met by `k = 2` with `α = k / (k + 1)`, and is met by `k = 3`.
example : ¬ (2 : ℝ) ≤ 2 * (2 - 1) * (2 / (2 + 1)) ∧ (3 : ℝ) ≤ 2 * (3 - 1) * (3 / (3 + 1)) := by
  norm_num

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.ShellGeodesicOn.unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ShellGeodesicOn.unique

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.sameCollarTravelTimes_of_lens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sameCollarTravelTimes_of_lens

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.collar_interpolation_order' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collar_interpolation_order

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.exists_next_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_next_layer

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.outer_shell_rigidity_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms outer_shell_rigidity_of_extension

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.conditional_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conditional_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.conditional_outer_shell_rigidity_pullback_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conditional_outer_shell_rigidity_pullback_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.euclid_linearCollarHolderStability_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_linearCollarHolderStability_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.euclid_outer_shell_rigidity_of_ge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_outer_shell_rigidity_of_ge_3D

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.euclid_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.exists_nonzero_nonneg_gauge_tensor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_nonneg_gauge_tensor

/--
info: 'MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D.exists_diffeo_conditional_rigidity_conformal_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_diffeo_conditional_rigidity_conformal_3D
