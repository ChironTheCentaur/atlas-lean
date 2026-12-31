/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D

/-!
# Tests for `ConformalOuterShellLayerPeeling3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and smoke tests on `outerShell3D (1/2) 1`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz LinearCollarStability)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open Set

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {f : E3 → ℝ} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M K α : ℝ} {k : ℕ} {𝓠 : Set (E3 → ℝ)} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀)
    (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k)
    (hα : 0 < α) (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hext : HasConformalShellExtension g₁ g₂ f Dg₁ Dg₂ r₀ R c₀ C M K k)
    (h𝓠 : ∀ q : E3 → ℝ, (∀ z ∈ outerShell3D r₀ R, q z = Real.exp (2 * f z) - 1) → q ∈ 𝓠)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hstab : ScalarCollarHolderStability g₁ Dg₁ r₀ R k α 𝓠) (z : E3)
    (hz : z ∈ outerShell3D r₀ R) : f z = 0 ∧ g₂ z = g₁ z := by
  fail_if_success
    (clear hconv
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hαk
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hext
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear h𝓠
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hlens
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hstab
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  fail_if_success
    (clear hz
     refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
         (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption)
  refine conditional_conformal_outer_shell_rigidity_3D (𝓠 := 𝓠) (α := α) (Dg₁ := Dg₁)
    (Dg₂ := Dg₂) hr₀ hrR hc₀ hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ z ?_ <;> assumption

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R c₀ C M K α r K₀ δ₁ : ℝ}
    {k : ℕ} (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hK0 : 0 ≤ K)
    (hconv : 3 / (2 * c₀) * M * R < 1) (hk : 2 ≤ k) (hα : 0 < α)
    (hαk : (k : ℝ) ≤ 2 * (k - 1) * α)
    (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M) (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀ C M)
    (hK₁ : DerivLipschitz Dg₁ R K) (hK₂ : DerivLipschitz Dg₂ R K)
    (hreg : ContDiff ℝ k fun z => g₂ z - g₁ z)
    (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) (hr : r ∈ Ioc r₀ R)
    (hvan : ∀ z, r ≤ ‖z‖ → g₂ z = g₁ z) (hK₀ : 0 ≤ K₀) (hδ₁ : 0 < δ₁)
    (hst : ∀ δ, 0 < δ → δ ≤ δ₁ → LinearCollarStability g₁ g₂ Dg₁ r₀ r δ K₀ α) :
    ∃ δ > 0, ∀ z, r - δ ≤ ‖z‖ → g₂ z = g₁ z := by
  fail_if_success
    (clear hαk
     refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
         hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption)
  fail_if_success
    (clear hreg
     refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
         hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption)
  fail_if_success
    (clear hlens
     refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
         hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption)
  fail_if_success
    (clear hvan
     refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
         hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption)
  fail_if_success
    (clear hst
     refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
         hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption)
  refine exists_next_layer_of_stability (Dg₁ := Dg₁) (Dg₂ := Dg₂) (K₀ := K₀) (δ₁ := δ₁) hr₀ hc₀
    hC hM hK0 ?_ hk hα ?_ ?_ ?_ ?_ ?_ ?_ ?_ hr ?_ hK₀ hδ₁ ?_ <;> assumption

/-! ## Smoke tests on `outerShell3D (1/2) 1` -/

-- All hypotheses of the rigidity theorem hold together, with the stability hypothesis proved for
-- functions of one sign (`k = 3`, `α = 3/4`). The pair is `g₂ = g₁`, as the conclusion requires.
example : ∀ z ∈ outerShell3D (1 / 2) 1, (0 : ℝ) = 0 ∧ euclid3D z = euclid3D z := by
  have hs := euclid_scalarCollarHolderStability_signed (r₀ := 1 / 2) (R := 1) (by norm_num)
    (k := 3) (by norm_num)
  refine conditional_conformal_outer_shell_rigidity_3D (f := fun _ => 0)
    (𝓠 := signedFunctions (1 / 2) 1) (by norm_num) (by norm_num) one_pos one_pos le_rfl le_rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (euclid_conformal_hypotheses 3)
    (fun q hq => Or.inl fun z hz => ?_) (euclid_hypotheses 3).2 hs
  rw [hq z hz]; simp

-- The case without the stability hypothesis applies.
example : ∀ z ∈ outerShell3D (1 / 2) 1, (0 : ℝ) = 0 ∧ euclid3D z = euclid3D z :=
  euclid_conformal_outer_shell_rigidity_of_signed_3D (f := fun _ => 0) (k := 3) (by norm_num)
    (by norm_num) one_pos one_pos le_rfl le_rfl (by norm_num) le_rfl
    (euclid_conformal_hypotheses 3) (Or.inl fun _ _ => le_rfl) (euclid_hypotheses 3).2

-- The class for which stability is proved contains nonzero functions.
example : ∃ q ∈ signedFunctions (1 / 2) 1, (∃ Λ, IsCollarFunction q (1 / 2) 1 3 Λ) ∧
    ∃ z ∈ outerShell3D (1 / 2) 1, q z ≠ 0 :=
  exists_nonzero_signed_collarFunction (by norm_num) (by norm_num) (by norm_num)

-- A conformal difference is outside the radial gauge of `conditional_outer_shell_rigidity_3D`:
-- its radial part vanishes at `z ≠ 0` only if `f z = 0`.
example {f : E3 → ℝ} {z : E3} (hz : z ≠ 0)
    (h : (conformalChange f euclid3D z - euclid3D z) z z = 0) : f z = 0 := by
  rw [_root_.sub_apply, _root_.sub_apply, conformalChange_sub_apply, euclid3D, innerSL_apply_apply,
    real_inner_self_eq_norm_sq] at h
  exact conformalExcess_eq_zero_iff.1 ((mul_eq_zero.1 h).resolve_right (by positivity))

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.integral_conformal_difference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_conformal_difference

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.linearCollarStability_of_scalar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms linearCollarStability_of_scalar

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.exists_next_layer_of_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_next_layer_of_stability

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.exists_next_conformal_layer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_next_conformal_layer

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.conformal_outer_shell_rigidity_of_extension' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformal_outer_shell_rigidity_of_extension

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.conditional_conformal_outer_shell_rigidity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conditional_conformal_outer_shell_rigidity_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.euclid_scalarCollarHolderStability_signed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_scalarCollarHolderStability_signed

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.euclid_conformal_outer_shell_rigidity_of_signed_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_conformal_outer_shell_rigidity_of_signed_3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.euclid_conformal_hypotheses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclid_conformal_hypotheses

/--
info: 'MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D.exists_nonzero_signed_collarFunction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nonzero_signed_collarFunction
