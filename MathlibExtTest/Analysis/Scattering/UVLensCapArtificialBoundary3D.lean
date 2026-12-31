/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/

module

import MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

/-!
# Tests for `UVLensCapArtificialBoundary3D`

Axiom audit, negative controls (each load-bearing hypothesis is removed and the same closing tactic
fails, while it succeeds with all of them present), and smoke tests on `outerShell3D (1/2) 1`.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds DerivLipschitz convexConst)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MeasureTheory Set

/-! ## Negative controls -/

section Controls

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {γ γ' γ'' : ℝ → E3} {x₀ : E3}
  {r₀ R r c₀ C M a b d η s t : ℝ} {𝓕 : Set (E3 → ℝ)} {f : E3 → ℝ}

example (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M) (hd : 0 ≤ d) (hx : ‖x₀‖ = r) (hrR : r ≤ R)
    (hη : η ≤ (1 + d) * r) (hconv : 3 / (2 * c₀) * M * ((1 + d) * R) < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (h : ShellGeodesicOn g Dg γ γ' γ'' r₀ R a b)
    (hs : s ∈ Icc a b)
    (hcone : InCapCone x₀ d r η (convexConst c₀ C M ((1 + d) * R)) (γ s) (γ' s))
    (ht : t ∈ Icc a b) (htr : ‖γ t‖ ≤ r) : γ t ∈ lensCap x₀ d r η := by
  fail_if_success
    (clear hcone
     refine mem_lensCap_of_cone hc₀ hC hM hd hx hrR hη hconv hg h hs ?_ ht ?_ <;> assumption)
  fail_if_success
    (clear htr
     refine mem_lensCap_of_cone hc₀ hC hM hd hx hrR hη hconv hg h hs ?_ ht ?_ <;> assumption)
  fail_if_success
    (clear hconv
     refine mem_lensCap_of_cone hc₀ hC hM hd hx hrR hη ?_ hg h hs ?_ ht ?_ <;> assumption)
  refine mem_lensCap_of_cone hc₀ hC hM hd hx hrR hη ?_ hg h hs ?_ ht ?_ <;> assumption

example (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hcap : ∀ x₀ : E3, r₀ < ‖x₀‖ → ‖x₀‖ ≤ R → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ η ≤ ‖x₀‖ - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      LensCapInjectivity g Dg r₀ R (convexConst c₀ C M ((1 + d) * R)) 𝓕 x₀ d ‖x₀‖ η)
    (hf : f ∈ 𝓕) (hfc : ContinuousOn f (outerShell3D r₀ R))
    (hI : ShellXRayVanishes g Dg r₀ R f) : ∀ z ∈ outerShell3D r₀ R, f z = 0 := by
  fail_if_success
    (clear hcap
     refine shell_xray_injective_of_lensCap (𝓕 := 𝓕) hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ ?_ <;>
       assumption)
  fail_if_success
    (clear hfc
     refine shell_xray_injective_of_lensCap (𝓕 := 𝓕) hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ ?_ <;>
       assumption)
  fail_if_success
    (clear hI
     refine shell_xray_injective_of_lensCap (𝓕 := 𝓕) hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ ?_ <;>
       assumption)
  refine shell_xray_injective_of_lensCap (𝓕 := 𝓕) hr₀ hrR hc₀ hC hM hg ?_ ?_ ?_ ?_ <;>
    assumption

end Controls

/-! ## Smoke tests -/

/-- The Euclidean metric satisfies the bounds. -/
theorem euclid_bounds (r₀ R : ℝ) :
    CollarMetricBounds euclid3D (fun _ _ _ => 0) r₀ R 1 1 0 := by
  refine ⟨fun x _ u w => ?_, continuousOn_const, fun x _ a b => hasFDerivWithinAt_const _ _ _,
    fun x _ w => ?_, fun x _ w => ?_, fun x _ u v w => by simp⟩
  · rw [euclid3D, innerSL_apply_apply, innerSL_apply_apply, real_inner_comm]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]
  · rw [euclid3D, innerSL_apply_apply, real_inner_self_eq_norm_sq, one_mul]

/-- In the flat shell the hypotheses of the reduction hold together for nonnegative functions. -/
example {f : E3 → ℝ} (hf : ∀ z ∈ outerShell3D (1 / 2) 1, 0 ≤ f z)
    (hfc : ContinuousOn f (outerShell3D (1 / 2) 1))
    (hI : ShellXRayVanishes euclid3D (fun _ _ _ => 0) (1 / 2) 1 f) :
    ∀ z ∈ outerShell3D (1 / 2) 1, f z = 0 :=
  shell_xray_injective_nonneg (K := 0) (by norm_num) (by norm_num) one_pos one_pos le_rfl le_rfl
    (by norm_num) (euclid_bounds _ _) (fun x _ y _ a b d => by simp) hf hfc hI

/-- The X-ray hypothesis is not vacuous: the constant `1` does not satisfy it. -/
example : ¬ ShellXRayVanishes euclid3D (fun _ _ _ => 0) (1 / 2) 1 (fun _ => 1) := fun h => by
  have h1 := shell_xray_injective_nonneg (K := 0) (by norm_num) (by norm_num) one_pos one_pos
    le_rfl le_rfl (by norm_num) (euclid_bounds _ _) (fun x _ y _ a b d => by simp)
    (fun _ _ => zero_le_one) continuousOn_const h (EuclideanSpace.single 0 1)
    ⟨by simp; norm_num, by simp⟩
  exact one_ne_zero h1

/-- A slope cut-off as small as `1 / 1000` still lets lines leave the cap through the lower face. -/
example : ∃ z ∈ lensCap (EuclideanSpace.single 0 1) 1 1 (1 / 4), ∃ e : E3, ‖e‖ = 1 ∧
    inner ℝ (EuclideanSpace.single 0 1) e = 0 ∧ ∃ t : ℝ, 0 < t ∧
      ‖z + t • (e - ((1 / 1000 : ℝ) / 1) • EuclideanSpace.single 0 1)‖ < 1 ∧
      capDepth (EuclideanSpace.single 0 1) 1 1 (1 / 4)
        (z + t • (e - ((1 / 1000 : ℝ) / 1) • EuclideanSpace.single 0 1)) < 0 :=
  exists_line_leaving_lensCap zero_le_one (by simp) (by norm_num) (by norm_num) (by norm_num)

/-! ## Axiom audit -/

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.mem_lensCap_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_lensCap_iff

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.lensCap_subset_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lensCap_subset_shell

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.ball_subset_lensCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ball_subset_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.lensCap_subset_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lensCap_subset_ball

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.second_deriv_ge_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms second_deriv_ge_offset

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.capDepth_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capDepth_ge

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.capDepth_pos_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms capDepth_pos_of_cone

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.mem_lensCap_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mem_lensCap_of_cone

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.integral_indicator_lensCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_indicator_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.exists_shell_chord_of_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_shell_chord_of_cone

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.exists_line_leaving_lensCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_line_leaving_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.exists_capDepth_nonpos_of_not_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_capDepth_nonpos_of_not_cone

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.isLocalVanishingStep_of_lensCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isLocalVanishingStep_of_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.shell_xray_injective_of_lensCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_xray_injective_of_lensCap

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.lensCapInjectivity_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lensCapInjectivity_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D.shell_xray_injective_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shell_xray_injective_nonneg
