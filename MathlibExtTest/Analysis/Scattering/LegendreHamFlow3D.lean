/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LegendreHamFlow3D

/-!
# Tests for `LegendreHamFlow3D`

Negative controls (end-point agreement, cut-off speed and inverse derivative each removed: the
same closing term fails), a flat example where the push-forward of a wrong spray is NOT the
Hamiltonian field (so the acceleration hypothesis is load-bearing), and the audit of axioms.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D (E3 SameShellLensData)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
  (ConformalChordFlow geoField)
open MathlibExt.Analysis.Scattering.SUVHamiltonianIdentity3D
open MathlibExt.Analysis.Scattering.LegendreHamFlow3D
open Set
open scoped ContDiff

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.LegendreHamFlow3D

/-! ## Negative controls -/

example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hlensT : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₁ Gm₂ : CoMetric3D} {DGm₁ DGm₂ : CoDeriv3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v)
    (hDg₂ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₂ x u v w = fderiv ℝ g₂ x w u v)
    (hDGm₂ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₂ x w c) = -Dg₂ x (Gm₂ x c) (Gm₂ x d) w)
    (hbdy : ∀ x : E3, ‖x‖ = R → g₁ x = g₂ x) (bdf : E3 → ℝ) (Fd : ℝ)
    {γ γ' γ'' : ℝ → E3} {T : ℝ} (hγ : IsUnitShellGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R T)
    (h1 : ‖γ (-T)‖ = R) (h2 : ‖γ T‖ = R)
    (hspd : ∀ t ∈ Icc (-T) T, ‖Gm₂ (γ t) (g₁ (γ t) (γ' t))‖ ≤ F.V)
    (hg₁ : ContDiff ℝ 1 g₁)
    (hDg₁ : ∀ x ∈ outerShell3D r₀ R, ∀ u v w, Dg₁ x u v w = fderiv ℝ g₁ x w u v)
    (hDGm₁ : ∀ x ∈ outerShell3D r₀ R, ∀ w (c d : Cov3),
      d (DGm₁ x w c) = -Dg₁ x (Gm₁ x c) (Gm₁ x d) w)
    (hV₁ : Continuous (hamField Gm₁ DGm₁))
    (hinv : ∀ x ∈ outerShell3D r₀ R, ∀ ξ : Cov3, g₁ x (Gm₁ x ξ) = ξ)
    (hinv' : ∀ x ∈ outerShell3D r₀ R, ∀ v : E3, Gm₁ x (g₁ x v) = v)
    (hsymm : ∀ x ∈ outerShell3D r₀ R, ∀ v w : E3, g₁ x v w = g₁ x w v) :
    ∫ s in (0 : ℝ)..2 * T, suvUIntegrand g₁ Gm₁ DGm₁ Gm₂ DGm₂
      (legendreFlow F hg hGm hLM hML) bdf Fd (chordLift g₁ γ γ' T) (2 * T) s = 0 := by
  fail_if_success
    (clear hbdy
     exact suv_identity_u_of_tangent F hlensT hg hGm hLM hML hDg₂ hDGm₂ (by assumption) bdf Fd
      hγ h1 h2 hspd hg₁ hDg₁ hDGm₁ hV₁ hinv hinv' hsymm)
  fail_if_success
    (clear hspd
     exact suv_identity_u_of_tangent F hlensT hg hGm hLM hML hDg₂ hDGm₂ hbdy bdf Fd
      hγ h1 h2 (by assumption) hg₁ hDg₁ hDGm₁ hV₁ hinv hinv' hsymm)
  fail_if_success
    (clear hDGm₂
     exact suv_identity_u_of_tangent F hlensT hg hGm hLM hML hDg₂ (by assumption) hbdy bdf Fd
      hγ h1 h2 hspd hg₁ hDg₁ hDGm₁ hV₁ hinv hinv' hsymm)
  exact suv_identity_u_of_tangent F hlensT hg hGm hLM hML hDg₂ hDGm₂ hbdy bdf Fd
    hγ h1 h2 hspd hg₁ hDg₁ hDGm₁ hV₁ hinv hinv' hsymm

/-- Smoothness of the conjugated derivative needs the tangent flow derivative's smoothness. -/
example {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R : ℝ}
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) {Gm₂ : CoMetric3D}
    (hg : ContDiff ℝ 1 g₂) (hGm : ContDiff ℝ 1 Gm₂) (hLM : ∀ x ξ, g₂ x (Gm₂ x ξ) = ξ)
    (hML : ∀ x v, Gm₂ x (g₂ x v) = v) (hgs : ContDiff ℝ ∞ g₂) (hGms : ContDiff ℝ ∞ Gm₂)
    (hΦ₂ : ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ => F.Φ₂ y.1 y.2))
    (hDΦ₂ : ContDiff ℝ ∞ (fun y : (E3 × E3) × ℝ => F.DΦ₂ y.1 y.2))
    {κc : E3 → Phase3} (hκ : ContDiff ℝ ∞ κc) :
    ContDiff ℝ ∞ (fun z : E3 × ℝ => (legendreFlow F hg hGm hLM hML).DΦ (κc z.1) z.2) := by
  fail_if_success
    (clear hDΦ₂
     exact contDiff_legendreFlow_DΦ F hg hGm hLM hML hgs hGms hΦ₂ (by assumption) hκ)
  exact contDiff_legendreFlow_DΦ F hg hGm hLM hML hgs hGms hΦ₂ hDΦ₂ hκ

/-! ## The acceleration hypothesis is load-bearing -/

/-- The flat metric. -/
def flatG : Form3D := fun _ => innerSL ℝ

/-- The flat raising operator `c ↦ Σⱼ c(eⱼ) eⱼ`. -/
def flatGm : CoMetric3D := fun _ => ∑ j, (ContinuousLinearMap.apply ℝ ℝ (e j)).smulRight (e j)

/-- With the wrong spray `(v, e₀)` (the flat geodesics have zero acceleration), the push-forward
field is not the Hamiltonian field: its momentum part at the origin is `⟪e₀, ·⟫ ≠ 0`. -/
example : legField flatG flatGm (geoField fun _ _ => e 0) (0, 0) ≠
    hamField flatGm (fun _ => 0) (0, 0) := by
  intro h
  have h2 := congrArg (fun p : Phase3 => p.2 (e 0)) h
  rw [legField, (hasFDerivAt_legL (g := flatG) contDiff_const (legM flatGm (0, 0))).fderiv] at h2
  have hf : fderiv ℝ flatG (legM flatGm (0, 0)).1 = 0 := fderiv_const_apply _
  simp only [ContinuousLinearMap.prod_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_fst',
    hf, zero_apply, add_zero, geoField, hamField, smul_apply,
    quadDeriv_apply, zero_apply, map_zero, smul_zero] at h2
  simp only [flatG] at h2
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at h2
  simp [e] at h2

/-! ## Axiom audit -/

/--
info: 'MathlibExt.Analysis.Scattering.LegendreHamFlow3D.suv_identity_u_of_tangent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms suv_identity_u_of_tangent

/--
info: 'MathlibExt.Analysis.Scattering.LegendreHamFlow3D.legendreFlow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendreFlow

/--
info: 'MathlibExt.Analysis.Scattering.LegendreHamFlow3D.legField_geoField_eq_hamField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legField_geoField_eq_hamField

/--
info: 'MathlibExt.Analysis.Scattering.LegendreHamFlow3D.legendre_lens' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms legendre_lens

/--
info: 'MathlibExt.Analysis.Scattering.LegendreHamFlow3D.contDiff_legendreFlow_DΦ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_legendreFlow_DΦ

end MathlibExtTest.Analysis.Scattering.LegendreHamFlow3D

end
