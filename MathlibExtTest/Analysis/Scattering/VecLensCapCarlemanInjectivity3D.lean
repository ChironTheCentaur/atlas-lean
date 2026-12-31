/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D`

Axiom guards; the end-to-end use (conformal outer-shell rigidity of #1579 from estimates on caps);
negative controls showing that the cap estimates and the weight bound are both used.
-/

open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
  (Form3D CollarMetricBounds IsUnitShellGeodesic3D)
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLayerPeeling3D
open MathlibExt.Analysis.Scattering.ConformalOuterShellLinearPeeling3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open Set

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.sq_g_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_g_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.abs_g_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_g_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.norm_sq_le_of_unit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sq_le_of_unit

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.norm_projP_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_projP_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.norm_chordTransform_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_chordTransform_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.norm_vecChordTransform_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_vecChordTransform_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.vecChordTransform_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecChordTransform_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.abs_vecCapForm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_vecCapForm_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.hasDerivWithinAt_translate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivWithinAt_translate

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.unit_of_shellGeodesicOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unit_of_shellGeodesicOn

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.exists_vecChord_of_small_slope' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_vecChord_of_small_slope

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.norm_fderiv_smul_single' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_fderiv_smul_single

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.vecLensCapInjectivity_of_coercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vecLensCapInjectivity_of_coercivity

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.collarMetricBounds_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarMetricBounds_mono

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.isUnitShellGeodesic3D_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isUnitShellGeodesic3D_mono

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.weightBoundedOnChords_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weightBoundedOnChords_mono

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.fderiv_eq_zero_of_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_eq_zero_of_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.grad_eq_zero_of_le_norm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_eq_zero_of_le_norm

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.abs_apply_le_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_apply_le_sum

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.grad_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.continuousOn_grad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_grad

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.capDepth_self_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capDepth_self_pos

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.grad_eq_zero_of_vecLensCapCoercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms grad_eq_zero_of_vecLensCapCoercivity

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.collarGradInjectivity_of_vecLensCapCoercivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarGradInjectivity_of_vecLensCapCoercivity

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.weightBoundedOnChords_of_continuousOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weightBoundedOnChords_of_continuousOn

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.weightBoundedOnChords_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weightBoundedOnChords_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D.collarGradInjectivity_of_vecLensCapCoercivity_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms collarGradInjectivity_of_vecLensCapCoercivity_flow

/-! ## End to end: #1579's conformal rigidity from estimates on caps -/

/-- Conformal outer-shell rigidity (#1579) with its named hypothesis `CollarGradInjectivity`
replaced by the weighted vector estimate on one cap at each point of each level. The weight
bound comes from the flow package itself, so no other hypothesis is added. -/
example {f : E3 → ℝ} {g₁ g₂ : Form3D} {Dg₁ Dg₂ : E3 → E3 → E3 → E3 →L[ℝ] ℝ}
    {r₀ R c₀ C M c₀' C' M' : ℝ} (hr₀ : 0 < r₀) (hrR : r₀ < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hg₁ : CollarMetricBounds g₁ Dg₁ r₀ R c₀ C M)
    (hg₂ : CollarMetricBounds g₂ Dg₂ r₀ R c₀' C' M') (hconf : g₂ = conformalChange f g₁)
    (hf : ContDiff ℝ 1 f) (hout : ∀ z, R ≤ ‖z‖ → f z = 0)
    (F : ConformalChordFlow g₁ g₂ Dg₁ Dg₂ r₀ R) (hlens : SameShellLensData g₁ g₂ Dg₁ Dg₂ r₀ R)
    (hcap : ∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ 2 * η ≤ r_c - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      VecLensCapCoercivity g₁ Dg₁ F.DΦ₂ (r_c - 2 * η) R p d r_c η) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  conditional_conformal_outer_shell_rigidity_linear_3D hr₀ hrR hc₀ hg₁ hg₂ hconf hf hout F hlens
    (collarGradInjectivity_of_vecLensCapCoercivity_flow F hr₀ hc₀ hC hM hg₁ hcap)

/-! ## Negative controls: each input is used -/

example {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {r₀ R c₀ C M : ℝ}
    (hr₀ : 0 < r₀) (hc₀ : 0 < c₀) (hC : 0 < C) (hM : 0 ≤ M)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hK : ∀ T₀, ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K)
    (hcap : ∀ r_c ∈ Ioc r₀ R, ∀ p : E3, ‖p‖ = r_c → ∃ d η : ℝ, 0 ≤ d ∧ 0 < η ∧ 2 * η ≤ r_c - r₀ ∧
      3 / (2 * c₀) * M * ((1 + d) * R) < 1 ∧
      VecLensCapCoercivity g Dg DΦ₂ (r_c - 2 * η) R p d r_c η) :
    CollarGradInjectivity g Dg DΦ₂ r₀ R := by
  fail_if_success
    (clear hcap
     exact collarGradInjectivity_of_vecLensCapCoercivity hr₀ hc₀ hC hM hg hK (by assumption))
  fail_if_success
    (clear hK
     exact collarGradInjectivity_of_vecLensCapCoercivity hr₀ hc₀ hC hM hg (by assumption) hcap)
  exact collarGradInjectivity_of_vecLensCapCoercivity hr₀ hc₀ hC hM hg hK hcap

/-- The weight bound needs the continuity of `DΦ₂`. -/
example {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {r₀ R c₀ C M T₀ : ℝ}
    (hc₀ : 0 < c₀) (hg : CollarMetricBounds g Dg r₀ R c₀ C M)
    (hD : ContinuousOn (fun q : (E3 × E3) × ℝ => DΦ₂ q.1 q.2) (univ ×ˢ Ici 0)) :
    ∃ K, 0 ≤ K ∧ WeightBoundedOnChords g Dg DΦ₂ r₀ R T₀ K := by
  fail_if_success
    (clear hD
     exact weightBoundedOnChords_of_continuousOn hc₀ hg (by assumption) T₀)
  exact weightBoundedOnChords_of_continuousOn hc₀ hg hD T₀

/-- The centre of a cap has positive depth (a numeric instance). -/
example : 0 < capDepth (EuclideanSpace.single 0 1) 1 1 (1 / 4) (EuclideanSpace.single 0 1) :=
  capDepth_self_pos zero_le_one (by simp) (by norm_num) (by norm_num)
