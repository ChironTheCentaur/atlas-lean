/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D`

Axiom guards, the instance (`normL_bounded_refl`), and negative controls: the bound does not
elaborate without the unit hypothesis or without coercivity.
-/

open Metric
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D (Form3D)
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D

/-- `V4`'s `hLb` for the identity chart, the Euclidean form and the identity weight. -/
example : ∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w,
    ‖normL (fun _ => innerSL ℝ) (fun _ _ => 1) zeroChordMaps (OpenPartialHomeomorph.refl E3)
      (fun _ => innerSL ℝ) χ 0 1 h x w‖ ≤ B := by
  obtain ⟨B, hB⟩ := normL_bounded_refl
  exact fun χ S hχ => ⟨B, hB χ S hχ⟩

/-- Negative control: without `hU` the statement does not elaborate. -/
example : True := by
  fail_if_success
    have : ∀ {G g : Form3D} {DΦ₂ : Weight} {c : ChordMaps} {e : OpenPartialHomeomorph E3 E3}
        {x₁ : E3} {ρ₁ cg : ℝ}, ContinuousOn e.symm (closedBall x₁ ρ₁) →
        ContinuousOn (fderiv ℝ e.symm) (closedBall x₁ ρ₁) → 0 < cg →
        (∀ x ∈ closedBall x₁ ρ₁, ∀ w : E3, cg * ‖w‖ ^ 2 ≤ g x w w) → Continuous G →
        ContinuousOn (fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2))
          ((e.symm '' closedBall x₁ ρ₁) ×ˢ Set.univ) →
        ∃ B, ∀ χ S, SlopeCut χ S → ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B :=
      fun hes hdes hcg hgl hG hD => normL_bounded hes hdes hcg hgl hG hD
  trivial

/-- Negative control: without coercivity (here a bogus `le_rfl`) the statement does not
elaborate. -/
example : True := by
  fail_if_success
    have : ∀ {G g : Form3D} {DΦ₂ : Weight} {c : ChordMaps} {e : OpenPartialHomeomorph E3 E3}
        {x₁ : E3} {ρ₁ cg : ℝ}, ContinuousOn e.symm (closedBall x₁ ρ₁) →
        ContinuousOn (fderiv ℝ e.symm) (closedBall x₁ ρ₁) → 0 < cg → Continuous G →
        ContinuousOn (fun p : E3 × E3 => DΦ₂ p (c.exitT p.1 p.2))
          ((e.symm '' closedBall x₁ ρ₁) ×ˢ Set.univ) →
        (∀ p ∈ (e.symm '' closedBall x₁ ρ₁) ×ˢ (Set.univ : Set E3),
          IsUnit (DΦ₂ p (c.exitT p.1 p.2))) →
        ∃ B, ∀ χ S, SlopeCut χ S → ∀ h x w, ‖normL G DΦ₂ c e g χ x₁ ρ₁ h x w‖ ≤ B :=
      fun {_ _ _ _ _ _ _ cg} hes hdes hcg hG hD hU =>
        normL_bounded (cg := cg) hes hdes hcg (fun _ _ _ => le_rfl) hG hD hU
  trivial

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.norm_projPL_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_projPL_le

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.abs_metricWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_metricWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.norm_launch_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_launch_le

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.ringInverse_continuousAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ringInverse_continuousAt

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normL_bounded

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_hLb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normL_hLb

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_bounded_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normL_bounded_refl

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_hLb_of_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normL_hLb_of_flow

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.exists_uniform_coercive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_uniform_coercive

/--
info: 'MathlibExt.Analysis.Scattering.VecThinCapNormLBound3D.normL_bound_statement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normL_bound_statement

