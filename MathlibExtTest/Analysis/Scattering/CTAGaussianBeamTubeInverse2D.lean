/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D

set_option autoImplicit false

/-! # Tests for `CTAGaussianBeamTubeInverse2D`

Axiom guards for the public results, and a check that the main theorem yields, at every strip
point, exactly the five chart hypotheses of the 3b-2d residual bound.
-/

open Set
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D
open MathlibExt.Analysis.Scattering.CTAGaussianBeamChain3D
open MathlibExt.Analysis.Scattering.ExplicitCornerScattering3D (R2)

/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D.exists_injOn_thickening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_injOn_thickening
/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.fderiv_tubeChart_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.fderiv_tubeChart_apply
/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.exists_fderiv_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.exists_fderiv_equiv
/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTube2D.IsTubeGeodesic.tubeLap1_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IsTubeGeodesic.tubeLap1_zero
/--
info: 'MathlibExt.Analysis.Scattering.CTAGaussianBeamTubeInverse2D.exists_tubeInverseChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tubeInverseChart

/-- The five chart bounds at a strip point, as `norm_ctaCarlemanOp_quarter_tubeBeam_le` uses them,
together with `Θ (Φ (t, s)) = (t, s)`. -/
example {μ : R2 → ℝ} {γ : ℝ → R2} {θ : ℝ → ℝ} (h : IsTubeGeodesic μ γ θ) (a b : ℝ)
    (hinj : InjOn γ (Icc a b)) :
    ∃ δ > 0, ∃ C ≥ 0, ∃ C₂ ≥ 0, ∃ β : ℝ → ℝ, ∃ Θ : R2 → ℝ × ℝ,
      ∀ t ∈ Icc a b, ∀ s ∈ Icc (-δ) δ,
        Θ (tubeChart μ γ θ (t, s)) = (t, s) ∧
        |chartInvMetric11 μ Θ (tubeChart μ γ θ (t, s)) - 1 - β t * s ^ 2| ≤ C * |s| ^ 3 ∧
        |chartInvMetric12 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * s ^ 2 ∧
        |chartInvMetric22 μ Θ (tubeChart μ γ θ (t, s)) - 1| ≤ C * |s| ∧
        |chartLap1 μ Θ (tubeChart μ γ θ (t, s))| ≤ C * |s| ∧
        |chartLap2 μ Θ (tubeChart μ γ θ (t, s))| ≤ C₂ := by
  obtain ⟨δ, hδ, C, hC, C₂, hC₂, β, -, Θ, U, V, -, hSU, -, -, -, hleft, -, hb⟩ :=
    exists_tubeInverseChart h a b hinj
  exact ⟨δ, hδ, C, hC, C₂, hC₂, β, Θ, fun t ht s hs =>
    ⟨hleft _ (hSU ⟨ht, hs⟩), hb t ht s hs⟩⟩
