/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

open MeasureTheory Metric
open scoped InnerProductSpace FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D

/-! Statement freeze and axiom audit for MS6c-1 (the `J` identity). -/

/-- The kernel is Mathlib's Fourier kernel at `k = r U e₃`. -/
example (r : ℝ) (U : Rot) (x : R3) :
    jKer r U x = Complex.exp (↑(-2 * Real.pi * ⟪x, r • rotU U (bv 2)⟫_ℝ) * Complex.I) := rfl

/-- `J` is MS7's `habJ` of `𝓕(A₁ − A₂)`, written as one integral. -/
example (U : Rot) (r : ℝ) {H : Fin 3 → R3 → ℂ} (hH : ∀ j, Integrable (H j)) :
    habJ (fun j => 𝓕 (H j)) r U = ∫ x, (∑ j, rotFrameZ U j * H j x) * jKer r U x :=
  habJ_eq_integral U r hH

/-- The identity, restated. -/
example (P₁ P₂ : MagPot) {τ : ℝ} (hτ : τ ≠ 0) (U : Rot) (r : ℝ)
    {f₁ f₂ gs : R3 → ℂ} {Df₁ Df₂ : Fin 3 → R3 → ℂ}
    (hs : ContDiff ℝ (⊤ : ℕ∞) gs) (hsc : HasCompactSupport gs)
    (hH : ∀ j, Integrable (potDiff P₁ P₂ j))
    (hHB : ∀ j x, x ∉ ball (0 : R3) 1 → potDiff P₁ P₂ j x = 0)
    (hm : Integrable (fun x => jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x)) μB)
    (hf : Integrable (stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂) μB) :
    habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U =
      ((∫ x, stepZeroIntegrand P₁ P₂ (cgoU τ (rotHabFrame U) f₁) (cgoG τ (rotHabFrame U) f₁ Df₁)
          (cgoU τ (rotHabFrame U).neg f₂) (cgoG τ (rotHabFrame U).neg f₂ Df₂) x ∂μB) -
        ∫ x, stepZeroIntegrand P₁ P₂ f₁ Df₁ f₂ Df₂ x ∂μB) / (-2 * Complex.I * τ) -
      (∫ x, jDot U (potDiff P₁ P₂) x * (f₁ x * f₂ x -
          Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) ∂μB) -
      ∫ x, (jDot U (potDiff P₁ P₂) x - gs x) *
          (Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) - 1) * jKer r U x :=
  habJ_identity P₁ P₂ hτ U r hs hsc hH hHB hm hf

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D.habJ_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habJ_identity
