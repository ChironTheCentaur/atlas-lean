/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter Metric
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D
open MathlibExt.Analysis.Scattering.HabermanCGOSobolev3D
open MathlibExt.Analysis.Scattering.HabermanCGOWeakSol3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticDataTerm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJFrame3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCutPhi3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D

/-! Statement freeze and axiom audit for UnboundedMagneticJGood3D. -/

/-- `toReal_eLpNorm_μB_le_cut`, as stated. -/
example {θ : R3 → ℂ} (hθ : ∀ x ∈ ball (0 : R3) 1, θ x = 1)
    {f : R3 → ℂ} {c : ℝ} (hc : eLpNorm (fun x => θ x * f x) 2 volume ≤ ENNReal.ofReal c)
    (hc0 : 0 ≤ c) : (eLpNorm f 2 μB).toReal ≤ c := by
  apply toReal_eLpNorm_μB_le_cut <;> assumption

/-- `exists_habJ_le_small`, as stated. -/
example {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
      0 ≤ εj → 0 ≤ ε₁ → 0 ≤ ε₂ → 0 ≤ S → 0 ≤ M → MagDataErrLe P₁ P₂ δ →
      C * ε₁ ≤ 1 / 2 → C * ε₂ ≤ 1 / 2 →
      HabStepZeroSmall τ (rotHabFrame U) P₁ P₂ (ENNReal.ofReal (ε₀ ^ 2)) →
      HabStepZeroSmall τ (rotHabFrame U) (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (εj ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U) P₁ (ENNReal.ofReal (ε₁ ^ 2)) →
      HabMagBilinSmall τ (rotHabFrame U).neg P₂.negA (ENNReal.ofReal (ε₂ ^ 2)) →
      ∀ a₁ a₂ : 𝓢(R3, ℂ),
      HabMagSrcSmallLoc τ (rotHabFrame U) hP₁.magIntCoeff a₁ θ (ENNReal.ofReal (S ^ 2)) →
      HabMagSrcSmallLoc τ (rotHabFrame U).neg (magCoeff_negA hP₂).magIntCoeff a₂ θ
        (ENNReal.ofReal (S ^ 2)) →
      (eLpNorm a₁ 2 μB).toReal ≤ M → (eLpNorm a₂ 2 μB).toReal ≤ M →
      (∀ j, (eLpNorm (fun x => pd j a₁ x) 2 μB).toReal ≤ M) →
      (∀ j, (eLpNorm (fun x => pd j a₂ x) 2 μB).toReal ≤ M) →
      (ampM a₁).toReal ≤ M ^ 2 → (ampM a₂).toReal ≤ M ^ 2 →
      (eLpNorm (⇑a₁) 6 μB).toReal ≤ M → (eLpNorm (⇑a₂) 6 μB).toReal ≤ M →
      ∀ {gs : R3 → ℂ}, ContDiff ℝ (⊤ : ℕ∞) gs → HasCompactSupport gs → ∀ {K : ℝ},
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x)‖ ≤ K) →
      (∀ x ∈ ball (0 : R3) 1, a₁ x * a₂ x =
        Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) gs x) * jKer r U x) →
      ‖habJ (fun j => 𝓕 (potDiff P₁ P₂ j)) r U‖ ≤
        (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
              3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
          (‖∫ x, stepZeroIntegrand P₁ P₂ a₁ (sGrad a₁) a₂ (sGrad a₂) x‖ +
            C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
              (2 * (C * S)) ^ 2))) / (2 * τ) +
        (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal *
          (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) +
        C * εj * (2 * (C * S)) ^ 2 +
        (K + 1) * ∫ x, ‖jDot U (potDiff P₁ P₂) x - gs x‖ := by
  apply exists_habJ_le_small <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D.toReal_eLpNorm_μB_le_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toReal_eLpNorm_μB_le_cut

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D.exists_habJ_le_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habJ_le_small

