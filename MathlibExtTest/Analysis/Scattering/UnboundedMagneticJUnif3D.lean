/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticConjForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBoth3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJBound3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSolB3D
open MathlibExt.Analysis.Scattering.HabermanCGOEquation3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
open scoped ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D

/-! Statement freeze and axiom audit for UnboundedMagneticJUnif3D. -/

/-- `exists_magBilin_dot_unif`, as stated. -/
example (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (_hP : MagIntCoeff P),
      (∀ j, ∀ x, R < ‖x‖ → P.A j x = 0) → (∀ x, R < ‖x‖ → P.g0 x = 0) →
      (∀ j, ∀ x, R < ‖x‖ → P.g j x = 0) → ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ B : HabXDotSp τ F →L[ℂ] HabXDotSp τ F.neg →L[ℂ] ℂ, ‖B‖ ≤ C * ε ∧
        ∀ u v, B (habEmbedDot τ F u) (habEmbedDot τ F.neg v) =
          ∫ x, magBilinIntegrand τ F P u (sGrad u) v (sGrad v) x := by
  apply exists_magBilin_dot_unif <;> assumption

/-- `exists_magCGO_sol_loc_unif`, as stated. -/
example (R₀ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (_hP : MagCoeff P R₀), ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame)
      (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ (a : 𝓢(R3, ℂ)) (ℓ : StrongDual ℂ (HabXDotSp τ F)),
          (∀ (χ : R3 → ℂ) (hχ : IsTest χ), tsupport χ ⊆ ball (0 : R3) 2 →
            conj (ℓ (habEmbedDot τ F (conjTest hχ.1 hχ.2))) =
              (∫ x, magConjIntegrand τ F P a (fun j => pd j a) χ (fun j => pd j χ) x) -
                ∫ x, habDeltaZeta τ F a x * χ x) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * ‖ℓ‖ ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply exists_magCGO_sol_loc_unif <;> assumption

/-- `exists_magCGO_sol_src_loc_unif'`, as stated. -/
example (R₀ : ℝ) {θ : 𝓢(R3, ℂ)} {Rθ : ℝ}
    (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1) (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P : MagPot} (hP : MagCoeff P R₀), ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame)
      (ε : ℝ), 0 ≤ ε → C * ε ≤ 1 / 2 →
      HabMagBilinSmall τ F P (ENNReal.ofReal (ε ^ 2)) →
      ∃ (Φ : HabXDotSp τ F → R3 → ℂ) (DΦ : R3 → HabXDotSp τ F → R3 → ℂ),
        HabRealise6 τ F Φ DΦ ∧
        ∀ a : 𝓢(R3, ℂ), ∀ S : ℝ, 0 ≤ S →
          HabMagSrcSmallLoc τ F hP.magIntCoeff a θ (ENNReal.ofReal (S ^ 2)) →
          ∃ ψ : HabXDotSp τ F, ‖ψ‖ ≤ 2 * (C * S) ∧
            IsMagSolB P (cgoU τ F (cgoF Φ a ψ)) (cgoG τ F (cgoF Φ a ψ) (cgoDF DΦ a ψ)) := by
  apply exists_magCGO_sol_src_loc_unif' <;> assumption

/-- `norm_integral_jDot_ww_le_unif`, as stated. -/
example {R₀ : ℝ} (hR : R₀ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (_hP₁ : MagCoeff P₁ R₀) (_hP₂ : MagCoeff P₂ R₀)
      (U : Rot) (τ : ℝ), 1 ≤ τ → ∀ (F : HabFrame) (ε : ℝ), 0 ≤ ε →
      HabStepZeroSmall τ F (jPot U P₁ P₂) zeroPot (ENNReal.ofReal (ε ^ 2)) →
      ∀ (Φ₁ : HabXDotSp τ F → R3 → ℂ) (DΦ₁ : R3 → HabXDotSp τ F → R3 → ℂ)
        (Φ₂ : HabXDotSp τ F.neg → R3 → ℂ) (DΦ₂ : R3 → HabXDotSp τ F.neg → R3 → ℂ),
        HabRealise6 τ F Φ₁ DΦ₁ → HabRealise6 τ F.neg Φ₂ DΦ₂ →
        ∀ (ψ₁ : HabXDotSp τ F) (ψ₂ : HabXDotSp τ F.neg),
          ‖∫ x, jDot U (potDiff P₁ P₂) x * Φ₁ ψ₁ x * Φ₂ ψ₂ x ∂μB‖ ≤ C * ε * ‖ψ₁‖ * ‖ψ₂‖ := by
  apply norm_integral_jDot_ww_le_unif <;> assumption

/-- `exists_habJ_le_small_unif`, as stated. -/
example {R₀ : ℝ} (hR : R₀ < 1)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {P₁ P₂ : MagPot} (hP₁ : MagCoeff P₁ R₀) (hP₂ : MagCoeff P₂ R₀),
    MemLp P₁.g0 3 μB → (∀ j, MemLp (P₁.g j) 3 μB) →
    MemLp P₂.g0 3 μB → (∀ j, MemLp (P₂.g j) 3 μB) → ∀ τ : ℝ, 1 ≤ τ →
      ∀ (U : Rot) (r δ ε₀ εj ε₁ ε₂ S M : ℝ), 0 ≤ δ → 0 ≤ ε₀ →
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
  apply exists_habJ_le_small_unif <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D.exists_magBilin_dot_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magBilin_dot_unif

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D.exists_magCGO_sol_loc_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_loc_unif

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D.exists_magCGO_sol_src_loc_unif'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magCGO_sol_src_loc_unif'

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D.norm_integral_jDot_ww_le_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_integral_jDot_ww_le_unif

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticJUnif3D.exists_habJ_le_small_unif' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habJ_le_small_unif

