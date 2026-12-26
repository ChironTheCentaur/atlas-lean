/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Filter Metric Set
open scoped SchwartzMap ENNReal LineDeriv FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroAmp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTwist3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcLoc3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D

/-! Statement freeze and axiom audit for UnboundedMagneticA1Wire3D. -/

/-- `habJ_bound_le_habEta`, as stated. -/
example {C T τ δ ε₀ εj S M K I E G G' : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hτ : τ ∈ Icc T (2 * T)) (hδ : 0 ≤ δ) (hε₀ : 0 ≤ ε₀) (hS : 0 ≤ S)
    (hM : 0 ≤ M) (hK : 0 ≤ K + 1) (hI : 0 ≤ I) (hG' : 0 ≤ G') (hGG : G' ≤ G)
    {I' E' : ℝ} (hI' : I' ≤ I) (hEE : E' ≤ E) :
    (δ * (Real.exp τ * ((1 + 6 * τ) * (M + C / Real.sqrt τ * (2 * (C * S))) +
            3 * (M + C * Real.sqrt τ * (2 * (C * S))))) ^ 2 +
        (I' + C * ε₀ * (2 * Real.sqrt ((1 + 4 * τ) * M ^ 2) * (2 * (C * S)) +
            (2 * (C * S)) ^ 2))) / (2 * τ) +
      G' * (2 * M * (C / Real.sqrt τ * (2 * (C * S)))) +
      C * εj * (2 * (C * S)) ^ 2 + (K + 1) * E' ≤ habEta C T δ ε₀ εj S M K I E G := by
  apply habJ_bound_le_habEta <;> assumption

/-- `habStep2Bound_of_goodFrames`, as stated. -/
example {P₁ P₂ : MagPot} {R₀ : ℝ} (hP₁ : MagCoeff P₁ R₀)
    (hP₂ : MagCoeff P₂ R₀) (hR : R₀ < 1)
    (hg0₁ : MemLp P₁.g0 3 μB) (hg₁ : ∀ j, MemLp (P₁.g j) 3 μB)
    (hg0₂ : MemLp P₂.g0 3 μB) (hg₂ : ∀ j, MemLp (P₂.g j) 3 μB)
    {θ : 𝓢(R3, ℂ)} {Rθ : ℝ} (hθ : ∀ x ∈ ball (0 : R3) 2, θ x = 1)
    (hθs : ∀ x, Rθ < ‖x‖ → θ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ι : Type} [Fintype ι] {T : ℝ}, 1 ≤ T →
      ∀ (Z : ι → ℝ → Rot → ℝ≥0∞), (∀ i, Measurable (Function.uncurry (Z i))) →
      ∀ (m L : ι → ℝ≥0∞), (∀ i, L i ≠ 0) → (∀ i, L i ≠ ⊤) →
      (∀ i, ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Z i τ U ∂rotRho ≤ ENNReal.ofReal T * m i) →
      ∀ {ρ β δ ε₀ εj ε S M K I E G : ℝ}, 0 ≤ δ → 0 ≤ ε₀ → 0 ≤ εj → 0 ≤ ε → 0 ≤ S → 0 ≤ M →
      0 ≤ K → 0 ≤ I → 0 ≤ G → MagDataErrLe P₁ P₂ δ → C * ε ≤ 1 / 2 →
      (∀ U, (eLpNorm (jDot U (potDiff P₁ P₂)) 3 μB).toReal ≤ G) →
      ∑ i, m i / L i ≤ ENNReal.ofReal β →
      (∀ τ ∈ Icc T (2 * T), ∀ r ∈ Ioc 0 ρ, ∀ U, (∀ i, Z i τ U ≤ L i) →
        HabGoodFrame hP₁ hP₂ θ τ U r ε₀ εj ε S M K I E) →
      HabStep2Bound (fun j => 𝓕 (potDiff P₁ P₂ j)) ρ (habEta C T δ ε₀ εj S M K I E G) β := by
  apply habStep2Bound_of_goodFrames <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D.habJ_bound_le_habEta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habJ_bound_le_habEta

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire3D.habStep2Bound_of_goodFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStep2Bound_of_goodFrames

