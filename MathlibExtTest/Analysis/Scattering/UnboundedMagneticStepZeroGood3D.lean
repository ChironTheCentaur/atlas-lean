/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D

open MeasureTheory
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D

/-! Statement freeze and axiom audit for MS6c-2a step 1c: `HabStepZeroSmall` from U1 + U2. -/

/-- The discharge, as stated: no named input left, the `zDer` term at the same frame `F`. -/
example {a s t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (h1 : 1 - 2 * a < s) (h2 : 1 / 3 < s) (hs1 : s ≤ 1) (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ CA : ℝ≥0∞, CA ≠ ⊤ ∧ ∃ CQ : ℝ≥0∞, CQ ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {P₁ P₂ : MagPot}, MagIntCoeff P₁ → MagIntCoeff P₂ →
      (∀ j, slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) ≠ ⊤) →
      slobNorm t (stepZeroD0 P₁ P₂) ≠ ⊤ →
      (∀ j, slobNorm t (fun x => P₁.g j x - P₂.g j x) ≠ ⊤) → ∀ F : HabFrame,
      HabStepZeroSmall τ F P₁ P₂
        ((2 * ∑ j, CA * slobNorm s (fun x => (P₁.A j x : ℂ) - P₂.A j x) +
          (CQ * ENNReal.ofReal (τ ^ (-avgRate t)) *
            (slobNorm t (stepZeroD0 P₁ P₂) + ∑ j, slobNorm t (fun x => P₁.g j x - P₂.g j x)) +
          ENNReal.ofReal τ⁻¹ *
            ∑ j, zDer (avgA t) τ J0 K (habE j) (fun x => P₁.g j x - P₂.g j x) F)) ^ 2) :=
  habStepZeroSmall_of_lemmas ha14 ha3 h1 h2 hs1 ht0 ht1

/-- `u2Pair` is U2's `qPair`: the U2 hypothesis is U2's conclusion. -/
example (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (u v : 𝓢(R3, ℂ)) :
    u2Pair g0 g u v = qPair g0 g u v := rfl

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D.habStepZeroSmall_of_lemmas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habStepZeroSmall_of_lemmas
