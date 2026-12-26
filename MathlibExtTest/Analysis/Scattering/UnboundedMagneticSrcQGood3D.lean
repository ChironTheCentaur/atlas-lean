/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Set
open scoped ENNReal ComplexConjugate SchwartzMap
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanLocalizedSmall3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticGoodSet3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D

/-! Statement freeze and axiom audit for UnboundedMagneticSrcQGood3D. -/

/-- `qPair_congr_test_ball`, as stated. -/
example {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (b : R3 → ℂ) {θ : 𝓢(R3, ℂ)}
    {r R : ℝ} (hrR : r < R) (hθ : ∀ x ∈ Metric.ball (0 : R3) R, θ x = 1)
    (hg0 : ∀ x, r < ‖x‖ → g0 x = 0) (hg : ∀ j x, r < ‖x‖ → g j x = 0) (w : 𝓢(R3, ℂ)) :
    qPair g0 g b (schwartzMul θ w) = qPair g0 g b w := by
  apply qPair_congr_test_ball <;> assumption

/-- `habSrcQ_good`, as stated. -/
example {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {P : MagPot}, MagIntCoeff P → ∀ {ρ : ℝ}, ρ ≤ 1 →
      HabAqData ρ P.g0 P.g → ∀ {r R : ℝ}, r < R → (∀ x, r < ‖x‖ → P.g0 x = 0) →
      (∀ j x, r < ‖x‖ → P.g j x = 0) → ∀ {θ : 𝓢(R3, ℂ)},
      (∀ x ∈ Metric.ball (0 : R3) R, θ x = 1) → ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) * dataNorm t P.g0 P.g) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ (a : 𝓢(R3, ℂ)) (b : R3 → ℂ),
          HabAqAmp ρ b → (∀ x ∈ Metric.ball (0 : R3) R, a x = b x) → ∀ w : 𝓢(R3, ℂ),
          ‖srcQ P a (schwartzMul θ w)‖ₑ ≤
            (C * ENNReal.ofReal (τ ^ (-c)) * dataNorm t P.g0 P.g + η) * ampNorm τ b *
              habX τ (F.map (rotU U)) (1 / 2) w ^ (1 / 2 : ℝ) := by
  apply habSrcQ_good <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D.qPair_congr_test_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms qPair_congr_test_ball

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSrcQGood3D.habSrcQ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habSrcQ_good

