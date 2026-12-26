/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighSum3D

open MeasureTheory Set
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri dataNorm ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqAmp)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)

/-! Statement freeze for assembly rung A2-3c-3a (the high part as one Lemma aq pairing). -/

example (N : ℝ) (k : ℕ) : dyc N k = (2 : ℝ) ^ (k + 1) * N := rfl

example {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (K : ℕ) (x : R3) :
    lpLow ((2 : ℝ) ^ K * N) A x =
      lpLow N A x + ∑ k ∈ Finset.range K, mcut lpPhiS ((2 : ℝ) ^ (k + 1) * N) A x :=
  lpLow_eq_add_sum hN hA K x

example {ψ : 𝓢(R3, ℂ)} (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ1 : tsupport (ψ : R3 → ℂ) ⊆ Metric.closedBall 0 1) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {N : ℝ}, 0 < N → ∀ (K : ℕ) {A : R3 → ℂ}, Integrable A → Measurable A →
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) *
            (ENNReal.ofReal N⁻¹ * slobNorm t A)) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ b : R3 → ℂ, HabAqAmp 1 b →
          ∀ v : 𝓢(R3, ℂ),
            ‖tri (fun x => ψ x * (lpLow ((2 : ℝ) ^ K * N) A x - lpLow N A x)) b v‖ₑ ≤
              (C * ENNReal.ofReal (τ ^ (-c)) * (ENNReal.ofReal N⁻¹ * slobNorm t A) + η) *
                ampNorm τ b * habX τ (F.map (rotU U)) (1 / 2) v ^ (1 / 2 : ℝ) :=
  habAqGood_high hψc hψ1 ht0 ht1
