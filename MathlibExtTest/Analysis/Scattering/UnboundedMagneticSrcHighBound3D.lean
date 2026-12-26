/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighBound3D

open MeasureTheory Set
open scoped SchwartzMap ENNReal FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (tri ampNorm)
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D (HabAqAmp)
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow lpBump kerW)

/-! Statement freeze for assembly rung A2-3c-4 (the `τ(A − A^low)` term, per block). -/

example (ψ : R3 → ℂ) (T : ℝ) (P : MagPot) (j : Fin 3) (x : R3) :
    habAlow ψ T P j x = (ψ x * lpLow (100 * T) (fun y => (P.A j y : ℂ)) x).re := rfl

example {ψ : 𝓢(R3, ℂ)} (hψc : HasCompactSupport (ψ : R3 → ℂ))
    (hψ1 : tsupport (ψ : R3 → ℂ) ⊆ Metric.closedBall 0 1) (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (hψr : ∀ x, conj (ψ x) = ψ x) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) {s : ℝ} (hs0 : -1 < s)
    (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) (P : MagPot), (∀ j, Integrable fun x => (P.A j x : ℂ)) →
      (∀ j, Measurable fun x => (P.A j x : ℂ)) → (∀ j x, (P.A j x : ℂ) = ψ x * P.A j x) →
      ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 → ∀ K : ℕ,
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ∑ j, ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) *
            (ENNReal.ofReal (100 * T)⁻¹ * slobNorm t fun x => (P.A j x : ℂ))) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ a : 𝓢(R3, ℂ), HabAqAmp 1 a →
          ∀ w : 𝓢(R3, ℂ),
            ‖∫ x, srcHighI τ (F.map (rotU U)) P (habAlow ψ T P) a w x‖ₑ ≤
              ∑ j, ENNReal.ofReal (4 * τ) *
                ((C * ENNReal.ofReal (τ ^ (-c)) *
                    (ENNReal.ofReal (100 * T)⁻¹ * slobNorm t fun x => (P.A j x : ℂ)) + η) *
                  ampNorm τ a * habX τ (F.map (rotU U)) (1 / 2) w ^ (1 / 2 : ℝ) +
                kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) *
                  ENNReal.ofReal (((2 : ℝ) ^ K * (100 * T)) ^ (-s)) *
                  slobD s (fun x => (P.A j x : ℂ)) ^ (1 / 3 : ℝ) * eLpNorm (⇑a) 6 volume *
                  ((ENNReal.ofReal τ)⁻¹ * habX τ (F.map (rotU U)) (1 / 2) w) ^ (1 / 2 : ℝ)) :=
  habSrcHigh_good hψc hψ1 hψb hψr ht0 ht1 hs0 hs1
