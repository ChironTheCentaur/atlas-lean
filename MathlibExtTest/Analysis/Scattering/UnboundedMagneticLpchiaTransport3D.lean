/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaTransport3D

open MeasureTheory
open scoped ENNReal ContDiff FourierTransform ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

/-! Statement freeze for rung A2-3d-2c (transport equation of the amplitude, Lemma lpchia). -/

example (F : HabFrame) (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (x : EuclideanSpace ℝ (Fin 3)) :
    dbarEc F φ x = ∑ j, conj (dbarC F j) * pd j φ x := rfl

example (U : Rot) (j : Fin 3) : conj (dbarC (rotHabFrame U) j) = rotFrameZ U j :=
  conj_dbarC_rotHabFrame U j

example (r : ℝ) (U : Rot) {g : EuclideanSpace ℝ (Fin 3) → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g)
    (hgc : HasCompactSupport g) (x : EuclideanSpace ℝ (Fin 3)) :
    dbarEc (rotHabFrame U)
        (fun y => jKer r U y * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g y)) x =
      -Complex.I * g x *
        (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) g x)) :=
  dbarEc_amp_transport r U hg hgc x

example (F : HabFrame) {χ u g : EuclideanSpace ℝ (Fin 3) → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hu : ContDiff ℝ ∞ u) (hg : Differentiable ℝ g)
    (ht : ∀ x, dbarEc F u x = -Complex.I * g x * u x) (l : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    pd l (dbarEc F (fun y => χ y * u y)) x =
      pd l (fun y => dbarEc F χ y * u y) x - Complex.I * (pd l g x * (χ x * u x)) -
        Complex.I * (g x * pd l (fun y => χ y * u y) x) :=
  pd_dbarEc_mul_transport F hχ hu hg ht l x

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) {φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    {T₁ T₂ T₃ : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℂ}
    (h₁ : ∀ l, Integrable (T₁ l)) (h₂ : ∀ l, Integrable (T₂ l)) (h₃ : ∀ l, Integrable (T₃ l))
    (hT : ∀ l x, pd l (dbarEc F φ) x = T₁ l x + T₂ l x + T₃ l x) :
    habXHat τ F (-(1 / 2)) (𝓕 (lapE φ)) ≤
      84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 φ ξ‖ₑ ^ 2) +
        192 * (∑ l, ∫⁻ ξ, ‖𝓕 (T₁ l) ξ‖ₑ ^ 2) +
          48 * ∑' q : ℕ × ℕ, ((2 : ℝ≥0∞) ^ (q.1 + q.2))⁻¹ *
            ∑ l, ((∫⁻ ξ in boxSet F q, ‖𝓕 (T₂ l) ξ‖ₑ ^ 2) +
              ∫⁻ ξ in boxSet F q, ‖𝓕 (T₃ l) ξ‖ₑ ^ 2) :=
  habXHat_lapE_le_three_c hτ F hφ hc h₁ h₂ h₃ hT
