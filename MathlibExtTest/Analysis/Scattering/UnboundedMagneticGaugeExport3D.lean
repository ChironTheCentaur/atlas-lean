/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeExport3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal ContDiff FourierTransform

/-! Statement freeze for MS8-G6c (`habGauge_spec`, the gauge step from Haberman's class). -/

example (P₁ P₂ : MagPot) (S : Finset ℤ) :
    habGaugeP P₁ P₂ S = habGauge P₂.clean S (fun j x => P₁.clean.A j x - P₂.clean.A j x) := rfl

example (P : MagPot) : P.clean.g0 = P.g0 ∧ P.clean.g = P.g := ⟨rfl, rfl⟩

example {ε₀ s t M : ℝ} {P : MagPot} (h : HabMagClass ε₀ s t M P) (j : Fin 3) :
    P.clean.A j =ᵐ[volume] P.A j :=
  h.clean_ae j

example : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {ε₀ s t M δ : ℝ} {P₁ P₂ : MagPot}, HabMagClass ε₀ s t M P₁ →
    HabMagClass ε₀ s t M P₂ → MagDataErrLe P₁ P₂ δ → ∀ η : ℝ≥0∞, 0 < η → ∃ S : Finset ℤ,
      MagDataErrLe P₁.clean (habGaugeP P₁ P₂ S) δ ∧
      curlHm1Sq (fun j x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) =
        curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) ∧
      ∫⁻ x, ∑ j, ‖((P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x : ℝ) : ℂ)‖ₑ ^ 2 ≤
        C * (2 * curlHm1Sq (fun j x => P₁.A j x - P₂.A j x) + η) ∧
      (∀ j, Measurable ((habGaugeP P₁ P₂ S).A j)) ∧
      (∀ j x, 4 / 5 < ‖x‖ → (habGaugeP P₁ P₂ S).A j x = 0) :=
  habGauge_spec

example {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (S : Finset ℤ) (j : Fin 3) :
    Integrable (fun x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) ∧
      Measurable (fun x => P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x) ∧
      ∀ x, 4 / 5 < ‖x‖ → P₁.clean.A j x - (habGaugeP P₁ P₂ S).A j x = 0 :=
  habGaugeP_ms7 h₁ h₂ S j

example {ε₀ s t M : ℝ} {P : MagPot} (h : HabMagClass ε₀ s t M P) (σ : ℝ) (j : Fin 3) :
    slobNorm σ (fun x => (P.clean.A j x : ℂ)) = slobNorm σ (fun x => (P.A j x : ℂ)) :=
  h.slobNorm_clean σ j
