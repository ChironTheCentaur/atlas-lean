/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D

open MeasureTheory
open scoped SchwartzMap ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D (dataNorm)

/-! Statement freeze for assembly rung A2-3c-2 (size of the divergence data of a dyadic piece). -/

example (j : Fin 3) : hKerL1 j = ∫⁻ y, ‖𝓕⁻ (lpSym j : R3 → ℂ) y‖ₑ := rfl

example {f g : R3 → ℂ} (hf : Measurable f) (hg : Measurable g) (σ : ℝ) :
    slobNorm σ (fun a => f a + g a) ≤ slobNorm σ f + slobNorm σ g :=
  slobNorm_add_le' hf hg σ

example {c : ℝ} (hc : 0 < c) {A : R3 → ℂ} (hA : Integrable A) (hAm : Measurable A)
    (j : Fin 3) (σ : ℝ) :
    slobNorm σ (hPiece c A j) ≤ ENNReal.ofReal c⁻¹ * hKerL1 j * slobNorm σ A :=
  slobNorm_hPiece_le hc hA hAm j σ

example {ψ : 𝓢(R3, ℂ)} (hψ : HasCompactSupport (ψ : R3 → ℂ)) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {c : ℝ}, 0 < c → ∀ {A : R3 → ℂ}, Integrable A → Measurable A →
      dataNorm σ (fun x => -∑ j, pd j ψ x * hPiece c A j x) (fun j x => ψ x * hPiece c A j x) ≤
        C * ENNReal.ofReal c⁻¹ * slobNorm σ A :=
  dataNorm_piece_le hψ hσ0 hσ1
