/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.W12ConjSolBox3D

/-!
# The complex exact pairing (RC1 rung 1c, part 3c-i)

Chen–Jiang–Liu–Tao, arXiv:2612.17170v3, proof of Proposition 2.7. The pairing
`(B₁ - B₂)(w₁, w₂) = 0` is used for complex solutions `w₁ = u₁ + i v₁`, `w₂ = u₂ + i v₂`. The
conjugated form `conjForm` of `W12MollifiedIdentity3D` is real bilinear on `H1Box3`, so its
complex bilinear extension is

  `B^ℂ(w₁, w₂) = B(u₁, u₂) - B(v₁, v₂) + i (B(u₁, v₂) + B(v₁, u₂))`.

* `conjFormC_eq_of_equalDtN`: equal weak DtN data and the four real parts solving their
  conjugated equations (`IsConjSol`) give `B₁^ℂ(w₁, w₂) = B₂^ℂ(w₁, w₂)`.

Part 3b (`isConjSol_of_opT_eq_opSrc`, with `ℓ = Re, Im`) supplies the four `IsConjSol`
hypotheses for the realised solutions.

## Status

PARTIAL (RC1 rung 1c, part 3c-i of 3c-i..v, `HANDOFF.md` of RC1).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.W12ComplexPairing3D

open MeasureTheory

open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.BoxCutoffMul3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.W12MollifiedIdentity3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

variable {L : ℝ}

/-- The complex bilinear extension of the conjugated form, on pairs (real part, imaginary part). -/
def conjFormC (A : AnisoMatR 3) {χ : R3 → ℝ} {M : ℝ} (hc : IsCut χ M)
    (w₁ w₂ : H1Box3 L × H1Box3 L) : ℂ :=
  ⟨conjForm A hc w₁.1 w₂.1 - conjForm A hc w₁.2 w₂.2,
    conjForm A hc w₁.1 w₂.2 + conjForm A hc w₁.2 w₂.1⟩

/-- **The complex exact pairing (2.3).** -/
theorem conjFormC_eq_of_equalDtN (hL : 0 < L) {c_min C_max : ℝ} (hc_min : 0 < c_min)
    {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {χ₁ χ₂ : R3 → ℝ} {M₁ M₂ : ℝ} (hc₁ : IsCut χ₁ M₁) (hc₂ : IsCut χ₂ M₂)
    (hb : VanishesBoxBdryR L (fun y => χ₁ y - χ₂ y))
    {w₁ w₂ : H1Box3 L × H1Box3 L}
    (h₁r : IsConjSol hL A₁ hc₁ w₁.1) (h₁i : IsConjSol hL A₁ hc₁ w₁.2)
    (h₂r : IsConjSol hL A₂ hc₂ w₂.1) (h₂i : IsConjSol hL A₂ hc₂ w₂.2) :
    conjFormC A₁ hc₁ w₁ w₂ = conjFormC A₂ hc₂ w₁ w₂ := by
  unfold conjFormC
  rw [conjForm_eq_of_equalDtN hL hc_min hdtn hc₁ hc₂ hb h₁r h₂r,
    conjForm_eq_of_equalDtN hL hc_min hdtn hc₁ hc₂ hb h₁i h₂i,
    conjForm_eq_of_equalDtN hL hc_min hdtn hc₁ hc₂ hb h₁r h₂i,
    conjForm_eq_of_equalDtN hL hc_min hdtn hc₁ hc₂ hb h₁i h₂r]

end MathlibExt.Analysis.Scattering.W12ComplexPairing3D
