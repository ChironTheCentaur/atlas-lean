/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
public import MathlibExt.Analysis.Scattering.HabermanLemma33Log3D

/-!
# Unbounded magnetic stability, rung MS2 + MS1c: Lemma U1(i) with the shell gain discharged

MS1c (`habShellGain_body_of_lt_third`) proves the band Strichartz gain for every `a ∈ (1/6, 1/3)`.
With it, Lemma U1(i) on every frame (`habU1i`) depends only on the sector interface
`HabSectorPair`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **MS1c instance of the interface**: `HabShellGain a (10⁵/(2 - 6a))` for `1/6 < a < 1/3`. -/
theorem habShellGain_of_lt_third {a : ℝ} (ha₁ : 1 / 6 < a) (ha₂ : a < 1 / 3) :
    HabShellGain a (10 ^ 5 / (2 - 6 * a)) :=
  habShellGain_body_of_lt_third ha₁ ha₂

/-- **Lemma U1(i) on every frame, with the shell gain proved**: for `1/4 < a < 1/3`, `τ ≥ 8` and
`A = 𝓕⁻ H` with frequencies `≤ 2λ`, conditional only on `HabSectorPair`,
`τ |∫ A · Q_l u · conj (Q_l v)| ≤ C (λ^{1-2a} + λ^{1/3}) ‖A‖₃ ‖u‖_{X^{1/2}} ‖v‖_{X^{1/2}}`. -/
theorem habU1i_of_sector {a Cs τ lam : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ) (hlam : 0 < lam) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    (hA3 : eLpNorm (𝓕⁻ H) 3 volume ≠ ⊤) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      ENNReal.ofReal (u1Const a (10 ^ 5 / (2 - 6 * a)) Cs *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) *
        eLpNorm (𝓕⁻ H) 3 volume * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  habU1i (habShellGain_of_lt_third (by linarith) ha3) ha14 (by linarith)
    (div_nonneg (by norm_num) (by linarith)) hs hCs hτ8 hlam F hH hHs hA3 u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
