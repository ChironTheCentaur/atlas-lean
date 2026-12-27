/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformASharp3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSectorPair3D

/-!
# Unbounded magnetic stability, Lemma U1(i) with no named inputs

`habU1i_uncond`: both interfaces of `habU1i` are now proved, the shell gain by MS1c
(`habShellGain_of_lt_third`) and the sector bound by the cube route (`habSectorPair`).
-/

@[expose] public noncomputable section

open MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Lemma U1(i) on every frame, unconditional**: for `1/4 < a < 1/3`, `τ ≥ 8` and `A = 𝓕⁻ H`
with frequencies `≤ 2λ`,
`τ |∫ A · Q_l u · conj (Q_l v)| ≤ C (λ^{1-2a} + λ^{1/3}) ‖A‖₃ ‖u‖_{X^{1/2}} ‖v‖_{X^{1/2}}`. -/
theorem habU1i_uncond {a τ lam : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (hτ8 : 8 ≤ τ)
    (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H)
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) (hA3 : eLpNorm (𝓕⁻ H) 3 volume ≠ ⊤)
    (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      ENNReal.ofReal (u1Const a (10 ^ 5 / (2 - 6 * a)) sectorConst *
          (lam ^ (1 - 2 * a) + lam ^ (1 / 3 : ℝ))) *
        eLpNorm (𝓕⁻ H) 3 volume * habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  habU1i_of_sector ha14 ha3 habSectorPair sectorConst_nonneg hτ8 hlam F hH hHs hA3 u v

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
