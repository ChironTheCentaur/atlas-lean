/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanMulPart3D
public import MathlibExt.Analysis.Scattering.HabermanGradPart3D

/-!
# Haberman Theorem 5.3 for `L³` potentials of bounded support (AH81, Q6)

`habGradPart` (Lemma 4.2 + Lemma 5.1, summed over dyadic blocks) discharges `HabGradPart`, so:

* `habermanGoodFrames_of_memLp_three`: for measurable `a₁, a₂ ∈ L³(ℝ³; ℝ³)` vanishing outside a
  ball, `HabermanGoodFrames a₁ a₂` holds, i.e. Haberman's Theorem 5.3 in the form used by the
  AH93 Calderón argument (`HabermanW13Calderon3D`).
* `haberman_w13_calderon_3D_of_memLp_three_conditional`: the AH93 capstone with the
  `HabermanGoodFrames` hypothesis replaced by those inputs. The hypotheses left are the
  Fourier-side CGO model and the Alessandrini bridge (`HabermanCGOModel`,
  `HabermanAlessandriniBridge`).
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The gradient term of Haberman (22), proved (with `β = 1/2 < 17/24`). -/
theorem habGradPart_holds : HabGradPart :=
  habGradPart (β := 1 / 2) (by norm_num) (by norm_num)

/-- **Haberman's Theorem 5.3** (AH81): `HabermanGoodFrames` for measurable `L³` potentials that
vanish outside a ball. -/
theorem habermanGoodFrames_of_memLp_three {a₁ a₂ : R3 → R3} (hm₁ : Measurable a₁)
    (hm₂ : Measurable a₂) (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0) :
    HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_gradPart habGradPart_holds hm₁ hm₂ ha₁ ha₂ hR₁ hR₂

/-- **AH93 capstone with Theorem 5.3 discharged (CONDITIONAL on the CGO model and the
Alessandrini bridge only).** As `haberman_w13_calderon_3D_of_weakGrad_conditional`, with
`HabermanGoodFrames` replaced by: `a_i` measurable, in `L³`, and zero outside a ball. -/
theorem haberman_w13_calderon_3D_of_memLp_three_conditional {EqualData : Prop}
    (hdata : EqualData) {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (hm₁ : Measurable a₁) (hm₂ : Measurable a₂)
    (ha₁3 : MemLp a₁ 3) (ha₂3 : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hM : EqualData → HabermanCGOModel a₁ a₂) (hB : HabermanAlessandriniBridge a₁ a₂ G h) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_weakGrad_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂
    (habermanGoodFrames_of_memLp_three hm₁ hm₂ ha₁3 ha₂3 hR₁ hR₂) hM hB

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
