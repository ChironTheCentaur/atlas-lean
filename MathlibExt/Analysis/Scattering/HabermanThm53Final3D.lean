/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanPotentialAverage3D

/-!
# Haberman Theorem 5.3: assembly from the potential and multiplier halves (AH81, Q6)

`HabThm53 a₁ a₂` (Haberman (21)–(23) for the ratio sum) splits as
`habRatioSum = habPotRatioSum + habMulRatioSum` (`habRatioSum_eq`). The potential half (21) is
proved for `a_i ∈ L³` of bounded support (`habPotSum_dyadic`). The multiplier half (22)+(23) is
named here as `HabMulPart a₁ a₂`, in exactly the `C k + A k U` shape of `HabThm53`.

* `habThm53_of_mulPart`: bounded-support `L³` potentials and `HabMulPart` give `HabThm53`.
* `habermanGoodFrames_of_mulPart`: the same, through `habermanGoodFrames_of_thm53`, to
  `HabermanGoodFrames`, the frame hypothesis of the AH93 Calderón theorem.
* `haberman_w13_calderon_3D_of_mulPart_conditional`: the AH93 capstone with its hypothesis
  `HabermanGoodFrames` replaced by `MemLp a_i 3`, bounded support and `HabMulPart`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Analysis.Scattering.HabermanW13Calderon3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Haberman (22)+(23), the multiplier half of `HabThm53`** (named, not proved here): on each
dyadic block the four multiplier ratios are at most a constant part `C k → 0` plus a part
`A k U` with `∑ (k+1)⁻¹ ∫ A_k^p dρ < ∞`. -/
def HabMulPart (a₁ a₂ : R3 → R3) : Prop :=
  ∀ F : HabFrame, ∃ (C : ℕ → ℝ≥0∞) (A : ℕ → Rot → ℝ≥0∞) (p : ℝ), 0 < p ∧
    (∀ k, Measurable (A k)) ∧
    (∀ (k : ℕ) (τ : ℝ), τ ∈ Icc ((2 : ℝ) ^ k) (2 * 2 ^ k) → ∀ U,
      habMulRatioSum τ (F.map (rotU U)) a₁ a₂ ≤ C k + A k U) ∧
    Tendsto C atTop (𝓝 0) ∧
    ∑' k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ * ∫⁻ U, A k U ^ p ∂rotRho ≠ ⊤

/-- `HabMulPart` is not vacuous: it holds for `a₁ = a₂ = 0`. -/
theorem habMulPart_zero : HabMulPart 0 0 := by
  intro F
  refine ⟨fun _ => 0, fun _ _ => 0, 1, one_pos, fun _ => measurable_const,
    fun k τ _ U => le_of_eq ?_, tendsto_const_nhds, by simp⟩
  simp [habMulRatioSum, habMulRatio, habPotForm_zero]

/-- **Theorem 5.3 from its multiplier half.** -/
theorem habThm53_of_mulPart {a₁ a₂ : R3 → R3} (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hM : HabMulPart a₁ a₂) : HabThm53 a₁ a₂ := by
  intro F
  obtain ⟨P, hPm, -, hP, hPt⟩ := habPotSum_dyadic ha₁ ha₂ hR₁ hR₂ F
  obtain ⟨C, A, p, hp, hAm, hA, hC, hs⟩ := hM F
  refine ⟨P, C, A, p, hp, hPm, hAm, fun k τ hτ U => ?_, hPt, hC, hs⟩
  rw [habRatioSum_eq, add_assoc]
  exact add_le_add (hP k τ hτ U) (hA k τ hτ U)

/-- **`HabermanGoodFrames` from the multiplier half**, for `L³` potentials of bounded support. -/
theorem habermanGoodFrames_of_mulPart {a₁ a₂ : R3 → R3} (ha₁ : MemLp a₁ 3) (ha₂ : MemLp a₂ 3)
    {R : ℝ} (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hM : HabMulPart a₁ a₂) : HabermanGoodFrames a₁ a₂ :=
  habermanGoodFrames_of_thm53 (habThm53_of_mulPart ha₁ ha₂ hR₁ hR₂ hM)

/-- **AH93 capstone, `HabermanGoodFrames` reduced to `HabMulPart` (CONDITIONAL).** As
`haberman_w13_calderon_3D_of_weakGrad_conditional`, with the frame hypothesis replaced by
`a_i ∈ L³`, `a_i = 0` outside a ball, and the multiplier half `HabMulPart` of Theorem 5.3. -/
theorem haberman_w13_calderon_3D_of_mulPart_conditional {EqualData : Prop} (hdata : EqualData)
    {γ₁ γ₂ f₁ f₂ : R3 → ℝ} {a₁ a₂ : R3 → R3} {G h : R3 → ℝ}
    (hγ₁ : ∀ x, γ₁ x = Real.exp (2 * f₁ x)) (hγ₂ : ∀ x, γ₂ x = Real.exp (2 * f₂ x))
    (hf₁ : Integrable f₁) (hf₂ : Integrable f₂)
    (hw₁ : WeakGradZeroR3.HasWeakGrad f₁ a₁) (hw₂ : WeakGradZeroR3.HasWeakGrad f₂ a₂)
    (ha₁ : Integrable a₁) (ha₁' : Integrable fun x => ‖a₁ x‖ ^ 2)
    (ha₂ : Integrable a₂) (ha₂' : Integrable fun x => ‖a₂ x‖ ^ 2)
    (ha₁3 : MemLp a₁ 3) (ha₂3 : MemLp a₂ 3) {R : ℝ}
    (hR₁ : ∀ x, R < ‖x‖ → a₁ x = 0) (hR₂ : ∀ x, R < ‖x‖ → a₂ x = 0)
    (hGpos : ∀ x, 0 < G x)
    (hi₁ : Integrable fun x => ‖a₁ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₁ x))
    (hi₂ : Integrable fun x => ‖a₂ x‖ ^ 2 * (G x * h x) -
      inner ℝ (G x • (h x • (a₁ x + a₂ x) + (a₁ x - a₂ x))) (a₂ x))
    (hMul : HabMulPart a₁ a₂) (hM : EqualData → HabermanCGOModel a₁ a₂)
    (hB : HabermanAlessandriniBridge a₁ a₂ G h) :
    γ₁ =ᵐ[volume] γ₂ :=
  haberman_w13_calderon_3D_of_weakGrad_conditional hdata hγ₁ hγ₂ hf₁ hf₂ hw₁ hw₂
    ha₁ ha₁' ha₂ ha₂' hGpos hi₁ hi₂ (habermanGoodFrames_of_mulPart ha₁3 ha₂3 hR₁ hR₂ hMul) hM hB

end MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
