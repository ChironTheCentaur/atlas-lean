/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelToBox3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# The cut weight against the frozen weight (tensor rigidity, K2B-3, NormalFreezeOwn)

The true normal operator uses the cut own-bend weight `W′ = W · ζ(x λ² / (4κ))`
(`KernelToBox3D.ownBendWeightCut`); the frozen kernel `frozenNormalKernel` uses the uncut
Gaussian `W = chiMoment / (2κ) · e^{-F λ² / (2κ)}`. Where `ζ < 1` the launch is steep
(`x λ² > 2κ`), so half the Gaussian is already below `e^{-F/(2x)}`: the cut costs at most
`chiMoment / (2κ) · e^{-F/(2x)} · e^{-F λ²/(4κ)}` per launch, relative to the frozen constant
`chiMoment / (2κ)`, and keeps half the Gaussian for the decay in `Δ₀`
(END_THEOREM_PLAN 00:15Z: "remainder ≤ C e^{-F/x_j}, named inside NormalFreezeOwn").
`W′` is differentiable in the base point when the bend `κ_z` and the boundary distance `x(z)` are.

## Main results

* `abs_ownBendWeight_sub_cut_le`: `|W - W′| ≤ chiMoment / (2κ) · e^{-F/(2x)} · e^{-F μ²/(4κ)}` for
  `0 ≤ ζ ≤ 1`.
* `ownBendWeight_le`: `W ≤ chiMoment / (2κ)`.
* `differentiableAt_ownBendWeightCut`: `z ↦ W′(x(z), κ(z), μ)` is differentiable at `z`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D

open Real Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (ownBendWeight ownBendWeightCut
  ownBendWeightCut_eq_of_shallow launchMoment)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (chiMoment hasDerivAt_chiMoment)

theorem launchMoment_eq_chiMoment (F S : ℝ) (χ : ℝ → ℝ) (κ : ℝ) :
    launchMoment F S χ κ = chiMoment F S χ κ := rfl

theorem chiMoment_nonneg {F S : ℝ} (hS : 0 ≤ S) (χ : ℝ → ℝ) (κ : ℝ) : 0 ≤ chiMoment F S χ κ :=
  intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity

/-- The Gaussian weight is at most its frozen constant `chiMoment / (2κ)`. -/
theorem ownBendWeight_le {F S : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S) (χ : ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (μ : ℝ) : ownBendWeight F S χ κ μ ≤ chiMoment F S χ κ / (2 * κ) := by
  have hc : 0 ≤ chiMoment F S χ κ / (2 * κ) := div_nonneg (chiMoment_nonneg hS χ κ) (by linarith)
  have he : Real.exp (-F * μ ^ 2 / (2 * κ)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 ≤ F * μ ^ 2 / (2 * κ) := by positivity
    rw [neg_mul, neg_div]; linarith
  calc ownBendWeight F S χ κ μ = chiMoment F S χ κ / (2 * κ) * Real.exp (-F * μ ^ 2 / (2 * κ)) :=
        rfl
    _ ≤ chiMoment F S χ κ / (2 * κ) * 1 := by gcongr
    _ = _ := mul_one _

/-- **The cut remainder (NormalFreezeOwn).** For a cut `0 ≤ ζ ≤ 1` with `ζ = 1` on `[0, 1/2]`,
`|W - W′| ≤ chiMoment / (2κ) · e^{-F/(2x)} · e^{-F μ² / (4κ)}` at every launch, `x > 0`, `F ≥ 0`:
the boundary factor `e^{-F/(2x)}` and half the Gaussian, so the remainder kernel keeps its decay
in `Δ₀` (review of #1737, C3). -/
theorem abs_ownBendWeight_sub_cut_le {F S : ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S) (χ : ℝ → ℝ)
    {ζ : ℝ → ℝ} (hζ1 : ∀ t, 0 ≤ t → t ≤ 1 / 2 → ζ t = 1) (hζ0 : ∀ t, 0 ≤ ζ t)
    (hζle : ∀ t, ζ t ≤ 1) {x κ : ℝ} (hx : 0 < x) (hκ : 0 < κ) (μ : ℝ) :
    |ownBendWeight F S χ κ μ - ownBendWeightCut F S χ ζ x κ μ| ≤
      chiMoment F S χ κ / (2 * κ) * Real.exp (-F / (2 * x)) *
        Real.exp (-F * μ ^ 2 / (4 * κ)) := by
  have hc : 0 ≤ chiMoment F S χ κ / (2 * κ) := div_nonneg (chiMoment_nonneg hS χ κ) (by linarith)
  rcases le_or_gt (x * μ ^ 2) (2 * κ) with hsh | hst
  · rw [ownBendWeightCut_eq_of_shallow hζ1 hx.le hκ hsh, sub_self, abs_zero]
    positivity
  · -- steep launch: half the Gaussian is below `e^{-F/(2x)}`
    have hdiff : ownBendWeight F S χ κ μ - ownBendWeightCut F S χ ζ x κ μ =
        ownBendWeight F S χ κ μ * (1 - ζ (x * μ ^ 2 / (4 * κ))) := by
      simp only [ownBendWeightCut]; ring
    have hz : 0 ≤ 1 - ζ (x * μ ^ 2 / (4 * κ)) := by linarith [hζle (x * μ ^ 2 / (4 * κ))]
    have hz1 : 1 - ζ (x * μ ^ 2 / (4 * κ)) ≤ 1 := by linarith [hζ0 (x * μ ^ 2 / (4 * κ))]
    have hexp : Real.exp (-F * μ ^ 2 / (2 * κ)) ≤
        Real.exp (-F / (2 * x)) * Real.exp (-F * μ ^ 2 / (4 * κ)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have h1 : 1 / (2 * x) ≤ μ ^ 2 / (4 * κ) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have h2 : F * (1 / (2 * x)) ≤ F * (μ ^ 2 / (4 * κ)) := mul_le_mul_of_nonneg_left h1 hF
      have e1 : -F * μ ^ 2 / (2 * κ) = -(F * (μ ^ 2 / (4 * κ))) - F * (μ ^ 2 / (4 * κ)) := by
        field_simp; ring
      have e2 : -F / (2 * x) + -F * μ ^ 2 / (4 * κ) =
          -(F * (1 / (2 * x))) - F * (μ ^ 2 / (4 * κ)) := by ring
      rw [e1, e2]; linarith
    have hW0 : 0 ≤ ownBendWeight F S χ κ μ := by
      unfold ownBendWeight; rw [launchMoment_eq_chiMoment]; positivity
    rw [hdiff, abs_of_nonneg (mul_nonneg hW0 hz)]
    calc ownBendWeight F S χ κ μ * (1 - ζ (x * μ ^ 2 / (4 * κ)))
        ≤ ownBendWeight F S χ κ μ * 1 := by gcongr
      _ = chiMoment F S χ κ / (2 * κ) * Real.exp (-F * μ ^ 2 / (2 * κ)) := by
        rw [mul_one]; rfl
      _ ≤ chiMoment F S χ κ / (2 * κ) *
          (Real.exp (-F / (2 * x)) * Real.exp (-F * μ ^ 2 / (4 * κ))) := by gcongr
      _ = _ := by ring

/-- **`W′` is differentiable in the base point** when `x(z)` and `κ(z) > 0` are and `ζ` is
(`F, S > 0`, `χ` continuous): the `∂_z W′` that the kernel-derivative bounds need. -/
theorem differentiableAt_ownBendWeightCut {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F S : ℝ} (hF : 0 < F) (hS : 0 < S) {χ ζ : ℝ → ℝ} (hχ : Continuous χ)
    (hζ : Differentiable ℝ ζ) {xf κf : E → ℝ} {z : E} (hx : DifferentiableAt ℝ xf z)
    (hκ : DifferentiableAt ℝ κf z) (hκpos : 0 < κf z) (μ : ℝ) :
    DifferentiableAt ℝ (fun z => ownBendWeightCut F S χ ζ (xf z) (κf z) μ) z := by
  have hM : DifferentiableAt ℝ (fun z => launchMoment F S χ (κf z)) z :=
    (hasDerivAt_chiMoment hF hS hκpos hχ).differentiableAt.comp z hκ
  have h2 : 2 * κf z ≠ 0 := by positivity
  have h4 : 4 * κf z ≠ 0 := by positivity
  have hA : DifferentiableAt ℝ (fun z => launchMoment F S χ (κf z) / (2 * κf z)) z :=
    (hM.mul ((hκ.const_mul 2).inv h2)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp only [Pi.mul_apply, Pi.inv_apply]; ring)
  have hB : DifferentiableAt ℝ (fun z => Real.exp (-F * μ ^ 2 / (2 * κf z))) z :=
    ((((hκ.const_mul 2).inv h2).const_mul (-F * μ ^ 2)).exp).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by congr 1)
  have hC : DifferentiableAt ℝ (fun z => ζ (xf z * μ ^ 2 / (4 * κf z))) z :=
    (hζ _).comp z (((hx.mul_const (μ ^ 2)).mul ((hκ.const_mul 4).inv h4)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by simp only [Pi.mul_apply, Pi.inv_apply]; ring))
  exact (hA.mul hB).mul hC

end MathlibExt.Analysis.Scattering.LaunchWeightFreeze3D
