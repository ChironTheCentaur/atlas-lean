/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D

/-!
# The A1 smoothing error at any `A`-support radius `R < 1`

`enorm_jDot_sub_gs_leR`, `lintegral_jDot_sub_gs_leR`, `lintegral_jDot_sub_gs_re_leR`: the smoothing
error lemmas of `UnboundedMagneticSmoothErr3D` / `UnboundedMagneticA1Wire2_3D` with `A = 0` off the
`R`-ball and `ψ = 1` on it, for any `R < 1` (the originals are the case `R = 1/2`, unchanged). The
constants do not depend on `R`. Used by the q step, whose gauged pair is supported in the `4/5`-ball.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D

open MeasureTheory Set Metric
open scoped ENNReal SchwartzMap FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticTauChoice3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStepZeroGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJForm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilin3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticBilinGood3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Wire2_3D

/-- **The smoothing error**, pointwise: off the unit ball it vanishes, on it it is at most
`2 Σⱼ |eⱼ|`, `eⱼ = (A₁ⱼ − L₁ⱼ) − (A₂ⱼ − L₂ⱼ)`. -/
theorem enorm_jDot_sub_gs_leR {R : ℝ} (hR : R < 1) (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, R < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, R < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ R → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) (x : R3) :
    ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      (closedBall (0 : R3) 1).indicator
        (fun y => 2 * ∑ j, ‖(A₁ j y - L₁ j y) - (A₂ j y - L₂ j y)‖ₑ) x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [Set.indicator_of_mem (by simpa using hx)]
    have hA : jDot U H x = ψ x * ∑ j, rotFrameZ U j * (A₁ j x - A₂ j x) := by
      simp only [jDot, hH]
      rcases le_or_gt ‖x‖ R with hx2 | hx2
      · rw [hψ1 x hx2, one_mul]
      · simp [h₁ _ x hx2, h₂ _ x hx2]
    rw [show jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x) =
        ψ x * ∑ j, rotFrameZ U j * ((A₁ j x - L₁ j x) - (A₂ j x - L₂ j x)) by
      rw [hA]; simp only [Fin.sum_univ_three]; ring, eNorm_mul]
    calc ‖ψ x‖ₑ * ‖∑ j, rotFrameZ U j * ((A₁ j x - L₁ j x) - (A₂ j x - L₂ j x))‖ₑ
        ≤ 1 * ∑ j, ‖rotFrameZ U j * ((A₁ j x - L₁ j x) - (A₂ j x - L₂ j x))‖ₑ := by
          gcongr
          · rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hψb x)
          · exact eNorm_sum_le _ _
      _ ≤ 2 * ∑ j, ‖(A₁ j x - L₁ j x) - (A₂ j x - L₂ j x)‖ₑ := by
          rw [one_mul, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          rw [eNorm_mul]; gcongr
          rw [← ofReal_norm, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
          exact ENNReal.ofReal_le_ofReal (norm_rotFrameZ_le U j)
  · have hx2 : R < ‖x‖ := by linarith
    simp [jDot, hH, h₁ _ x hx2, h₂ _ x hx2, hψ0 x hx]

/-- **The smoothing error of the `J` bound.** -/
theorem lintegral_jDot_sub_gs_leR {R : ℝ} (hR : R < 1) (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, R < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, R < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ R → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (hm₁ : ∀ j, AEStronglyMeasurable (fun x => A₁ j x - L₁ j x) volume)
    (hm₂ : ∀ j, AEStronglyMeasurable (fun x => A₂ j x - L₂ j x) volume) :
    ∫⁻ x, ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (eLpNorm (fun x => A₁ j x - L₁ j x) 3 volume +
          eLpNorm (fun x => A₂ j x - L₂ j x) 3 volume) := by
  refine (lintegral_mono fun x => enorm_jDot_sub_gs_leR hR U hH h₁ h₂ hψ1 hψ0 hψb x).trans ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ (by norm_num),
    lintegral_finsetSum' (f := fun j x => ‖(A₁ j x - L₁ j x) - (A₂ j x - L₂ j x)‖ₑ) _
      fun j _ => ((hm₁ j).sub (hm₂ j)).eNorm.restrict,
    mul_assoc]
  gcongr 2 * ?_
  rw [Finset.mul_sum]
  gcongr with j
  exact lintegral_ball_enorm_sub_le (f := fun x => A₁ j x - L₁ j x)
    (g := fun x => A₂ j x - L₂ j x) (hm₁ j) (hm₂ j)

/-- **The smoothing error with real low parts** (A2's `Alow = Re(ψ · lpLow N A)`, `ψ` real):
`∫ |jDot U H − ψ Σⱼ zⱼ (Re lpLow N A₁ⱼ − Re lpLow N A₂ⱼ)|` has the same `N^{-s}` bound as with the
complex low parts. -/
theorem lintegral_jDot_sub_gs_re_leR {R : ℝ} (hR : R < 1) (U : Rot)
   {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) {A₁ A₂ : Fin 3 → R3 → ℝ} {H : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = (A₁ j x : ℂ) - A₂ j x)
    (hA₁ : ∀ j, Integrable fun x => (A₁ j x : ℂ)) (hA₂ : ∀ j, Integrable fun x => (A₂ j x : ℂ))
    (h₁ : ∀ j x, R < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, R < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ R → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∫⁻ x, ‖jDot U H x -
        (ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₁ j y : ℂ)) x).re : ℂ) -
          ψ x * ∑ j, rotFrameZ U j * ((lpLow N (fun y => (A₂ j y : ℂ)) x).re : ℂ))‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
          (slobD s (fun x => (A₁ j x : ℂ)) ^ (1 / 3 : ℝ) +
            slobD s (fun x => (A₂ j x : ℂ)) ^ (1 / 3 : ℝ))) := by
  have hre : ∀ {f : R3 → ℂ}, Integrable f →
      AEStronglyMeasurable (fun x => ((lpLow N f x).re : ℂ)) volume := fun hf =>
    (Complex.continuous_ofReal.comp_aestronglyMeasurable
      (Complex.continuous_re.comp_aestronglyMeasurable (integrable_lpLow hN hf).1))
  refine (lintegral_jDot_sub_gs_leR hR U (A₁ := fun j x => (A₁ j x : ℂ))
    (A₂ := fun j x => (A₂ j x : ℂ)) hH (fun j x hx => by simp [h₁ j x hx])
    (fun j x hx => by simp [h₂ j x hx]) hψ1 hψ0 hψb
    (fun j => (hA₁ j).1.sub (hre (hA₁ j))) (fun j => (hA₂ j).1.sub (hre (hA₂ j)))).trans ?_
  gcongr with j
  rw [mul_add]
  have hmono : ∀ {f : R3 → ℝ}, Integrable (fun x => (f x : ℂ)) →
      eLpNorm (fun x => (f x : ℂ) - ((lpLow N (fun y => (f y : ℂ)) x).re : ℂ)) 3 volume ≤
        eLpNorm (fun x => (f x : ℂ) - lpLow N (fun y => (f y : ℂ)) x) 3 volume := fun hf =>
    eLpNorm_mono (hf.1.sub (hre hf)) fun x => norm_ofReal_sub_re_le _ _
  exact add_le_add ((hmono (hA₁ j)).trans (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₁ j)))
    ((hmono (hA₂ j)).trans (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₂ j)))

end MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D
