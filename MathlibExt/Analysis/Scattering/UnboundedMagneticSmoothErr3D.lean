/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

/-!
# The smoothing error of the `J` bound (Theorem A, A1c)

`norm_habJ_le_frame` ends with `(K + 1) ∫ |g − gₛ|`, `g = U(e₁+ie₂)·H`, `H = A₁ − A₂`, and
`gₛ = g₁ − g₂` with `gᵢ = ψ · U(e₁+ie₂)·Lᵢ` for low parts `Lᵢ` of `Aᵢ` and a cutoff `ψ` (`= 1` where
`Aᵢ` lives, `0` off the unit ball, `|ψ| ≤ 1`). Then
`∫ |g − gₛ| ≤ 2 |B₁|^{2/3} Σⱼ (‖A₁ⱼ − L₁ⱼ‖₃ + ‖A₂ⱼ − L₂ⱼ‖₃)`,
and with `Lᵢ = lpLow N Aᵢ` the high tail `eLpNorm_sub_lpLow_le` gives the rate `N^{-s}`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

theorem norm_rotFrameZ_le (U : Rot) (j : Fin 3) : ‖rotFrameZ U j‖ ≤ 2 := by
  have h : ∀ k : Fin 3, |rotU U (bv k) j| ≤ 1 := fun k => by
    have := PiLp.norm_apply_le (rotU U (bv k)) j
    rw [LinearIsometryEquiv.norm_map, norm_bv, Real.norm_eq_abs] at this
    exact this
  unfold rotFrameZ
  calc ‖(rotU U (bv 0) j : ℂ) + Complex.I * (rotU U (bv 1) j : ℂ)‖
      ≤ ‖(rotU U (bv 0) j : ℂ)‖ + ‖Complex.I * (rotU U (bv 1) j : ℂ)‖ := norm_add_le _ _
    _ ≤ 2 := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [h 0, h 1]

/-- **The smoothing error**, pointwise: off the unit ball it vanishes, on it it is at most
`2 Σⱼ |eⱼ|`, `eⱼ = (A₁ⱼ − L₁ⱼ) − (A₂ⱼ − L₂ⱼ)`. -/
theorem enorm_jDot_sub_gs_le (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) (x : R3) :
    ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      (closedBall (0 : R3) 1).indicator
        (fun y => 2 * ∑ j, ‖(A₁ j y - L₁ j y) - (A₂ j y - L₂ j y)‖ₑ) x := by
  rcases le_or_gt ‖x‖ 1 with hx | hx
  · rw [Set.indicator_of_mem (by simpa using hx)]
    have hA : jDot U H x = ψ x * ∑ j, rotFrameZ U j * (A₁ j x - A₂ j x) := by
      simp only [jDot, hH]
      rcases le_or_gt ‖x‖ (1 / 2) with hx2 | hx2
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
  · have hx2 : (1 / 2 : ℝ) < ‖x‖ := by linarith
    simp [jDot, hH, h₁ _ x hx2, h₂ _ x hx2, hψ0 x hx]

/-- One slice of the smoothing error: `∫_{B₁} |f − g| ≤ |B₁|^{2/3} (‖f‖₃ + ‖g‖₃)` (Hölder on the
unit ball, then Minkowski). -/
theorem lintegral_ball_enorm_sub_le {f g : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x in closedBall (0 : R3) 1, ‖f x - g x‖ₑ ≤
      volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        (eLpNorm f 3 volume + eLpNorm g 3 volume) := by
  set μ := volume.restrict (closedBall (0 : R3) 1)
  have h1 : ∫⁻ x in closedBall (0 : R3) 1, ‖f x - g x‖ₑ = eLpNorm (f - g) 1 μ := by
    rw [eLpNorm_one_eq_lintegral_eNorm] <;> first | rfl | exact (hf.sub hg).restrict
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 3)
    (by norm_num) (f := f - g) ((hf.sub hg).restrict)
  rw [Measure.restrict_apply_univ] at hH
  have h3 : eLpNorm (f - g) 3 μ ≤ eLpNorm f 3 volume + eLpNorm g 3 volume :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (eLpNorm_sub_le (by norm_num))
  rw [h1, mul_comm]
  refine hH.trans ?_
  have he : (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) = (2 / 3 : ℝ) := by norm_num
  rw [he]
  exact mul_le_mul_left h3 _

/-- **The smoothing error of the `J` bound.** -/
theorem lintegral_jDot_sub_gs_le (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1)
    (hm₁ : ∀ j, AEStronglyMeasurable (fun x => A₁ j x - L₁ j x) volume)
    (hm₂ : ∀ j, AEStronglyMeasurable (fun x => A₂ j x - L₂ j x) volume) :
    ∫⁻ x, ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (eLpNorm (fun x => A₁ j x - L₁ j x) 3 volume +
          eLpNorm (fun x => A₂ j x - L₂ j x) 3 volume) := by
  refine (lintegral_mono fun x => enorm_jDot_sub_gs_le U hH h₁ h₂ hψ1 hψ0 hψb x).trans ?_
  rw [lintegral_indicator measurableSet_closedBall, lintegral_const_mul' _ _ (by norm_num),
    lintegral_finsetSum' (f := fun j x => ‖(A₁ j x - L₁ j x) - (A₂ j x - L₂ j x)‖ₑ) _
      fun j _ => ((hm₁ j).sub (hm₂ j)).eNorm.restrict,
    mul_assoc]
  gcongr 2 * ?_
  rw [Finset.mul_sum]
  gcongr with j
  exact lintegral_ball_enorm_sub_le (f := fun x => A₁ j x - L₁ j x)
    (g := fun x => A₂ j x - L₂ j x) (hm₁ j) (hm₂ j)

/-- **The smoothing error with `Lᵢ = lpLow N Aᵢ`**: rate `N^{-s}` times the Slobodeckij seminorms
(`eLpNorm_sub_lpLow_le`). -/
theorem lintegral_jDot_sub_gs_lpLow_le (U : Rot) {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1)
    (hN : 0 < N) {H A₁ A₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x) (hA₁ : ∀ j, Integrable (A₁ j))
    (hA₂ : ∀ j, Integrable (A₂ j))
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) :
    ∫⁻ x, ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * lpLow N (A₁ j) x -
        ψ x * ∑ j, rotFrameZ U j * lpLow N (A₂ j) x)‖ₑ ≤
      2 * volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        ∑ j, (kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
          (slobD s (A₁ j) ^ (1 / 3 : ℝ) + slobD s (A₂ j) ^ (1 / 3 : ℝ))) := by
  refine (lintegral_jDot_sub_gs_le U hH h₁ h₂ hψ1 hψ0 hψb
    (fun j => ((hA₁ j).sub (integrable_lpLow hN (hA₁ j))).aestronglyMeasurable)
    (fun j => ((hA₂ j).sub (integrable_lpLow hN (hA₂ j))).aestronglyMeasurable)).trans ?_
  gcongr with j
  rw [mul_add]
  exact add_le_add (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₁ j))
    (eLpNorm_sub_lpLow_le hs0 hs1 hN (hA₂ j))

end MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D
