/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

open MeasureTheory Metric
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D

/-! Statement freeze and axiom audit for UnboundedMagneticSmoothErr3D. -/

/-- `norm_rotFrameZ_le`, as stated. -/
example (U : Rot) (j : Fin 3) : ‖rotFrameZ U j‖ ≤ 2 := by
  apply norm_rotFrameZ_le <;> assumption

/-- `enorm_jDot_sub_gs_le`, as stated. -/
example (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, (1 / 2 : ℝ) < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ 1 / 2 → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) (x : R3) :
    ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      (closedBall (0 : R3) 1).indicator
        (fun y => 2 * ∑ j, ‖(A₁ j y - L₁ j y) - (A₂ j y - L₂ j y)‖ₑ) x := by
  apply enorm_jDot_sub_gs_le <;> assumption

/-- `lintegral_ball_enorm_sub_le`, as stated. -/
example {f g : R3 → ℂ} (hf : AEStronglyMeasurable f volume)
    (hg : AEStronglyMeasurable g volume) :
    ∫⁻ x in closedBall (0 : R3) 1, ‖f x - g x‖ₑ ≤
      volume (closedBall (0 : R3) 1) ^ (2 / 3 : ℝ) *
        (eLpNorm f 3 volume + eLpNorm g 3 volume) := by
  apply lintegral_ball_enorm_sub_le <;> assumption

/-- `lintegral_jDot_sub_gs_le`, as stated. -/
example (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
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
  apply lintegral_jDot_sub_gs_le <;> assumption

/-- `lintegral_jDot_sub_gs_lpLow_le`, as stated. -/
example (U : Rot) {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1)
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
  apply lintegral_jDot_sub_gs_lpLow_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D.norm_rotFrameZ_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rotFrameZ_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D.enorm_jDot_sub_gs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_jDot_sub_gs_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D.lintegral_ball_enorm_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_ball_enorm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D.lintegral_jDot_sub_gs_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_jDot_sub_gs_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErr3D.lintegral_jDot_sub_gs_lpLow_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_jDot_sub_gs_lpLow_le

