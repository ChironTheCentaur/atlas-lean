/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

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
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D

/-! Statement freeze and axiom audit for UnboundedMagneticSmoothErrR3D. -/

/-- `enorm_jDot_sub_gs_leR`, as stated. -/
example {R : ℝ} (hR : R < 1) (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
    (hH : ∀ j x, H j x = A₁ j x - A₂ j x)
    (h₁ : ∀ j x, R < ‖x‖ → A₁ j x = 0) (h₂ : ∀ j x, R < ‖x‖ → A₂ j x = 0)
    (hψ1 : ∀ x : R3, ‖x‖ ≤ R → ψ x = 1) (hψ0 : ∀ x : R3, 1 < ‖x‖ → ψ x = 0)
    (hψb : ∀ x, ‖ψ x‖ ≤ 1) (x : R3) :
    ‖jDot U H x - (ψ x * ∑ j, rotFrameZ U j * L₁ j x - ψ x * ∑ j, rotFrameZ U j * L₂ j x)‖ₑ ≤
      (closedBall (0 : R3) 1).indicator
        (fun y => 2 * ∑ j, ‖(A₁ j y - L₁ j y) - (A₂ j y - L₂ j y)‖ₑ) x := by
  apply enorm_jDot_sub_gs_leR <;> assumption

/-- `lintegral_jDot_sub_gs_leR`, as stated. -/
example {R : ℝ} (hR : R < 1) (U : Rot) {H A₁ A₂ L₁ L₂ : Fin 3 → R3 → ℂ} {ψ : R3 → ℂ}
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
  apply lintegral_jDot_sub_gs_leR <;> assumption

/-- `lintegral_jDot_sub_gs_re_leR`, as stated. -/
example {R : ℝ} (hR : R < 1) (U : Rot)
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
  apply lintegral_jDot_sub_gs_re_leR <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D.enorm_jDot_sub_gs_leR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms enorm_jDot_sub_gs_leR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D.lintegral_jDot_sub_gs_leR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_jDot_sub_gs_leR

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothErrR3D.lintegral_jDot_sub_gs_re_leR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_jDot_sub_gs_re_leR

