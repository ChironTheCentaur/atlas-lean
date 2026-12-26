/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real
open scoped ENNReal ContDiff ComplexConjugate
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)
open MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D

/-! Statement freeze and axiom audit for UnboundedMagneticD5cSlice3D (rungs d5c-a, d5c-b). -/

example (U : Rot) (w : ℂ) : planeU U w = rotU U (pl (w.re, w.im)) := rfl

/-- `sliceP_rotU_eq`, as stated. -/
example (U : Rot) (G : R3 → ℂ) (b : ℝ) :
    sliceP 2 (fun y => G (rotU U y)) (hgt b) =
      ∫⁻ w : ℂ, ‖G (rotU U (hgt b) - planeU U w)‖ₑ ^ (2 : ℝ) := by
  apply UnboundedMagneticD5cSlice3D.sliceP_rotU_eq <;> assumption

/-- `norm_jKer`, as stated. -/
example (r : ℝ) (U : Rot) (x : R3) : ‖jKer r U x‖ = 1 := by
  apply UnboundedMagneticD5cSlice3D.norm_jKer <;> assumption

/-- `norm_chi_amp_le`, as stated. -/
example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ψ : R3 → ℂ), Measurable ψ → (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x, 1 < ‖x‖ → ψ x = 0) → ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
      (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) → ∀ (χ : R3 → ℂ) (Bχ : ℝ),
      (∀ x, ‖χ x‖ ≤ Bχ) → ∀ (r : ℝ) (x : R3),
        ‖χ x * (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
            (gsOne ψ N U P) x))‖ ≤
          Bχ * Real.exp (C * ∑ j, (slobNorm s (fun y => (P.A j y : ℂ))).toReal) := by
  apply UnboundedMagneticD5cSlice3D.norm_chi_amp_le <;> assumption

/-- `ofReal_re_lpLow`, as stated. -/
example (N : ℝ) (P : MagPot) (j : Fin 3) (x : R3) :
    ((lpLow N (fun y => (P.A j y : ℂ)) x).re : ℂ) = lpLow N (fun y => (P.A j y : ℂ)) x := by
  apply UnboundedMagneticD5cSlice3D.ofReal_re_lpLow <;> assumption

/-- `slobNorm_gsOne_le`, as stated. -/
example {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), (∀ x, ‖ψ x‖ ≤ 1) →
      (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → ∀ (U : Rot) (N : ℝ), 0 < N → ∀ (P : MagPot),
      (∀ j, Integrable (fun y => (P.A j y : ℂ))) → (∀ j, Measurable (P.A j)) →
        slobNorm σ (gsOne ψ N U P) ≤ C * ∑ j, slobNorm σ (fun y => (P.A j y : ℂ)) := by
  apply UnboundedMagneticD5cSlice3D.slobNorm_gsOne_le <;> assumption

/-- `pd_eq_zero_of_far`, as stated. -/
example {χ : R3 → ℂ} {R : ℝ} (hχ : ∀ x, R < ‖x‖ → χ x = 0) (j : Fin 3)
    {x : R3} (hx : R < ‖x‖) : BoundedMagneticCalderonStatement3D.pd j χ x = 0 := by
  apply UnboundedMagneticD5cSlice3D.pd_eq_zero_of_far <;> assumption

/-- `dbarEc_eq_zero_of_far`, as stated. -/
example (F : HabFrame) {χ : R3 → ℂ} {R : ℝ}
    (hχ : ∀ x, R < ‖x‖ → χ x = 0) {x : R3} (hx : R < ‖x‖) : dbarEc F χ x = 0 := by
  apply UnboundedMagneticD5cSlice3D.dbarEc_eq_zero_of_far <;> assumption

/-- `enorm_sq_add_le`, as stated. -/
example (a u c g : ℂ) :
    ‖a * u + c * (-Complex.I * g * u)‖ₑ ^ (2 : ℝ) ≤
      2 * (‖a‖ₑ * ‖u‖ₑ) ^ (2 : ℝ) + 2 * (‖c‖ₑ * ‖g‖ₑ * ‖u‖ₑ) ^ (2 : ℝ) := by
  apply UnboundedMagneticD5cSlice3D.enorm_sq_add_le <;> assumption

/-- `lintegral_plane_sq_le_of_bound`, as stated. -/
example (P : ℂ →ₗᵢ[ℝ] R3) (x : R3) {f : R3 → ℂ} {B R : ℝ}
    (hfB : ∀ y, ‖f y‖ ≤ B) (hfR : ∀ y, R < ‖y‖ → f y = 0) :
    ∫⁻ w : ℂ, ‖f (x - P w)‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal B ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * R)) := by
  apply UnboundedMagneticD5cSlice3D.lintegral_plane_sq_le_of_bound <;> assumption

/-- `slice_amp_le`, as stated. -/
example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∀ (χ : R3 → ℂ), ContDiff ℝ ∞ χ → ∀ {Rχ Bχ Bd K : ℝ},
      (∀ x, Rχ < ‖x‖ → χ x = 0) → (∀ x, ‖χ x‖ ≤ Bχ) →
      (∀ x, ‖dbarEc (rotHabFrame U) χ x‖ ≤ Bd) →
      (∀ x, ‖Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x)‖ ≤ K) →
      ∀ (r b : ℝ),
        sliceP 2 (fun y => dbarEc (rotHabFrame U) (fun x => χ x * (jKer r U x *
            Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) (rotU U y))
            (hgt b) ≤
          2 * ENNReal.ofReal K ^ (2 : ℝ) * (ENNReal.ofReal Bd ^ (2 : ℝ) *
            volume (closedBall (0 : ℂ) (2 * Rχ)) + ENNReal.ofReal Bχ ^ (2 : ℝ) *
              (C * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ))) := by
  apply UnboundedMagneticD5cSlice3D.slice_amp_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.sliceP_rotU_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.sliceP_rotU_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.norm_jKer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.norm_jKer

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.norm_chi_amp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.norm_chi_amp_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.ofReal_re_lpLow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.ofReal_re_lpLow

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.slobNorm_gsOne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.slobNorm_gsOne_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.pd_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.pd_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.dbarEc_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.dbarEc_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.enorm_sq_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.enorm_sq_add_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.lintegral_plane_sq_le_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.lintegral_plane_sq_le_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D.slice_amp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms UnboundedMagneticD5cSlice3D.slice_amp_le
