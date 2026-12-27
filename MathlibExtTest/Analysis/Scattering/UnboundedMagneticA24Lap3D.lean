/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D

set_option autoImplicit false
set_option linter.unusedVariables false

open MeasureTheory Metric Set Real LineDeriv
open scoped ENNReal ContDiff ComplexConjugate FourierTransform SchwartzMap
open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExpand3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2AmpNorms3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseGs3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticD5cSlice3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D (lpLow)
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D (isUnitCR_rotFrameZ)
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! Test twin of `UnboundedMagneticA24Lap3D`: the statements, re-applied, and their axioms. -/

example : reflE2 (HabermanMixedNorm3D.ev 2) = HabermanMixedNorm3D.ev 2 :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.reflE2_ev2 

example (U : Rot) (h : ℝ) (y : ℝ × ℝ) :
    habV U (hgt h - pl y) = rotU U (hgt h - pl (y.1, -y.2)) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.habV_sub U h y

example (U : Rot) (G : R3 → ℂ) (h : ℝ) :
    sliceP 2 (G ∘ habV U) (hgt h) = sliceP 2 (G ∘ rotU U) (hgt h) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.sliceP_habV_eq U G h

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → ∀ x0 : R3,
        ∫⁻ w : ℂ, ‖gsOne ψ N U P (x0 - planeU U w)‖ₑ ^ (2 : ℝ) ≤
          C * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lintegral_plane_gsOne_le hs hs1 hL

example {s : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) {L : ℝ} (hL : 0 ≤ L) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (ψ : R3 → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ (U : Rot) (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) →
        mixLinf 2 (gsOne ψ N U P ∘ habV U) ≤
          C * ∑ j, slobNorm s (fun y => (P.A j y : ℂ)) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.mixLinf_gsOne_le hs hs1 hL

example (a : 𝓢(R3, ℂ)) : lapE (⇑a) = lapS a :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lapE_eq_lapS a

example (θ : 𝓢(R3, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℝ, 1 ≤ τ → ∀ (F : HabFrame) (a w : 𝓢(R3, ℂ)),
      ‖∫ x, conj (lapS a x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
        habXHat τ F (-(1 / 2)) (𝓕 (lapE (⇑a))) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal C * habX τ F (1 / 2) w) ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_le θ

example {s σ σ' L : ℝ} (hs : 1 / 3 < s) (hs1 : s < 1) (hσ0 : 0 < σ)
    (hσσ' : σ < σ') (hσ1 : σ < 1) (hL : 0 ≤ L) (θ : 𝓢(R3, ℂ)) :
    ∃ C Cs Cm : ℝ≥0∞, C ≠ ⊤ ∧ Cs ≠ ⊤ ∧ Cm ≠ ⊤ ∧ ∃ Cθ Ce : ℝ, 0 ≤ Cθ ∧ 0 ≤ Ce ∧
      ∀ (χ ψ : 𝓢(R3, ℂ)), HasCompactSupport (χ : R3 → ℂ) → HasCompactSupport (ψ : R3 → ℂ) →
      (∀ x, ‖ψ x‖ ≤ 1) → (∀ x y, ‖ψ x - ψ y‖ ≤ L * ‖x - y‖) → (∀ x, 1 < ‖x‖ → ψ x = 0) →
      ∀ {Rχ Bχ Bd : ℝ}, (∀ x, Rχ < ‖x‖ → χ x = 0) → (∀ x, ‖χ x‖ ≤ Bχ) →
      ∀ (U : Rot), (∀ x, ‖dbarEc (rotHabFrame U) (⇑χ) x‖ ≤ Bd) →
      ∀ (N : ℝ), 1 ≤ N → ∀ (P : MagPot), (∀ j, Integrable (fun y => (P.A j y : ℂ))) →
      (∀ j, Measurable (P.A j)) → (∀ j, slobNorm s (fun y => (P.A j y : ℂ)) ≠ ⊤) →
      ∀ (τ : ℝ), 1 ≤ τ → ∀ (r : ℝ) (w : 𝓢(R3, ℂ)),
        ‖∫ x, conj (lapS (habAmp χ ψ N U P r) x) * HabermanLocalizedSmall3D.schwartzMul θ w x‖ₑ ≤
          (84 * (∫⁻ ξ, ENNReal.ofReal (‖freq ξ‖ ^ 2) * ‖𝓕 (fun x => χ x * (jKer r U x *
              Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) x))) ξ‖ₑ ^ 2) +
            192 * (∑ l, ∫⁻ ξ, ‖𝓕 (BoundedMagneticCalderonStatement3D.pd l fun y =>
              dbarEc (rotHabFrame U) (⇑χ) y * (jKer r U y *
                Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U) (gsOne ψ N U P) y))) ξ‖ₑ ^ 2) +
            48 * ∑ l, (C * (ENNReal.ofReal (Bχ * Real.exp (Ce * ∑ j,
                (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ 2 +
                2 * ENNReal.ofReal (Real.exp (Ce * ∑ j,
                  (slobNorm s (fun y => (P.A j y : ℂ))).toReal)) ^ (2 : ℝ) *
                  (ENNReal.ofReal Bd ^ (2 : ℝ) * volume (closedBall (0 : ℂ) (2 * Rχ)) +
                    ENNReal.ofReal Bχ ^ (2 : ℝ) *
                      (Cs * (∑ j, slobNorm s (fun y => (P.A j y : ℂ))) ^ (2 : ℝ)))) *
                habNs (habV U) σ (BoundedMagneticCalderonStatement3D.pd l (gsOne ψ N U P)) +
              (C * (Cm * ∑ j, slobNorm s (fun y => (P.A j y : ℂ))) *
                wMassF (habV U) σ' (BoundedMagneticCalderonStatement3D.pd l fun x => χ x *
                  (jKer r U x * Complex.exp (-Complex.I * cauchyPhase (rotFrameZ U)
                    (gsOne ψ N U P) x)))) ^ 2)) ^ (1 / 2 : ℝ) *
          (ENNReal.ofReal Cθ * habX τ (rotHabFrame U) (1 / 2) w) ^ (1 / 2 : ℝ) :=
  MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_amp_le hs hs1 hσ0 hσσ' hσ1 hL θ

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.reflE2_ev2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.reflE2_ev2

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.habV_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.habV_sub

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.sliceP_habV_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.sliceP_habV_eq

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lintegral_plane_gsOne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lintegral_plane_gsOne_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.mixLinf_gsOne_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.mixLinf_gsOne_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lapE_eq_lapS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.lapE_eq_lapS

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_le

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_amp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.UnboundedMagneticA24Lap3D.enorm_integral_lapS_amp_le
