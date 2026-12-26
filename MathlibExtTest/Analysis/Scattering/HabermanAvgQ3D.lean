/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgQ3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open Real
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) :
    ∃ C0 : ℝ≥0∞, C0 ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ (F : HabFrame) {N : ℝ}, 0 < N → ∀ {m m' : 𝓢(R3, ℂ)},
      (∀ η, m η = dBumpF η * m' η) → ∀ {A : R3 → ℂ}, Integrable A →
      eLpNorm (mcut m N A) 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, mcut m N A x * u x * conj (v x)‖ₑ ≤
        (C0 * eLpNorm (mcut m N A) 3 volume + 2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
          zSum a (pieceK6 a (10 ^ 5 / (2 - 6 * a))) sectorConst τ N J0 (mcut m' N A)
            (frameDir F) ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  habZero_band_avg (a := a) (ha14 := ha14) (ha3 := ha3)

example {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : 0 < t) (ht1 : t < 1)
    (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 →
      habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K → (2 : ℝ) ^ K ≤ 2 * τ →
      ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A → MemLp A 3 → slobD t A ≠ ⊤ →
      ∀ (u v : 𝓢(R3, ℂ)),
      ‖dPair e A u v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) +
          ENNReal.ofReal τ⁻¹ * zDer a τ J0 K e A F) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  habDPair_avg (a := a) (t := t) (ha14 := ha14) (ha3 := ha3) (ht0 := ht0) (ht1 := ht1) (e := e)

example {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3)
    (hat : 0 < t - (2 - 6 * a) / 3) (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ}, 1 ≤ habLev τ J0 → ∀ {K : ℕ},
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {A : R3 → ℂ}, Integrable A →
      ENNReal.ofReal τ⁻¹ * ∫⁻ w, zDerS a τ J0 K e A w ∂sph ≤
        C * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (τ ^ (-(t - (2 - 6 * a) / 3))) * slobD t A ^ (1 / 3 : ℝ) :=
  lintegral_zDerS_rate (a := a) (t := t) (ha14 := ha14) (ha3 := ha3) (hat := hat) (ht1 := ht1) (e := e)

example {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, A x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-(2 * a))) *
        (eLpNorm A 3 volume + slobD t A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  habZero_any (a := a) (t := t) (ha14 := ha14) (ha3 := ha3) (ht0 := ht0) (ht1 := ht1)

example {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ C' : ℝ≥0∞, C' ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ {J0 : ℕ},
      1 ≤ habLev τ J0 → habLev τ J0 ≤ 2 → ∀ {K : ℕ}, τ ≤ (2 : ℝ) ^ K →
      (2 : ℝ) ^ K ≤ 2 * τ → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, Integrable g0 →
      (∀ j, Integrable (g j)) → UnboundedMagneticStability3D.slobNorm t g0 ≠ ⊤ →
      (∀ j, UnboundedMagneticStability3D.slobNorm t (g j) ≠ ⊤) →
      (∀ (F : HabFrame) (u v : 𝓢(R3, ℂ)),
        ‖qPair g0 g u v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-avgRate t)) *
          (UnboundedMagneticStability3D.slobNorm t g0 +
            ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)) +
          ENNReal.ofReal τ⁻¹ * ∑ j, zDer (avgA t) τ J0 K (habE j) (g j) F) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ))) ∧
      ENNReal.ofReal τ⁻¹ * ∫⁻ w, ∑ j, zDerS (avgA t) τ J0 K (habE j) (g j) w ∂sph ≤
        C' * ENNReal.ofReal (((J0 : ℝ) + 1) ^ (1 / 3 : ℝ)) *
          ENNReal.ofReal (τ ^ (-avgRate t)) *
          (UnboundedMagneticStability3D.slobNorm t g0 +
            ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)) :=
  habU2a_avg (t := t) (ht0 := ht0) (ht1 := ht1)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.dBumpF_mul_fatHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dBumpF_mul_fatHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatDerHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatDerHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.contDiff_fatDerHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_fatDerHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.hasCompactSupport_fatDerHat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_fatDerHat

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatDer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatDer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatDer_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatDer_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fatDer_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fatDer_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.dBumpDer_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dBumpDer_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fourierInv_slabH_mcut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierInv_slabH_mcut

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_mcut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_mcut

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.memLp_mcut_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_mcut_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_zSum_mcut_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_zSum_mcut_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habZero_band_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habZero_band_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zPiece' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zPiece

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.dPair_piece_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dPair_piece_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.le_ofReal_inv_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_ofReal_inv_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.sum_pow_one_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_pow_one_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zDer' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zDer

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habDPair_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habDPair_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zDerS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zDerS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zDer_eq_zDerS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zDer_eq_zDerS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_zSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_zSum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_rpow_third_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rpow_third_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_zDerS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_zDerS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zConst_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zConst_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_zDerS_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_zDerS_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habZero_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habZero_any

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.avgA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms avgA

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.avgRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms avgRate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.avgA_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms avgA_bounds

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.avgRate_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms avgRate_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_zDerS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_zDerS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habU2a_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habU2a_avg

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
