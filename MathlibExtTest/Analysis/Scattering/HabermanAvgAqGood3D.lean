/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate Real
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceHH3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceV3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeas3D
open MathlibExt.Analysis.Scattering.HabermanAvgMeasV3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ},
      HabAqData ρ g0 g → ∀ {T : ℝ}, T₀ ≤ T → ∀ {η : ℝ≥0∞}, η ≠ 0 →
      ∃ Bad : Set (ℝ × Rot), MeasurableSet Bad ∧
        ((volume.restrict (Icc T (2 * T))).prod rotRho) Bad ≤
          ENNReal.ofReal T * (C * ENNReal.ofReal (T ^ (-c)) * dataNorm t g0 g) / η ∧
        ∀ τ ∈ Icc T (2 * T), ∀ U : Rot, (τ, U) ∉ Bad → ∀ b : R3 → ℂ, HabAqAmp ρ b →
          HabAqLe τ (F.map (rotU U)) g0 g b
            ((C * ENNReal.ofReal (τ ^ (-c)) * dataNorm t g0 g + η) * ampNorm τ b) :=
  habAqGood (t := t) (ht0 := ht0) (ht1 := ht1)

example {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) (F : HabFrame) {ρ : ℝ}
    (hρ : ρ ≤ 1) {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hd : HabAqData ρ g0 g) {T : ℝ}
    (hT : 16 * π ≤ T) :
    ∫⁻ q, Yav t F g0 g q ∂((volume.restrict (Icc T (2 * T))).prod rotRho) ≤
      ENNReal.ofReal T * (cAv t * ENNReal.ofReal (T ^ (-cAq t)) * dataNorm t g0 g) :=
  lintegral_Yav_le (t := t) (ht0 := ht0) (ht1 := ht1) (F := F) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hd := hd) (T := T) (hT := hT)

example {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (F : HabFrame) {ρ : ℝ}, ρ ≤ 1 → ∀ {g0 : R3 → ℂ}
      {g : Fin 3 → R3 → ℂ}, HabAqData ρ g0 g → ∀ {τ : ℝ}, 16 * π ≤ τ → ∀ (U : Rot)
      {b : R3 → ℂ}, HabAqAmp ρ b → ∀ v : 𝓢(R3, ℂ),
      ‖qPair g0 g b v‖ₑ ≤ (C * ENNReal.ofReal (τ ^ (-cAq t)) * dataNorm t g0 g +
        Yav t F g0 g (τ, U)) * ampNorm τ b * habX τ (F.map (rotU U)) (1 / 2) v ^ (1 / 2 : ℝ) :=
  qPair_le_Yav (t := t) (ht0 := ht0) (ht1 := ht1)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.clog2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clog2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.clog2_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clog2_spec

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.clog2_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clog2_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.measurable_clog2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_clog2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.Kc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Kc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.Jc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Jc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.measurable_Kc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Kc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.measurable_Jc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Jc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.Kc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Kc_spec

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.habLev_Jc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLev_Jc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.epsAq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms epsAq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cAq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cAq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.epsAq_facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms epsAq_facts

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rpow_neg_le_cAq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rpow_neg_le_cAq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.eLpNorm_fourierInv_schwartz_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_fourierInv_schwartz_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cQ_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cQ_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cQD_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cQD_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.quarter_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms quarter_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cDq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cDq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cDq_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cDq_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.Dq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Dq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.lin2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lin2_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rateII_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateII_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rateB_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateB_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rateIVT_le_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVT_le_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.Yav' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Yav

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.measurable_Yav' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Yav

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.aII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aII

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.kIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.aIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.kIV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kIV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rateB16_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateB16_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.aII_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aII_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.aIV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aIV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rate_II_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_II_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.rate_IV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_IV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.HabAqData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HabAqData

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cAv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cAv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cAv_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cAv_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cutA_one_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutA_one_le_half

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.cAq_le_cV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cAq_le_cV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.lintegral_Yav_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_Yav_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.HabAqLe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HabAqLe

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.HabAqAmp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms HabAqAmp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.enorm_add7' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enorm_add7

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.eLpNorm_top_le_ampNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_top_le_ampNorm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.qPair_le_Yav' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qPair_le_Yav

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D.habAqGood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habAqGood

end MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D
