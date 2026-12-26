/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceIII3D
open MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)
open Real
open Real
open Real
open Real

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqIV τ F K J ε g0 g b db v‖ₑ ≤
      YIVq τ F (Finset.range (K + 1)) J ε g0 g * (2 * kLow * eLpNorm b ⊤ volume) *
        habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  aqIV_le_frame (τ := τ) (hτ := hτ) (F := F) (K := K) (J := J) (ε := ε) (g0 := g0) (g := g) (hg0 := hg0) (hg := hg) (b := b) (hb := hb) (hbd := hbd) (hb' := hb') (db := db) (hdb := hdb) (v := v)

example (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {s : Finset ℕ}
    (hs : ∀ k ∈ s, 4 * Real.pi * 2 ^ k ≤ τ / 4) {K : ℕ} (hsK : s ⊆ Finset.range (K + 1)) {J : ℕ}
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, YIVq τ (F.map (rotU U)) s J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) +
        Dq t g0 g * ENNReal.ofReal (16 * rateIVc τ ε t K J) :=
  lintegral_rot_YIVq_low (F := F) (t := t) (ε := ε) (τ := τ) (ht0 := ht0) (ht1 := ht1) (hε0 := hε0) (hε := hε) (hτ := hτ) (s := s) (hs := hs) (K := K) (hsK := hsK) (J := J) (hJ := hJ) (hJlow := hJlow) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hg0 := hg0) (hg0m := hg0m) (hs0 := hs0) (hg := hg) (hgm := hgm) (hsg := hsg)

example (F : HabFrame) {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8) (hT : 16 * π ≤ T) (K J : ℝ → ℕ) (Km Jm : ℕ)
    (hK : ∀ τ ∈ Icc T (2 * T), K τ ≤ Km) (hJm : ∀ τ ∈ Icc T (2 * T), J τ ≤ Jm)
    (hKm : (2 : ℝ) ^ Km ≤ 4 * T) (hJ : ∀ τ ∈ Icc T (2 * T), habLev τ (J τ) ≤ 1)
    (hJh : ∀ τ ∈ Icc T (2 * T), 1 / 2 ≤ habLev τ (J τ)) (hJmh : 1 / 2 ≤ habLev (2 * T) Jm)
    (hJlow : ∀ τ ∈ Icc T (2 * T), cutA ε 1 τ ≤ habLev τ (J τ)) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, YIVq τ (F.map (rotU U)) (Finset.range (K τ + 1)) (J τ) ε
        g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + 16 * rateIVT t ε T +
        (rateB t T + 4 * 8 ^ (1 / 2 : ℝ) * HabermanAvgInterp3D.boxC 16 ^ (1 / 2 : ℝ) *
          rateIVT t ε T))) :=
  lintegral_tau_rot_YIVq_rate (F := F) (t := t) (ε := ε) (T := T) (ht0 := ht0) (ht1 := ht1) (hε0 := hε0) (hε := hε) (hT := hT) (K := K) (J := J) (Km := Km) (Jm := Jm) (hK := hK) (hJm := hJm) (hKm := hKm) (hJ := hJ) (hJh := hJh) (hJmh := hJmh) (hJlow := hJlow) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hg0 := hg0) (hg0m := hg0m) (hs0 := hs0) (hg := hg) (hgm := hgm) (hsg := hsg)

example {t ε T : ℝ} (hT : 0 < T) :
    rateIVT t ε T = 4 ^ (t / 4 + 2 * ε * (1 - t)) *
      (1 / (1 - ((2 : ℝ) ^ (t / 4 + 2 * ε * (1 - t)))⁻¹)) *
      ((1 / 2 : ℝ) ^ (-(t / 2)) * (1 / (1 - (2 : ℝ) ^ (-(t / 2))))) * T ^ (-(t / 4)) :=
  rateIVT_eq (t := t) (ε := ε) (T := T) (hT := hT)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.cutB_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutB_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.YIVq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YIVq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.eLpNorm_bBand_top_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_bBand_top_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tri_IV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_IV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.aqKJ_IV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aqKJ_IV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.aqIV_le_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aqIV_le_frame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.min_le_rpow_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms min_le_rpow_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.core_IV_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core_IV_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tIV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tIV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.habLev_eq_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLev_eq_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tIV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tIV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.geom_rev_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geom_rev_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateIVc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.sum_tIV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_tIV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.lowB_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lowB_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.habLev_le_of_not_isI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habLev_le_of_not_isI

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIV_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIV_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIV_le_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIV_le_tau

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.lintegral_rot_YIVq_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_YIVq_low

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.YbG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YbG

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tG' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tG

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.tG_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tG_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.measurable_YbG_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_YbG_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.lintegral_tau_rot_YbG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_YbG_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.cutB_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutB_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIVB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIVB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.nuIV_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuIV_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.YIVq_band_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YIVq_band_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.sqrt_boxC_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_boxC_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.bandB_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandB_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateBIV' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateBIV

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.sum_tG_IV_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_tG_IV_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateIVT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVT

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateIVT_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVT_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.C1_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms C1_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.C2_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms C2_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateIVc_le_T' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVc_le_T

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.rateIVT_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateIVT_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D.lintegral_tau_rot_YIVq_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_YIVq_rate

end MathlibExt.Analysis.Scattering.HabermanAvgPieceIV3D
