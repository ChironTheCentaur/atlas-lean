/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ1A3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieceI3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D (slobNorm)
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open Real
open Real
open Real

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {τ : ℝ} {F : HabFrame} {G b : R3 → ℂ} (hG : Integrable G)
    (hb : Integrable b) {c : ℝ} (hc : 0 < c) {S : Set R3} (hS : MeasurableSet S) {m : ℝ}
    (hSm : ∀ ζ ∈ S, habMod τ F (freq ζ) ≤ m) (v : 𝓢(R3, ℂ)) :
    tri (𝓕⁻ G) (lpLow c b) (vCut S v) =
      tri (𝓕⁻ ((lowSet τ F (m + 4 * Real.pi * c)).indicator G)) (lpLow c b) (vCut S v) :=
  tri_lpLow_vCut_shift (τ := τ) (F := F) (G := G) (b := b) (hG := hG) (hb := hb) (c := c) (hc := hc) (S := S) (hS := hS) (m := m) (hSm := hSm) (v := v)

example {τ : ℝ} {F : HabFrame} {G b : R3 → ℂ} (hG : Integrable G)
    (hb : Integrable b) {c1 c2 : ℝ} (h1 : 0 < c1) (h2 : 0 < c2) {S : Set R3}
    (hS : MeasurableSet S) {m : ℝ} (hSm : ∀ ζ ∈ S, habMod τ F (freq ζ) ≤ m) (v : 𝓢(R3, ℂ)) :
    tri (𝓕⁻ G) (bBand c1 c2 b) (vCut S v) =
      tri (𝓕⁻ ((lowSet τ F (m + 4 * Real.pi * max c1 c2)).indicator G)) (bBand c1 c2 b)
        (vCut S v) :=
  tri_bBand_vCut_shift (τ := τ) (F := F) (G := G) (b := b) (hG := hG) (hb := hb) (c1 := c1) (c2 := c2) (h1 := h1) (h2 := h2) (S := S) (hS := hS) (m := m) (hSm := hSm) (v := v)

example {τ : ℝ} (hτ : 0 < τ) (F : HabFrame) (K J : ℕ) (ε : ℝ) {g0 : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg : ∀ i, Integrable (g i)) {b : R3 → ℂ}
    (hb : Integrable b) (hbd : Differentiable ℝ b) (hb' : Integrable (fderiv ℝ b))
    {db : Fin 3 → R3 → ℂ} (hdb : ∀ i, db i = fun x => fderiv ℝ b x (habE i)) (v : 𝓢(R3, ℂ)) :
    ‖aqII τ F K J ε g0 g b db v‖ₑ ≤ YII τ F K J ε g0 g b * habX τ F (1 / 2) v ^ (1 / 2 : ℝ) :=
  aqII_le_frame (τ := τ) (hτ := hτ) (F := F) (K := K) (J := J) (ε := ε) (g0 := g0) (g := g) (hg0 := hg0) (hg := hg) (b := b) (hb := hb) (hbd := hbd) (hb' := hb') (db := db) (hdb := hdb) (v := v)

example (F : HabFrame) {t ε τ : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hτ : 0 < τ) {K J : ℕ} (hK : 4 * Real.pi * 2 ^ K ≤ τ / 4)
    (hJ : habLev τ J ≤ 1) (hJlow : cutA ε 1 τ ≤ habLev τ J) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ U, Yq τ (F.map (rotU U)) K J ε g0 g ∂rotRho ≤
      Dq t g0 g * ENNReal.ofReal (rateII t τ) :=
  lintegral_rot_Yq_rate (F := F) (t := t) (ε := ε) (τ := τ) (ht0 := ht0) (ht1 := ht1) (hε := hε) (hτ := hτ) (K := K) (J := J) (hK := hK) (hJ := hJ) (hJlow := hJlow) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hg0 := hg0) (hg0m := hg0m) (hs0 := hs0) (hg := hg) (hgm := hgm) (hs := hs)

example (F : HabFrame) {t T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hT : 16 * π ≤ T) (Km Jm : ℕ) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hs : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yb τ T (F.map (rotU U)) Km Jm g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateB t T)) :=
  lintegral_tau_rot_Yb_rate (F := F) (t := t) (T := T) (ht0 := ht0) (ht1 := ht1) (hT := hT) (Km := Km) (Jm := Jm) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hg0 := hg0) (hg0m := hg0m) (hs0 := hs0) (hg := hg) (hgm := hgm) (hs := hs)

example (F : HabFrame) {t ε T : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (hε : ε ≤ 1 / 8) (hT : 16 * π ≤ T) (K J : ℝ → ℕ) (Km Jm : ℕ)
    (hK : ∀ τ ∈ Icc T (2 * T), K τ ≤ Km) (hJm : ∀ τ ∈ Icc T (2 * T), J τ ≤ Jm)
    (hJ : ∀ τ ∈ Icc T (2 * T), habLev τ (J τ) ≤ 1)
    (hJlow : ∀ τ ∈ Icc T (2 * T), cutA ε 1 τ ≤ habLev τ (J τ)) {ρ : ℝ} (hρ : ρ ≤ 1)
    {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ} (hg0 : Integrable g0) (hg0m : Measurable g0)
    (hs0 : Function.support g0 ⊆ Metric.closedBall 0 ρ) (hg : ∀ i, Integrable (g i))
    (hgm : ∀ i, Measurable (g i)) (hsg : ∀ i, Function.support (g i) ⊆ Metric.closedBall 0 ρ) :
    ∫⁻ τ in Icc T (2 * T), ∫⁻ U, Yq τ (F.map (rotU U)) (K τ) (J τ) ε g0 g ∂rotRho ≤
      ENNReal.ofReal T * (Dq t g0 g * ENNReal.ofReal (rateII t T + rateB t T)) :=
  lintegral_tau_rot_Yq_rate (F := F) (t := t) (ε := ε) (T := T) (ht0 := ht0) (ht1 := ht1) (hε := hε) (hT := hT) (K := K) (J := J) (Km := Km) (Jm := Jm) (hK := hK) (hJm := hJm) (hJ := hJ) (hJlow := hJlow) (ρ := ρ) (hρ := hρ) (g0 := g0) (g := g) (hg0 := hg0) (hg0m := hg0m) (hs0 := hs0) (hg := hg) (hgm := hgm) (hsg := hsg)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.fourier_conj_mul_fourierInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_conj_mul_fourierInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.fourier_conj_mul_fourierInv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_conj_mul_fourierInv_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tri_fourierInv_indicator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_fourierInv_indicator_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lowSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lowSet

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurableSet_lowSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_lowSet

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.habMod_freq_le_of_dist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habMod_freq_le_of_dist

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.fourier_lpLow_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_lpLow_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tri_lpLow_vCut_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_lpLow_vCut_shift

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.fourier_bBand_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_bBand_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tri_bBand_vCut_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_bBand_vCut_shift

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tri_le_two_top_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_le_two_top_two

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_cut_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_cut_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_mcut_one_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_mcut_one_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_two_le_one_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_two_le_one_three

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_one_le_three_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_one_le_three_ball

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cQ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cQ

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_qm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_qm_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_qLad_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_qLad_two_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cQD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cQD

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_mDer_qm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_mDer_qm_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_qLadD_two_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_qLadD_two_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qG0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qG0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qGi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qGi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cutL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutL2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.shellR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shellR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_vCut_modSet_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_vCut_modSet_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.habMod_le_of_mem_modSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habMod_le_of_mem_modSet

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.integrable_qG0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_qG0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.integrable_qGi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_qGi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tri_II_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tri_II_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.aqKJ_II_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aqKJ_II_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cutL2_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutL2_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cutL2_eq_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutL2_eq_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lowSet_map_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lowSet_map_indicator

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurable_cutL2_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_cutL2_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_cutL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_cutL2_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qm_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.continuous_qmF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_qmF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.hasCompactSupport_qmF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_qmF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.continuous_fourier_of_integrable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_fourier_of_integrable

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.continuous_qG0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_qG0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.continuous_qGi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_qGi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.hasCompactSupport_qG0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_qG0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.hasCompactSupport_qGi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasCompactSupport_qGi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.memLp_two_qG0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_two_qG0

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.memLp_two_qGi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms memLp_two_qGi

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.freq_bounds_of_qmF_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms freq_bounds_of_qmF_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qFac' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qFac

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_qG0_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_qG0_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_qGi_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_qGi_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_qFac_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_qFac_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.nuII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuII

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.YII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YII

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.eLpNorm_lpLow_top_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_lpLow_top_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.aqII_le_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aqII_le_frame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qSum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.YqS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YqS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.Yq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Yq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.YII_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YII_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurable_qFac_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_qFac_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cutA_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutA_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.nuII_le_of_not_isI' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuII_le_of_not_isI

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.isI_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isI_zero

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.nuII_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuII_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_YqS_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_YqS_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.core_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms core_shell

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sqrt32_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt32_sq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sqrt32_mul_sqrt2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt32_mul_sqrt2

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.shell_term_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_term_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.shell_term_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shell_term_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.bottom_term_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bottom_term_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.pow_rpow_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pow_rpow_swap

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.geom_range_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geom_range_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tR

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rateII' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateII

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tR_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sum_tR_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_tR_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.Dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Dq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rpow_three_quarter_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rpow_three_quarter_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rpow_quarter_mul_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rpow_quarter_mul_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qSum_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sumII_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sumII_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_YqS_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_YqS_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_Yq_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_Yq_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurable_cutL2_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_cutL2_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_tau_rot_cutL2_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_cutL2_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.cutL2_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutL2_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurable_qFac_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_qFac_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_tau_rot_qFac_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_qFac_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.bandS' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bandS

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.nuB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nuB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.Yb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Yb

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.qFac_mono' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms qFac_mono

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.shellR_le_sB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shellR_le_sB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.YqS_band_le_Yb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms YqS_band_le_Yb

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.band_term_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_term_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.band_decay_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_decay_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rateB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tB

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.sum_tB_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sum_tB_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.tB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tB_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_tau_rot_Yb_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_Yb_rate

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_rot_YqS_rate_of_low' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rot_YqS_rate_of_low

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rateII_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateII_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rateB_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateB_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.rateII_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rateII_anti

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.measurable_Yb_tau_rot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_Yb_tau_rot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D.lintegral_tau_rot_Yq_rate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_tau_rot_Yq_rate

end MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
