/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanAvgPair3D

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.HabermanSectorFourier3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
local notation "R3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {τ μ ν : ℝ} (hν : 0 < ν) (hμν : μ ≤ ν) (F : HabFrame)
    {H a b : R3 → ℂ} (hH : Integrable H) (ha : Integrable a) {K : ℝ} (haK : ∀ ξ, ‖a ξ‖ ≤ K)
    (ha2 : MemLp a 2) (hb : Integrable b) (hb2 : MemLp b 2)
    (haS : ∀ η, a η ≠ 0 → habMod τ F (freq η) ≤ μ)
    (hbT : ∀ ζ, b ζ ≠ 0 → habMod τ F (freq ζ) ≤ ν) :
    ∫ x, 𝓕⁻ H x * 𝓕⁻ a x * conj (𝓕⁻ b x) =
      ∫ x, 𝓕⁻ (fun ξ => psi1 (ν⁻¹ * inner ℝ F.e1 ξ) * H ξ) x * 𝓕⁻ a x * conj (𝓕⁻ b x) :=
  integral_pair_slab_eq (τ := τ) (μ := μ) (ν := ν) (hν := hν) (hμν := hμν) (F := F) (H := H) (a := a) (b := b) (hH := hH) (ha := ha) (K := K) (haK := haK) (ha2 := ha2) (hb := hb) (hb2 := hb2) (haS := haS) (hbT := hbT)

example {a C τ lam ν : ℝ} (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C)
    (hτ : 0 < τ) (hlam : 0 < lam) (hν0 : 0 < ν) (k : ℕ)
    (hcase : ν * (1 / 2) ^ k * τ < lam ^ 2) :
    τ * (C * (ν * (1 / 2) ^ k / τ) ^ (6 * a)) ^ (1 / 6 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ) ≤
      (2 ^ (1 / 2 : ℝ) * C ^ (1 / 6 : ℝ)) * ((1 / 2 : ℝ) ^ (2 * a - 1 / 2)) ^ k *
        (lam / ν) ^ (1 - 2 * a) :=
  case1_pair_le_avg (a := a) (C := C) (τ := τ) (lam := lam) (ν := ν) (ha2 := ha2) (hC := hC) (hτ := hτ) (hlam := hlam) (hν0 := hν0) (k := k) (hcase := hcase)

example {C τ lam ν : ℝ} (hC : 0 ≤ C) (hτ : 0 < τ) (hlam : 0 < lam)
    (hν0 : 0 < ν) (k : ℕ) :
    τ * (C * lam ^ (1 / 3 : ℝ) * (ν * (1 / 2) ^ k) ^ (2 / 3 : ℝ)) *
        ((2 / (τ * (ν * (1 / 2) ^ k))) ^ (1 / 2 : ℝ) * (2 / (τ * ν)) ^ (1 / 2 : ℝ)) ≤
      (2 * C) * ((1 / 2 : ℝ) ^ (1 / 6 : ℝ)) ^ k * (lam / ν) ^ (1 / 3 : ℝ) :=
  case2_pair_le_avg (C := C) (τ := τ) (lam := lam) (ν := ν) (hC := hC) (hτ := hτ) (hlam := hlam) (hν0 := hν0) (k := k)

example {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hSb : S ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hTl : T ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) :=
  habPair_lower_le_avg (a := a) (K6 := K6) (Cs := Cs) (τ := τ) (lam := lam) (μ := μ) (ν := ν) (k := k) (ha2 := ha2) (hK6 := hK6) (hCs := hCs) (hτ := hτ) (hlam := hlam) (hν1 := hν1) (hμ := hμ) (h8 := h8) (hs := hs) (F := F) (H := H) (hH := hH) (hHs := hHs) (S := S) (T := T) (hSm := hSm) (hTm := hTm) (hSb := hSb) (hTl := hTl) (u := u) (v := v) (h6 := h6) (h2S := h2S) (h2T := h2T)

example {a K6 Cs τ lam μ ν : ℝ} {k : ℕ} (ha2 : a ≤ 1 / 2)
    (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs) (hτ : 0 < τ) (hlam : 0 < lam) (hν1 : 1 ≤ ν)
    (hμ : μ = ν * (1 / 2) ^ k) (h8 : 8 * μ ≤ τ) (hs : HabSectorPair Cs) (F : HabFrame)
    {H : R3 → ℂ} (hH : Integrable H) (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0)
    {S T : Set R3} (hSm : MeasurableSet S) (hTm : MeasurableSet T)
    (hTb : T ⊆ {ξ | habMod τ F (freq ξ) ≤ μ}) (hSl : S ⊆ habLow τ F) (u v : 𝓢(R3, ℂ))
    (h6 : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 6 volume ≤
      ENNReal.ofReal (K6 * (μ / τ) ^ a) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2T : eLpNorm (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * μ)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ))
    (h2S : eLpNorm (𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ)))) 2 volume ≤
      ENNReal.ofReal (2 / (τ * ν)) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * 𝓕⁻ (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) x *
        conj (𝓕⁻ (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) x)‖ₑ ≤
      ENNReal.ofReal (pairConst K6 Cs * pairRatio a ^ k *
          ((lam / ν) ^ (1 - 2 * a) + (lam / ν) ^ (1 / 3 : ℝ))) * eLpNorm (𝓕⁻ H) 3 volume *
        habXHat τ F (1 / 2) (S.indicator ⇑(𝓕 u : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) *
        habXHat τ F (1 / 2) (T.indicator ⇑(𝓕 v : 𝓢(R3, ℂ))) ^ (1 / 2 : ℝ) :=
  habPair_upper_le_avg (a := a) (K6 := K6) (Cs := Cs) (τ := τ) (lam := lam) (μ := μ) (ν := ν) (k := k) (ha2 := ha2) (hK6 := hK6) (hCs := hCs) (hτ := hτ) (hlam := hlam) (hν1 := hν1) (hμ := hμ) (h8 := h8) (hs := hs) (F := F) (H := H) (hH := hH) (hHs := hHs) (S := S) (T := T) (hSm := hSm) (hTm := hTm) (hTb := hTb) (hSl := hSl) (u := u) (v := v) (h6 := h6) (h2T := h2T) (h2S := h2S)

example {a C Cs τ lam : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a)
    (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C) (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ)
    (hlam : 0 < lam) (F : HabFrame) {H : R3 → ℂ} (hH : Integrable H)
    (hHs : ∀ ξ, 2 * lam < ‖ξ‖ → H ξ = 0) {J0 : ℕ} (hJ1 : 1 ≤ habLev τ J0)
    (hJ2 : habLev τ J0 ≤ 2) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ H x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
        (∑ j ∈ Finset.range (J0 + 1), (ENNReal.ofReal (slabW a (pieceK6 a C) Cs lam
          (habLev τ j)) * eLpNorm (𝓕⁻ (slabH F (habLev τ j) H)) 3 volume) ^ (3 : ℝ)) ^
            (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  habU1i_slab (a := a) (C := C) (Cs := Cs) (τ := τ) (lam := lam) (hg := hg) (ha14 := ha14) (ha2 := ha2) (hC := hC) (hs := hs) (hCs := hCs) (hτ8 := hτ8) (hlam := hlam) (F := F) (H := H) (hH := hH) (hHs := hHs) (J0 := J0) (hJ1 := hJ1) (hJ2 := hJ2) (u := u) (v := v)

example {a C Cs τ : ℝ} (hg : HabShellGain a C) (ha14 : 1 / 4 < a)
    (ha2 : a ≤ 1 / 2) (hC : 0 ≤ C) (hs : HabSectorPair Cs) (hCs : 0 ≤ Cs) (hτ8 : 8 ≤ τ)
    (F : HabFrame) {A : R3 → ℂ} (hA : Integrable A) (k : ℕ) {J0 : ℕ}
    (hJ1 : 1 ≤ habLev τ J0) (hJ2 : habLev τ J0 ≤ 2) (u v : 𝓢(R3, ℂ)) :
    ENNReal.ofReal τ * ‖∫ x, 𝓕⁻ (pieceH A k) x * habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x *
        conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x)‖ₑ ≤
      2 * ENNReal.ofReal (1 - pairRatio a)⁻¹ *
        zSum a (pieceK6 a C) Cs τ (2 ^ (k + 1)) J0 A (frameDir F) ^ (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) :=
  habU1i_piece_zSum (a := a) (C := C) (Cs := Cs) (τ := τ) (hg := hg) (ha14 := ha14) (ha2 := ha2) (hC := hC) (hs := hs) (hCs := hCs) (hτ8 := hτ8) (F := F) (A := A) (hA := hA) (k := k) (J0 := J0) (hJ1 := hJ1) (hJ2 := hJ2) (u := u) (v := v)

example {a K6 Cs τ lam : ℝ} (ha3 : a ≤ 1 / 3) (hK6 : 0 ≤ K6) (hCs : 0 ≤ Cs)
    (hτ : 0 < τ) (hlam : 0 < lam) {J0 : ℕ} (hJ1 : 1 ≤ habLev τ J0) {A : R3 → ℂ}
    (hAm : Measurable A) (hA : Integrable A) (hA2 : MemLp A 2) :
    ∫⁻ ω, zSum a K6 Cs τ lam J0 A ω ∂sph ≤
      (J0 + 1 : ℕ) * ENNReal.ofReal (zConst a K6 Cs lam) * ∫⁻ x, ‖A x‖ₑ ^ (3 : ℝ) :=
  lintegral_zSum_le (a := a) (K6 := K6) (Cs := Cs) (τ := τ) (lam := lam) (ha3 := ha3) (hK6 := hK6) (hCs := hCs) (hτ := hτ) (hlam := hlam) (J0 := J0) (hJ1 := hJ1) (A := A) (hAm := hAm) (hA := hA) (hA2 := hA2)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.psi1_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psi1_eq_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.continuous_psi1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuous_psi1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.two_pi_abs_inner_e1_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_pi_abs_inner_e1_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.integral_pair_slab_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_pair_slab_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.case1_pair_le_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms case1_pair_le_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.case2_pair_le_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms case2_pair_le_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habPair_lower_le_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habPair_lower_le_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habPair_upper_le_avg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habPair_upper_le_avg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.slabH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabH

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.integrable_slabH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_slabH

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.slabH_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabH_supp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.slabW' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabW

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.le_rpow_sum_cube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_rpow_sum_cube

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habU1i_slab' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habU1i_slab

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zSum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.frameDir' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frameDir

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.fourierInv_slabH_pieceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourierInv_slabH_pieceH

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.integrable_pieceH' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_pieceH

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.pieceH_supp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pieceH_supp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.habU1i_piece_zSum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms habU1i_piece_zSum

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.eLpNorm_three_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_three_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.eLpNorm_three_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eLpNorm_three_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.aestronglyMeasurable_avgOp_slabM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms aestronglyMeasurable_avgOp_slabM

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_avgOp_slabM_sph' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_avgOp_slabM_sph

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.measurable_eLpNorm_avgOp_slabM' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_eLpNorm_avgOp_slabM

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.cube_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cube_add_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.slabW_cube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabW_cube_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.zConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms zConst

/--
info: 'MathlibExt.Analysis.Scattering.HabermanAvgInterp3D.lintegral_zSum_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_zSum_le

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
