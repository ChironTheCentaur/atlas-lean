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

namespace MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {G β w : R3 → ℂ} (hG : Integrable G)
    (hh : Integrable fun x => conj (β x) * w x) {T : Set R3} (hTm : MeasurableSet T)
    (hT : ∀ ξ, ξ ∉ T → 𝓕 (fun x => conj (β x) * w x) ξ = 0) :
    tri (𝓕⁻ G) β w = tri (𝓕⁻ (T.indicator G)) β w :=
  tri_fourierInv_indicator_eq (G := G) (β := β) (w := w) (hG := hG) (hh := hh) (T := T) (hTm := hTm) (hT := hT)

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

example {β W : R3 → ℂ} (hβ : Integrable β) (hW : Integrable W)
    (ξ : R3) :
    𝓕 (fun x => conj (β x) * 𝓕⁻ W x) ξ = ∫ ζ, W ζ * conj (𝓕 β (ζ - ξ)) :=
  fourier_conj_mul_fourierInv (β := β) (W := W) (hβ := hβ) (hW := hW) (ξ := ξ)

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

end MathlibExt.Analysis.Scattering.HabermanAvgPieceII3D
