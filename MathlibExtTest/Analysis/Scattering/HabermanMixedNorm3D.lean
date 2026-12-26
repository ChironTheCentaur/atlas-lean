/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanMixedNorm3D

open MeasureTheory
open scoped ENNReal
open Real FourierTransform

namespace MathlibExt.Analysis.Scattering.HabermanMixedNorm3D

/-! Statement freeze (restated signatures) and axiom audit, generated from the source by twin.py. -/

example {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2)
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConv (scaleK μ l k1 k2) H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 A * mixLpq 2 (2 / (1 - σ)) G :=
  box_bernstein (E₁ := E₁) (E₂ := E₂) (σ := σ) (hσ0 := hσ0) (hσ1 := hσ1) (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (H := H) (A := A) (G := G) (hHAG := hHAG) (hH := hH) (hA := hA) (hG := hG)

example {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    (V : R3 ≃ₗᵢ[ℝ] R3) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Measurable k1) (hk2 : Measurable k2)
    {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConvF V (scaleK μ l k1 k2) H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      boxConst (1 - σ / 2)⁻¹ (σ / 2)⁻¹ k1 k2 * ENNReal.ofReal (μ * l) ^ (1 / 2 - σ / 2) *
        mixLinf 2 (A ∘ V) * mixLpq 2 (2 / (1 - σ)) (G ∘ V) :=
  box_bernstein_frame (E₁ := E₁) (E₂ := E₂) (V := V) (σ := σ) (hσ0 := hσ0) (hσ1 := hσ1) (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (H := H) (A := A) (G := G) (hHAG := hHAG) (hH := hH) (hA := hA) (hG := hG)

example {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {k1 k2 : ℝ → ℂ}
    (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1) (hk2m : Measurable k2)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv (scaleK μ l k1 k2) f) ξ =
      𝓕 k1 (inner ℝ (ev 0) ξ / μ) * 𝓕 k2 (inner ℝ (ev 1) ξ / l) * 𝓕 f ξ :=
  fourier_planeConv_scaleK (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (hk1m := hk1m) (hk2m := hk2m) (f := f) (hf := hf) (hfm := hfm) (ξ := ξ)

example (V : R3 ≃ₗᵢ[ℝ] R3) {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l)
    {k1 k2 : ℝ → ℂ} (hk1 : Integrable k1) (hk2 : Integrable k2) (hk1m : Measurable k1)
    (hk2m : Measurable k2) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConvF V (scaleK μ l k1 k2) f) ξ =
      𝓕 k1 (inner ℝ (V (ev 0)) ξ / μ) * 𝓕 k2 (inner ℝ (V (ev 1)) ξ / l) * 𝓕 f ξ :=
  fourier_planeConvF_scaleK (V := V) (μ := μ) (l := l) (hμ := hμ) (hl := hl) (k1 := k1) (k2 := k2) (hk1 := hk1) (hk2 := hk2) (hk1m := hk1m) (hk2m := hk2m) (f := f) (hf := hf) (hfm := hfm) (ξ := ξ)

example {p q : ℝ} (hp : 0 ≤ p) (hp2 : p ≤ 2) (hq : 0 < q)
    (k1 k2 : SchwartzMap ℝ ℂ) : boxConst p q k1 k2 ≠ ⊤ :=
  boxConst_schwartz_ne_top (p := p) (q := q) (hp := hp) (hp2 := hp2) (hq := hq) (k1 := k1) (k2 := k2)

example {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedAddCommGroup E₂]
    {p q r : ℝ} (hpq : p.HolderConjugate q) (hp2 : p ≤ 2) (hpr : Real.HolderTriple 2 r p)
    {K : ℝ × ℝ → ℂ} {H : R3 → ℂ} {A : R3 → E₁} {G : R3 → E₂}
    (hHAG : ∀ x, ‖H x‖ₑ ≤ ‖A x‖ₑ * ‖G x‖ₑ) (hK : Measurable K) (hH : Measurable H)
    (hA : Measurable fun x => ‖A x‖ₑ) (hG : Measurable fun x => ‖G x‖ₑ) :
    (∫⁻ x, ‖planeConv K H x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      (((∫⁻ y, ‖K y‖ₑ ^ q) ^ (1 / q)) ^ (2 - p) * (∫⁻ y, ‖K y‖ₑ) ^ p) ^ (1 / 2 : ℝ) *
        mixLinf 2 A * mixLpq 2 r G :=
  lintegral_planeConv_le_mix (E₁ := E₁) (E₂ := E₂) (p := p) (q := q) (r := r) (hpq := hpq) (hp2 := hp2) (hpr := hpr) (K := K) (H := H) (A := A) (G := G) (hHAG := hHAG) (hK := hK) (hH := hH) (hA := hA) (hG := hG)

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.ev' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ev

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.pl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.hgt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hgt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.pl_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pl_sub

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.pl_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pl_add

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.measurable_pl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_pl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.psiC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.measurePreserving_psiC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurePreserving_psiC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.hgt_sub_pl_psiC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hgt_sub_pl_psiC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_eq_slices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_eq_slices

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_add_pl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_add_pl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_sub_pl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_sub_pl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.mixLpq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.mixLinf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLinf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.mixLpq_self' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_self

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.mixLpq_self_eLpNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixLpq_self_eLpNorm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_rpow_le_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_rpow_le_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.planeConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planeConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.enorm_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enorm_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.enorm_planeConv_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms enorm_planeConv_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_mul_le_weighted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_mul_le_weighted

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.measurable_planeConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_planeConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_two_planeConv_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_two_planeConv_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.measurable_sliceP_hgt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_sliceP_hgt

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.sliceP_le_mixLinf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sliceP_le_mixLinf

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_planeConv_le_mix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_planeConv_le_mix

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_comp_mul_left_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_comp_mul_left_pos

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_scale1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_scale1

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.scaleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scaleK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.measurable_scaleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurable_scaleK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_scaleK_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_scaleK_rpow

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.boxConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxConst

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_planeConv_scaleK_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_planeConv_scaleK_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.box_bernstein' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms box_bernstein

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.fourier_planeConv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_planeConv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.inner_pl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_pl

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.integral_fourierChar_scale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integral_fourierChar_scale

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.fourier_planeConv_scaleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_planeConv_scaleK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_rpow_ne_top_schwartz' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_rpow_ne_top_schwartz

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.boxConst_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxConst_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.boxConst_schwartz_ne_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxConst_schwartz_ne_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.planeConvF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planeConvF

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.planeConvF_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms planeConvF_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.lintegral_comp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lintegral_comp_symm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.box_bernstein_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms box_bernstein_frame

/--
info: 'MathlibExt.Analysis.Scattering.HabermanMixedNorm3D.fourier_planeConvF_scaleK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fourier_planeConvF_scaleK

end MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
