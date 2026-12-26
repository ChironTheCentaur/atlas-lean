/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseBernstein3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal LineDeriv SchwartzMap

/-! Statement freeze for MS3d-P0 (Bernstein for the dilated Schwartz kernel). -/

example (N : ℝ) (κ : R3 → ℂ) (z : R3) : dil N κ z = (N ^ 3) • κ (N • z) := rfl

example (κ : R3 → ℂ) {N : ℝ} (hN : 0 < N) : ∫ z, ‖dil N κ z‖ = ∫ z, ‖κ z‖ :=
  integral_norm_dil κ hN

example (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ} (hf : Integrable f) (a v : R3) :
    fderiv ℝ (convK (dil N κ) f) a v = N * convK (dil N ⇑(∂_{v} κ : 𝓢(R3, ℂ))) f a :=
  fderiv_convK_dil_apply κ hN hf a v

example (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (σ : ℝ) (v : R3) :
    slobD σ (fun a => fderiv ℝ (convK (dil N κ) f) a v) ≤
      ENNReal.ofReal N ^ (3 : ℝ) *
        (ENNReal.ofReal (∫ z, ‖(∂_{v} κ : 𝓢(R3, ℂ)) z‖) ^ (3 : ℝ) * slobD σ f) :=
  slobD_fderiv_convK_dil_le κ hN hf hfm σ v

example (κ : 𝓢(R3, ℂ)) {N : ℝ} (hN : 0 < N) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (v : R3) :
    ∫⁻ a, ‖fderiv ℝ (convK (dil N κ) f) a v‖ₑ ^ (3 : ℝ) ≤
      ENNReal.ofReal N ^ (3 : ℝ) *
        (ENNReal.ofReal (∫ z, ‖(∂_{v} κ : 𝓢(R3, ℂ)) z‖) ^ (3 : ℝ) * ∫⁻ a, ‖f a‖ₑ ^ (3 : ℝ)) :=
  lintegral_fderiv_convK_dil_le κ hN hf hfm v
