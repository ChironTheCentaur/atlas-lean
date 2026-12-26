/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszLp3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap

/-! Statement freeze for MS8a-G0b(1) (`L³` part and full `slobNorm` bound of the dyadic sums). -/

example (s : ℝ) (f : R3 → ℂ) :
    slobNorm s f = eLpNorm f 3 volume +
      (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := rfl

example (K : 𝓢(R3, ℂ)) (S : Finset ℤ) (f : R3 → ℂ) :
    rzT K S f = fun a => ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a := rfl

example (K : 𝓢(R3, ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) : rzLC K σ R ≠ ⊤ :=
  rzLC_ne_top K hσ0 hσ1 R

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) {R : ℝ}
    (hsupp : ∀ x, R < ‖x‖ → f x = 0) :
    slobNorm σ (rzT K S f) ≤ rzLC K σ R * slobNorm σ f :=
  slobNorm_rzT_le K hK0 hσ0 hσ1 S hf hfm hsupp

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (f : R3 → ℂ), Integrable f → Measurable f →
      (∀ x, R < ‖x‖ → f x = 0) → slobNorm σ (rzT K S f) ≤ C * slobNorm σ f :=
  exists_slobNorm_rzT_le K hK0 hσ0 hσ1 R

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    eLpNorm (rzT K S f) 3 volume ≤ rzMinC 2 σ * (rzQ1 K σ f + rzQ2 K f) :=
  eLpNorm_rzT_le K hK0 hσ0 hσ1 S hf hfm
