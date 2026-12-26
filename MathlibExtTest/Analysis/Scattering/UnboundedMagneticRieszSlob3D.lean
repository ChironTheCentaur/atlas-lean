/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticRieszSlob3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal SchwartzMap

/-! Statement freeze for MS8a-G0 (dyadic sums of a mean-zero Schwartz kernel in `W^{σ,3}`). -/

example (K : 𝓢(R3, ℂ)) (S : Finset ℤ) (f : R3 → ℂ) :
    rzT K S f = fun a => ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a := rfl

example (f : R3 → ℂ) (z : R3) : trD f z = ∫⁻ a, ‖f (a - z) - f a‖ₑ ^ (3 : ℝ) := rfl

example (σ : ℝ) (f : R3 → ℂ) :
    slobD σ f = ∫⁻ a, ∫⁻ b, ‖f a - f b‖ₑ ^ (3 : ℝ) / ‖a - b‖ₑ ^ (3 + 3 * σ) := rfl

example {f : R3 → ℂ} (hf : Measurable f) (σ : ℝ) :
    slobD σ f = ∫⁻ z, trD f z / ‖z‖ₑ ^ (3 + 3 * σ) :=
  slobD_eq_lintegral_trD hf σ

example (K : 𝓢(R3, ℂ)) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) : rzC K σ ≠ ⊤ :=
  rzC_ne_top K hσ0 hσ1

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (S : Finset ℤ) {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) :
    slobD σ (rzT K S f) ≤ rzC K σ * slobD σ f :=
  slobD_rzT_le K hK0 hσ0 hσ1 S hf hfm

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (S : Finset ℤ) (f : R3 → ℂ), Integrable f → Measurable f →
      slobD σ (fun a => ∑ k ∈ S, convK (dil ((2 : ℝ) ^ k) K) f a) ≤ C * slobD σ f :=
  exists_slobD_rzT_le K hK0 hσ0 hσ1

example (K : 𝓢(R3, ℂ)) (hK0 : ∫ z, K z = 0) {N : ℝ} (hN : 0 < N)
    {f : R3 → ℂ} (hf : Integrable f) (hfm : Measurable f) (h : R3) :
    trD (convK (dil N K) f) h ≤ 27 * ENNReal.ofReal (min 1 (N * ‖h‖)) ^ (3 : ℝ) *
      (rzM K ^ (2 : ℝ) * ∫⁻ z, rzWd K N z * trD f z) :=
  trD_convK_dil_le K hK0 hN hf hfm h
