/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeCurl3D

open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D MeasureTheory Metric
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open scoped ENNReal ContDiff FourierTransform

/-! Statement freeze for MS8-G6b (curl data, `L²` bound and MS7 inputs of `H − ∇ψ`). -/

example {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (j : Fin 3) (k : R3) :
    𝓕 (pd j φ) k = 2 * Real.pi * Complex.I * (k j : ℂ) * 𝓕 φ k :=
  fourier_pd hφ hc j k

example {H : Fin 3 → R3 → ℝ} (hH : ∀ j, Integrable (H j)) {ψ : R3 → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    curlHm1Sq (fun j x => H j x - pdR j ψ x) = curlHm1Sq H :=
  curlHm1Sq_sub_pdR hH hψ hc

example (H : Fin 3 → R3 → ℝ) :
    ∫⁻ ξ, ENNReal.ofReal (habPerpSq (fun l => 𝓕 (fun x => (H l x : ℂ)) ξ) ξ) = curlHm1Sq H :=
  lintegral_habPerpSq_eq_curlHm1Sq H

example : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ H : Fin 3 → R3 → ℝ, (∀ l, Integrable (H l)) →
    (∀ l, MemLp (H l) 2) → (∀ l, Measurable (H l)) → (∀ l x, 1 / 2 < ‖x‖ → H l x = 0) →
      ∀ η : ℝ≥0∞, 0 < η → ∃ S : Finset ℤ,
        ∫⁻ x, ∑ j, ‖((H j x - pdR j (habGaugeR S H) x : ℝ) : ℂ)‖ₑ ^ 2 ≤
          C * (2 * curlHm1Sq H + η) :=
  exists_habGauge_L2_le

example {G : R3 → ℝ} (hG : Integrable G) : Measurable (𝓕 (fun x => (G x : ℂ))) :=
  measurable_fourier_ofReal hG

example (G : Fin 3 → R3 → ℝ) (k : R3) :
    ∑ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ^ 2 ≤ (∑ j, ∫ x, ‖G j x‖) ^ 2 :=
  sum_norm_fourier_sq_le G k

example {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ G : Fin 3 → R3 → ℝ, (∀ j, Measurable (G j)) →
      (∀ j, Integrable (G j)) → (∀ j x, R < ‖x‖ → G j x = 0) →
        ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
            ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (G j x : ℂ)) k‖ ^ 2) ≤
          C * ∑ j, slobNorm s (fun x => (G j x : ℂ)) ^ (2 : ℝ) :=
  exists_lintegral_moment_sum_le hs' hss hs'1 R

example (S : Finset ℤ) {H : Fin 3 → R3 → ℝ} {ρ : ℝ} (hρ : ρ ≤ 4 / 5)
    (hH : ∀ l x, ρ < ‖x‖ → H l x = 0) (j : Fin 3) {x : R3} (hx : 4 / 5 < ‖x‖) :
    H j x - pdR j (habGaugeR S H) x = 0 :=
  sub_pdR_habGaugeR_eq_zero S hρ hH j hx
