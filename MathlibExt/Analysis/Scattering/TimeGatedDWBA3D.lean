/-
Copyright (c) 2026 Skyler Niedzielski (GitHub: ChironTheCentaur). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Skyler Niedzielski
-/
module

public import MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D
public import MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D

/-!
# The time gate and the distorted-wave (beyond-Born) remainder of `#1429`

`TimeGatedBornKirchhoff3D` suppresses an echo whose data are a superposition of delays. In a
lossy, inhomogeneous background (`#1429`) the data are not of that form, so that suppression
does not carry over. What does carry over is that the gate is a bounded linear map on band
data: a per-frequency model error of size `ε` passes the gate with gain at most `√(π/a)`, the
same scale as the main-lobe gain `≥ √(π/a) - √(2π/a) e^{-aβ²/2}`. So the gate neither
suppresses nor amplifies the beyond-first-order distorted-wave remainder.

## Main results

* `norm_gatedOutput_le_of_bound`: `‖d‖ ≤ M` on the band ⇒ `‖gate d‖ ≤ √(π/a) M`.
* `gatedOutput_sub`: the gate is additive on interval-integrable band data.
* `gated_dwba_remainder_le`: with `‖T_k‖ ≤ ρ < 1`, `‖u_k‖ ≤ N` and a measurement functional
  `‖ℓ_k‖ ≤ Λ` at every band wavenumber, the gated full distorted-wave data and the gated
  first-order (distorted Born) data differ by at most `√(π/a) · Λ · ρ²/(1-ρ) · N`, using
  `#1429`'s `dwba_first_order_truncation_le`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.TimeGatedDWBA3D

open MeasureTheory _root_.Complex Real Set
open MathlibExt.Analysis.Scattering.TimeGatedBornKirchhoff3D
open MathlibExt.Analysis.Scattering.DistortedWaveBornStability3D

lemma norm_window_mul_le (a kc t u : ℝ) (z : ℂ) :
    ‖((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * (z * cexp (-(2 * (kc + u) * t) * I))‖ =
      Real.exp (-a * u ^ 2) * ‖z‖ := by
  have h : (-(2 * (kc + u) * t) * I : ℂ) = ((-(2 * (kc + u) * t) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [norm_mul, norm_mul, h, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

/-- **The gate is bounded**: band data of size `≤ M` pass with gain at most `√(π/a)`. -/
theorem norm_gatedOutput_le_of_bound {a : ℝ} (ha : 0 < a) (kc : ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (t : ℝ) {d : ℝ → ℂ} {M : ℝ} (hM : 0 ≤ M) (hd : ∀ u ∈ Icc (-β) β, ‖d (kc + u)‖ ≤ M) :
    ‖gatedOutput a kc β t d‖ ≤ √(π / a) * M := by
  have hg : Integrable (fun u : ℝ => M * Real.exp (-a * u ^ 2)) :=
    (integrable_exp_neg_mul_sq ha).const_mul M
  unfold gatedOutput
  refine (intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    (Filter.Eventually.of_forall fun u hu => ?_) hg.intervalIntegrable).trans ?_
  · rw [norm_window_mul_le]
    rw [mul_comm M]
    exact mul_le_mul_of_nonneg_left (hd u ⟨hu.1.le, hu.2⟩) (Real.exp_pos _).le
  · rw [intervalIntegral.integral_of_le (by linarith)]
    calc ∫ u in Ioc (-β) β, M * Real.exp (-a * u ^ 2)
        ≤ ∫ u, M * Real.exp (-a * u ^ 2) :=
          setIntegral_le_integral hg (Filter.Eventually.of_forall fun u => by positivity)
      _ = √(π / a) * M := by rw [integral_const_mul, integral_gaussian, mul_comm]

lemma intervalIntegrable_gate_integrand (a kc t : ℝ) {β : ℝ} {d : ℝ → ℂ}
    (hd : IntervalIntegrable (fun u => d (kc + u)) volume (-β) β) :
    IntervalIntegrable (fun u : ℝ => ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) *
      (d (kc + u) * cexp (-(2 * (kc + u) * t) * I))) volume (-β) β := by
  have hc : Continuous fun u : ℝ =>
      ((Real.exp (-a * u ^ 2) : ℝ) : ℂ) * cexp (-(2 * (kc + u) * t) * I) := by fun_prop
  have := hd.continuousOn_mul hc.continuousOn
  refine this.congr fun u _ => ?_
  ring

/-- The gate is additive on interval-integrable band data. -/
theorem gatedOutput_sub (a kc : ℝ) {β : ℝ} (t : ℝ) {d₁ d₂ : ℝ → ℂ}
    (h₁ : IntervalIntegrable (fun u => d₁ (kc + u)) volume (-β) β)
    (h₂ : IntervalIntegrable (fun u => d₂ (kc + u)) volume (-β) β) :
    gatedOutput a kc β t d₁ - gatedOutput a kc β t d₂ =
      gatedOutput a kc β t (fun k => d₁ k - d₂ k) := by
  unfold gatedOutput
  rw [← intervalIntegral.integral_sub (intervalIntegrable_gate_integrand a kc t h₁)
    (intervalIntegrable_gate_integrand a kc t h₂)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only; ring

/-- **Gated distorted-wave remainder (`#1429`).** At every band wavenumber `k = k_c + u` let
`T k` be the distorted-wave step with `‖T k‖ ≤ ρ < 1`, `u_bg k` the background field with
`‖u_bg k‖ ≤ N`, and `ℓ k` the measurement functional with `‖ℓ k‖ ≤ Λ`. The gated full
scattered data `ℓ (dwbaSol T u_bg - u_bg)` and the gated first-order data `ℓ (T u_bg)` differ by
at most `√(π/a) · Λ · (ρ² / (1 - ρ)) · N`. -/
theorem gated_dwba_remainder_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (T : ℝ → E →L[ℂ] E) (u_bg : ℝ → E) (ℓ : ℝ → E →L[ℂ] ℂ)
    {ρ N Λ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hN : 0 ≤ N) (hΛ : 0 ≤ Λ)
    {a : ℝ} (ha : 0 < a) (kc : ℝ) {β : ℝ} (hβ : 0 ≤ β) (t : ℝ)
    (hT : ∀ u ∈ Icc (-β) β, ‖T (kc + u)‖ ≤ ρ) (hu : ∀ u ∈ Icc (-β) β, ‖u_bg (kc + u)‖ ≤ N)
    (hℓ : ∀ u ∈ Icc (-β) β, ‖ℓ (kc + u)‖ ≤ Λ)
    (hfull : IntervalIntegrable
      (fun u => ℓ (kc + u) (dwbaSol (T (kc + u)) (u_bg (kc + u)) - u_bg (kc + u))) volume (-β) β)
    (hborn : IntervalIntegrable (fun u => ℓ (kc + u) (T (kc + u) (u_bg (kc + u)))) volume (-β) β) :
    ‖gatedOutput a kc β t (fun k => ℓ k (dwbaSol (T k) (u_bg k) - u_bg k)) -
        gatedOutput a kc β t (fun k => ℓ k (T k (u_bg k)))‖ ≤
      √(π / a) * (Λ * (ρ ^ 2 / (1 - ρ) * N)) := by
  rw [gatedOutput_sub a kc t hfull hborn]
  have hc : 0 ≤ ρ ^ 2 / (1 - ρ) := div_nonneg (sq_nonneg _) (by linarith)
  refine norm_gatedOutput_le_of_bound ha kc hβ t (by positivity) fun u hu' => ?_
  have hrem := dwba_first_order_truncation_le (T (kc + u)) hρ0 hρ1 (hT u hu') (u_bg (kc + u))
  rw [← map_sub]
  calc ‖ℓ (kc + u) (dwbaSol (T (kc + u)) (u_bg (kc + u)) - u_bg (kc + u) -
          T (kc + u) (u_bg (kc + u)))‖
      ≤ ‖ℓ (kc + u)‖ * ‖dwbaSol (T (kc + u)) (u_bg (kc + u)) - u_bg (kc + u) -
          T (kc + u) (u_bg (kc + u))‖ := (ℓ (kc + u)).le_opNorm _
    _ ≤ Λ * (ρ ^ 2 / (1 - ρ) * N) :=
        mul_le_mul (hℓ u hu') (hrem.trans (mul_le_mul_of_nonneg_left (hu u hu') hc))
          (norm_nonneg _) hΛ

end MathlibExt.Analysis.Scattering.TimeGatedDWBA3D
