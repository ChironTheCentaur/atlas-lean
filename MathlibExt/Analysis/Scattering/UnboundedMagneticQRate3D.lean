/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

/-!
# Unbounded magnetic stability, q step, rung Q6e: ball, tail and rate for `q`

PAPER_STEP §4.2. With `q̂ = ĝ₀ + ∑ⱼ 2πi kⱼ ĝⱼ` (the transform in `qHm1Sq`):

* `HabStep6Bound`: the q step's output, one bad set of frames of Haar mass `≤ β`, off which
  `|q̂(r U e₃)| ≤ η` for every `0 < r ≤ ρ` (the frame form of the q identity, Q6a).
* `lintegral_closedBall_qHat_le`: with `|q̂| ≤ K` on the ball,
  `∫_{|k| ≤ ρ} |q̂|² ≤ (4π/3) ρ³ (η² + K² β)` (fibre average, `lintegral_rot_apply'`).
* `qHm1_integrand_le`: `|q̂|²/(1 + 4π²|k|²) ≤ 2 (|ĝ₀|² + ∑ⱼ |ĝⱼ|²)`, so the tail is
  `≤ 2 ρ^{-2s} B` under `∫ |k|^{2s} (|ĝ₀|² + ∑ |ĝⱼ|²) ≤ B`.
* `qHm1Sq_le_ball_tail` and the rate `habQRate`: with `ρ = T^b` and
  `η² + K² β ≤ C₃ T^{-c}`, `‖q‖_{H^{-1}} ≤ ((4π/3) C₃ + 2B)^{1/2} T^{-θ₂}`,
  `θ₂ = min(c − 3b, 2sb)/2 > 0` when `0 < b`, `3b < c`, `0 < s`.

`HabStep6Bound`, `K` and `B` are hypotheses here: the q identity (Q6a), Step 0 with a small
A-part (Q6c) and the moment bound (MS8 G5b) supply them in the final wiring.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

open MeasureTheory Set Real
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `q̂ = ĝ₀ + ∑ⱼ 2πi kⱼ ĝⱼ`, the transform of `q = g₀ + ∑ⱼ ∂ⱼ gⱼ` (as in `qHm1Sq`). -/
def qHat (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (k : R3) : ℂ :=
  𝓕 g0 k + ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k

theorem qHm1Sq_eq (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) :
    qHm1Sq g0 g = ∫⁻ k, ‖qHat g0 g k‖ₑ ^ 2 / ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2) := rfl

/-- **The q step's output** (PAPER_STEP Step 6): one bad set of frames of Haar mass `≤ β`, off
which `|q̂(r U e₃)| ≤ η` for every `0 < r ≤ ρ`. -/
def HabStep6Bound (qh : R3 → ℂ) (ρ η β : ℝ) : Prop :=
  ∃ Bad : Set Rot, MeasurableSet Bad ∧ rotRho Bad ≤ ENNReal.ofReal β ∧
    ∀ r ∈ Ioc 0 ρ, ∀ U ∉ Bad, ‖qh (r • rotU U (bv 2))‖ ≤ η

/-- **The ball bound for `q̂`**: `∫_{|k| ≤ ρ} |q̂|² ≤ (4π/3) ρ³ (η² + K² β)`. -/
theorem lintegral_closedBall_qHat_le {qh : R3 → ℂ} (hq : Measurable qh) {K ρ η β : ℝ}
    (hK : ∀ k ∈ Metric.closedBall (0 : R3) ρ, ‖qh k‖ ≤ K) (hρ : 0 ≤ ρ)
    (hstep : HabStep6Bound qh ρ η β) :
    ∫⁻ k in Metric.closedBall (0 : R3) ρ, ‖qh k‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * π / 3 * ρ ^ 3) * (ENNReal.ofReal (η ^ 2) +
        ENNReal.ofReal (K ^ 2) * ENNReal.ofReal β) := by
  obtain ⟨Bad, hBad, hmass, hgood⟩ := hstep
  have hG : Measurable fun k => ‖qh k‖ₑ ^ 2 := hq.eNorm.pow_const 2
  refine lintegral_closedBall_le hG hρ fun r hr => ?_
  have hn : ‖r • bv 2‖ = r := by rw [norm_smul, norm_bv, mul_one, Real.norm_of_nonneg hr.1.le]
  rw [← hn, ← lintegral_rot_apply' _ hG]
  simp_rw [map_smul]
  rw [← lintegral_add_compl _ hBad, add_comm]
  gcongr
  · calc ∫⁻ U in Badᶜ, ‖qh (r • rotU U (bv 2))‖ₑ ^ 2 ∂rotRho
          ≤ ∫⁻ _ in Badᶜ, ENNReal.ofReal (η ^ 2) ∂rotRho :=
          setLIntegral_mono measurable_const fun U hU => by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hgood r hr U hU) 2)
      _ ≤ ENNReal.ofReal (η ^ 2) := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right' prob_le_one
  · calc ∫⁻ U in Bad, ‖qh (r • rotU U (bv 2))‖ₑ ^ 2 ∂rotRho
          ≤ ∫⁻ _ in Bad, ENNReal.ofReal (K ^ 2) ∂rotRho :=
          setLIntegral_mono measurable_const fun U _ => by
            rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
            refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hK _ ?_) 2)
            rw [Metric.mem_closedBall, dist_zero_right, norm_smul, LinearIsometryEquiv.norm_map,
              norm_bv, mul_one, Real.norm_of_nonneg hr.1.le]
            exact hr.2
      _ ≤ _ := by rw [setLIntegral_const]; gcongr

/-- `|q̂(k)|² ≤ 2 (1 + 4π²|k|²) (|ĝ₀(k)|² + ∑ⱼ |ĝⱼ(k)|²)`. -/
theorem norm_qHat_sq_le (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (k : R3) :
    ‖qHat g0 g k‖ ^ 2 ≤
      2 * (1 + 4 * π ^ 2 * ‖k‖ ^ 2) * (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2) := by
  set a := 𝓕 g0 k
  set S := ∑ j, ‖𝓕 (g j) k‖ ^ 2
  set b := ∑ j, 2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k
  have hb : ‖b‖ ≤ ∑ j, (2 * π * |k j|) * ‖𝓕 (g j) k‖ := by
    refine (norm_sum_le Finset.univ fun j =>
      2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k).trans
        (le_of_eq (Finset.sum_congr rfl fun j _ => ?_))
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg pi_pos.le, Real.norm_eq_abs]
    ring
  have hcs : (∑ j, (2 * π * |k j|) * ‖𝓕 (g j) k‖) ^ 2 ≤ 4 * π ^ 2 * ‖k‖ ^ 2 * S := by
    have hk2 : ∑ j : Fin 3, (2 * π * |k j|) ^ 2 = 4 * π ^ 2 * ‖k‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [mul_pow, mul_pow, sq_abs]; ring
    refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => 2 * π * |k j|)
      (fun j => ‖𝓕 (g j) k‖)).trans (le_of_eq ?_)
    rw [hk2]
  have hb2 : ‖b‖ ^ 2 ≤ 4 * π ^ 2 * ‖k‖ ^ 2 * S :=
    (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans hcs
  have hab : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have := norm_add_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖),
      pow_le_pow_left₀ (norm_nonneg _) this 2]
  have hS : 0 ≤ S := by positivity
  have hk : 0 ≤ 4 * π ^ 2 * ‖k‖ ^ 2 := by positivity
  calc ‖qHat g0 g k‖ ^ 2 = ‖a + b‖ ^ 2 := rfl
    _ ≤ 2 * ‖a‖ ^ 2 + 2 * (4 * π ^ 2 * ‖k‖ ^ 2 * S) := by linarith
    _ ≤ _ := by nlinarith [sq_nonneg ‖a‖]

/-- **The `H^{-1}` integrand**: `|q̂|²/(1 + 4π²|k|²) ≤ 2 (|ĝ₀|² + ∑ⱼ |ĝⱼ|²)`. -/
theorem qHm1_integrand_le (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (k : R3) :
    ‖qHat g0 g k‖ₑ ^ 2 / ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2) ≤
      ENNReal.ofReal (2 * (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2)) := by
  have hd : 0 < 1 + 4 * π ^ 2 * ‖k‖ ^ 2 := by positivity
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos hd]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ hd]
  have := norm_qHat_sq_le g0 g k
  linarith

theorem qHm1_integrand_le_sq (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (k : R3) :
    ‖qHat g0 g k‖ₑ ^ 2 / ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2) ≤ ‖qHat g0 g k‖ₑ ^ 2 := by
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2) :=
    ENNReal.one_le_ofReal.2 (by nlinarith [sq_nonneg ‖k‖, pi_pos])
  exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le h1)

/-- **The tail**: under `∫ |k|^{2s} (|ĝ₀|² + ∑ |ĝⱼ|²) ≤ B`,
`∫_{|k| > ρ} |q̂|²/(1 + 4π²|k|²) ≤ 2 ρ^{-2s} B`. -/
theorem lintegral_tail_qHm1_le (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) {ρ s B : ℝ} (hρ : 0 < ρ)
    (hs : 0 ≤ s)
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ,
        ‖qHat g0 g k‖ₑ ^ 2 / ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2) ≤
      ENNReal.ofReal (2 * ρ ^ (-(2 * s))) * ENNReal.ofReal B := by
  calc ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ,
        ‖qHat g0 g k‖ₑ ^ 2 / ENNReal.ofReal (1 + 4 * π ^ 2 * ‖k‖ ^ 2)
      ≤ ∫⁻ k in (Metric.closedBall (0 : R3) ρ)ᶜ, ENNReal.ofReal (2 * ρ ^ (-(2 * s))) *
          (ENNReal.ofReal (‖k‖ ^ (2 * s)) *
            ENNReal.ofReal (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2)) := by
        refine setLIntegral_mono' Metric.isClosed_closedBall.measurableSet.compl fun k hk => ?_
        have hk' : ρ < ‖k‖ := by simpa using hk
        refine (qHm1_integrand_le g0 g k).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 1 ≤ ρ ^ (-(2 * s)) * ‖k‖ ^ (2 * s) := by
          rw [Real.rpow_neg hρ.le, ← Real.inv_rpow hρ.le, ← Real.mul_rpow (by positivity)
            (norm_nonneg _)]
          exact Real.one_le_rpow (by rw [inv_mul_eq_div, one_le_div hρ]; exact hk'.le)
            (by positivity)
        have hS : 0 ≤ ‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2 := by positivity
        nlinarith
    _ ≤ ∫⁻ k, ENNReal.ofReal (2 * ρ ^ (-(2 * s))) *
          (ENNReal.ofReal (‖k‖ ^ (2 * s)) *
            ENNReal.ofReal (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2)) :=
        setLIntegral_le_lintegral _ _
    _ ≤ _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        gcongr

/-- **Ball plus tail for `q`**:
`‖q‖²_{H^{-1}} ≤ (4π/3) ρ³ (η² + K² β) + 2 ρ^{-2s} B`. -/
theorem qHm1Sq_le_ball_tail (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (hq : Measurable (qHat g0 g)) {K ρ η β s B : ℝ}
    (hK : ∀ k ∈ Metric.closedBall (0 : R3) ρ, ‖qHat g0 g k‖ ≤ K) (hρ : 0 < ρ)
    (hβ : 0 ≤ β) (hs : 0 ≤ s) (hB0 : 0 ≤ B) (hstep : HabStep6Bound (qHat g0 g) ρ η β)
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    qHm1Sq g0 g ≤ ENNReal.ofReal (4 * π / 3 * ρ ^ 3 * (η ^ 2 + K ^ 2 * β) +
      2 * ρ ^ (-(2 * s)) * B) := by
  rw [qHm1Sq_eq]
  have hb : MeasurableSet (Metric.closedBall (0 : R3) ρ) :=
    Metric.isClosed_closedBall.measurableSet
  rw [← lintegral_add_compl _ hb, ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 4 * π / 3 * ρ ^ 3 by positivity),
    ENNReal.ofReal_mul (show 0 ≤ 2 * ρ ^ (-(2 * s)) by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg K)]
  refine add_le_add ?_ (lintegral_tail_qHm1_le g0 g hρ hs hB)
  exact (setLIntegral_mono' hb fun k _ => qHm1_integrand_le_sq g0 g k).trans
    (lintegral_closedBall_qHat_le hq hK hρ.le hstep)

/-- `θ₂ = (1/2) min(c − 3b, 2sb)`. -/
def habTheta2 (b c s : ℝ) : ℝ := 1 / 2 * min (c - 3 * b) (2 * s * b)

theorem habTheta2_pos {b c s : ℝ} (hb : 0 < b) (hbc : 3 * b < c) (hs : 0 < s) :
    0 < habTheta2 b c s := by
  unfold habTheta2
  exact mul_pos (by norm_num) (lt_min (by linarith) (by positivity))

/-- **The q rate (PAPER_STEP §4.2)**: for `T ≥ 1`, `ρ = T^b` and the q step's output with
`η² + K² β ≤ C₃ T^{-c}`, `‖q‖_{H^{-1}} ≤ ((4π/3) C₃ + 2B)^{1/2} T^{-θ₂}`. -/
theorem habQRate (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (hq : Measurable (qHat g0 g))
    {b c s C3 K B T η β : ℝ} (hs : 0 ≤ s) (hC3 : 0 ≤ C3) (hB0 : 0 ≤ B)
    (hT : 1 ≤ T) (hβ0 : 0 ≤ β)
    (hK : ∀ k ∈ Metric.closedBall (0 : R3) (T ^ b), ‖qHat g0 g k‖ ≤ K)
    (hstep : HabStep6Bound (qHat g0 g) (T ^ b) η β)
    (hηβ : η ^ 2 + K ^ 2 * β ≤ C3 * T ^ (-c))
    (hB : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (‖𝓕 g0 k‖ ^ 2 + ∑ j, ‖𝓕 (g j) k‖ ^ 2) ≤ ENNReal.ofReal B) :
    qHm1Sq g0 g ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt (4 * π / 3 * C3 + 2 * B) * T ^ (-habTheta2 b c s)) := by
  have hT0 : 0 < T := lt_of_lt_of_le one_pos hT
  set θ := habTheta2 b c s with hθdef
  have h2θ : 2 * θ = min (c - 3 * b) (2 * s * b) := by rw [hθdef, habTheta2]; ring
  have e1 : 3 * b + -c ≤ -(2 * θ) := by rw [h2θ]; linarith [min_le_left (c - 3 * b) (2 * s * b)]
  have e2 : b * (-(2 * s)) ≤ -(2 * θ) := by
    rw [h2θ]; linarith [min_le_right (c - 3 * b) (2 * s * b)]
  have hm : ∀ x y : ℝ, x ≤ y → T ^ x ≤ T ^ y := fun x y h => Real.rpow_le_rpow_of_exponent_le hT h
  have hc : ∀ x y : ℝ, (T ^ x) ^ y = T ^ (x * y) := fun x y => (Real.rpow_mul hT0.le x y).symm
  have h3 : (T ^ b) ^ 3 = T ^ (3 * b) := by rw [← Real.rpow_natCast, hc]; ring_nf
  set P := T ^ (-(2 * θ))
  have hK2 : 0 ≤ η ^ 2 + K ^ 2 * β := by positivity
  have hball : 4 * π / 3 * (T ^ b) ^ 3 * (η ^ 2 + K ^ 2 * β) ≤ 4 * π / 3 * C3 * P := by
    rw [h3, mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc T ^ (3 * b) * (η ^ 2 + K ^ 2 * β) ≤ T ^ (3 * b) * (C3 * T ^ (-c)) := by gcongr
      _ = C3 * T ^ (3 * b + -c) := by rw [Real.rpow_add hT0]; ring
      _ ≤ C3 * P := by gcongr; exact hm _ _ e1
  have htail : 2 * (T ^ b) ^ (-(2 * s)) * B ≤ 2 * B * P := by
    rw [hc]
    calc 2 * T ^ (b * -(2 * s)) * B = 2 * B * T ^ (b * -(2 * s)) := by ring
      _ ≤ 2 * B * P := by gcongr; exact hm _ _ e2
  have hmain := qHm1Sq_le_ball_tail g0 g hq hK (Real.rpow_pos_of_pos hT0 b) hβ0 hs hB0
    hstep hB
  calc qHm1Sq g0 g ^ (1 / 2 : ℝ)
      ≤ ENNReal.ofReal ((4 * π / 3 * C3 + 2 * B) * P) ^ (1 / 2 : ℝ) := by
        gcongr
        refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
        nlinarith
    _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
          Real.mul_rpow (by positivity) (by positivity), ← Real.sqrt_eq_rpow,
          ← Real.rpow_mul hT0.le]
        congr 3; ring

/-- **`q̂` on the ball**: `|q̂(k)| ≤ ‖g₀‖₁ + 2π|k| ∑ⱼ ‖gⱼ‖₁`, so `|q̂| ≤ ‖g₀‖₁ + 2πρ ∑ⱼ ‖gⱼ‖₁`
on `|k| ≤ ρ` (Haberman's `|q̂(k)| ≤ C(1 + ρ)M`). -/
theorem norm_qHat_le (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (k : R3) :
    ‖qHat g0 g k‖ ≤ (∫ x, ‖g0 x‖) + 2 * π * ‖k‖ * ∑ j, ∫ x, ‖g j x‖ := by
  refine (norm_add_le _ _).trans (add_le_add (Real.norm_fourier_le_integral_norm g0 k) ?_)
  refine (norm_sum_le Finset.univ fun j =>
      2 * (Real.pi : ℂ) * Complex.I * (k j : ℂ) * 𝓕 (g j) k).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Complex.norm_real, Complex.norm_ofNat, Real.norm_of_nonneg pi_pos.le, mul_one]
  have hkj : ‖k j‖ ≤ ‖k‖ := by
    exact PiLp.norm_apply_le k j
  gcongr
  exact Real.norm_fourier_le_integral_norm (g j) k

theorem norm_qHat_le_of_mem_ball (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) {ρ : ℝ} {k : R3}
    (hk : k ∈ Metric.closedBall (0 : R3) ρ) :
    ‖qHat g0 g k‖ ≤ (∫ x, ‖g0 x‖) + 2 * π * ρ * ∑ j, ∫ x, ‖g j x‖ := by
  refine (norm_qHat_le g0 g k).trans ?_
  have hk' : ‖k‖ ≤ ρ := by simpa using hk
  have h0 : 0 ≤ ∑ j, ∫ x, ‖g j x‖ :=
    Finset.sum_nonneg fun j _ => integral_nonneg fun x => norm_nonneg _
  gcongr

end MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
