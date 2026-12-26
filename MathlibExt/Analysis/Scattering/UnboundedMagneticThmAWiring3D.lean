/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

/-!
# Unbounded magnetic stability, A3: Theorem A from its named open inputs

The final wiring, built now against the agreed shapes of the remaining pieces so that a mismatch
shows up early. `HabThmAInputs` collects, for each pair in the class and each data error
`δ ≤ δ₀ = e^{-T₀}` at `T = log(1/δ)`:

* `CurlPairInput` (A1 + A2 + MS6/MS7 at the potential difference `H = A₁ − A₂`): measurability of
  `Ĥ`, `|Ĥ| ≤ K`, the moment `∫|k|^{2s'}|Ĥ|² ≤ B`, and Step 2's output `HabStep2Bound` at
  `ρ = T^b` with `η ≤ C₁ ρ^{N₀} L^{2N₁} T^{-1/2}`, `β ≤ C₂ (T^{-c₁} + L^{-1})` (the `habCurlRate`
  hypotheses);
* `QPairInput` (the q step from the q identity, Q6a + Q6c + A2): measurability of `q̂`,
  `|q̂| ≤ K_q` on the ball, the moment for `(g₀, g)`, and `HabStep6Bound` at `ρ = T^{b_q}` with
  `η² + K_q² β ≤ C₃ T^{-c}`, `3 b_q < c` (the `habQRate` hypotheses).

`thmA_of_inputs : HabThmAInputs → UnboundedMagStabThmA` is proved here. **Theorem A counts as proved
only once `HabThmAInputs` itself is proved**; until then it is a named open input, not an axiom.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D

open MeasureTheory Set Real
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The A-difference `A₁ − A₂` (real, as in Theorem A's curl half). -/
def hDiff (P₁ P₂ : MagPot) : Fin 3 → R3 → ℝ := fun j x => P₁.A j x - P₂.A j x

/-- The q-representation difference `(g₀₁ − g₀₂, g₁ − g₂)`. -/
def g0Diff (P₁ P₂ : MagPot) : R3 → ℂ := fun x => P₁.g0 x - P₂.g0 x
def gDiff (P₁ P₂ : MagPot) : Fin 3 → R3 → ℂ := fun j x => P₁.g j x - P₂.g j x

/-- **Open input 1 (curl half)**: the hypotheses of `habCurlRate` for one pair at `T`. -/
def CurlPairInput (N0 N1 c1 s C1 C2 K B : ℝ) (P₁ P₂ : MagPot) (T : ℝ) : Prop :=
  (∀ j, Measurable (𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)))) ∧
  (∀ x, ∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) x‖ ^ 2 ≤ K ^ 2) ∧
  (∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) *
      ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ^ 2) ≤ ENNReal.ofReal B) ∧
  ∃ η β : ℝ, 0 ≤ η ∧ 0 ≤ β ∧
    HabStep2Bound (fun j => 𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ))) (T ^ habB N0 N1 c1) η β ∧
    η ≤ C1 * (T ^ habB N0 N1 c1) ^ N0 * (T ^ habA N1) ^ (2 * N1) * T ^ (-(1 / 2 : ℝ)) ∧
    β ≤ C2 * (T ^ (-c1) + (T ^ habA N1) ^ (-1 : ℝ))

/-- **Open input 2 (q half)**: the hypotheses of `habQRate` for one pair at `T`. -/
def QPairInput (bq c s C3 B : ℝ) (P₁ P₂ : MagPot) (T : ℝ) : Prop :=
  Measurable (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) ∧
  (∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s)) * ENNReal.ofReal (‖𝓕 (g0Diff P₁ P₂) k‖ ^ 2 +
      ∑ j, ‖𝓕 (gDiff P₁ P₂ j) k‖ ^ 2) ≤ ENNReal.ofReal B) ∧
  ∃ η β Kq : ℝ, 0 ≤ β ∧
    (∀ k ∈ Metric.closedBall (0 : R3) (T ^ bq), ‖qHat (g0Diff P₁ P₂) (gDiff P₁ P₂) k‖ ≤ Kq) ∧
    HabStep6Bound (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) (T ^ bq) η β ∧
    η ^ 2 + Kq ^ 2 * β ≤ C3 * T ^ (-c)

/-- **The named open inputs of Theorem A**, at `T = κ log(1/δ)` (`0 < κ ≤ 1` chosen by the inputs, so
that the CGO growth `e^{Cτ}`, `τ ≍ T`, is beaten by `δ`), with constants depending only on `s, t, M`. -/
def HabThmAInputs : Prop :=
  ∀ s : ℝ, 1 / 3 < s → s < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ t M : ℝ, 0 < t → t < 1 → 1 ≤ M →
    ∃ κ N0 N1 c1 s₁ C1 C2 K B bq c s₂ C3 Bq T₀ : ℝ, 0 < κ ∧ κ ≤ 1 ∧
      0 ≤ N0 ∧ 0 < N1 ∧ 0 < c1 ∧ 0 < s₁ ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ K ∧ 0 ≤ B ∧
      0 < bq ∧ 3 * bq < c ∧ 0 < s₂ ∧ 0 ≤ C3 ∧ 0 ≤ Bq ∧ 1 ≤ T₀ ∧
      ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      ∀ δ : ℝ, 0 < δ → δ ≤ Real.exp (-(T₀ / κ)) → MagDataErrLe P₁ P₂ δ →
        CurlPairInput N0 N1 c1 s₁ C1 C2 K B P₁ P₂ (κ * Real.log (1 / δ)) ∧
        QPairInput bq c s₂ C3 Bq P₁ P₂ (κ * Real.log (1 / δ))

theorem le_log_one_div {T₀ δ : ℝ} (hδ : 0 < δ) (h : δ ≤ Real.exp (-T₀)) :
    T₀ ≤ Real.log (1 / δ) := by
  rw [one_div, Real.log_inv, le_neg]
  calc Real.log δ ≤ Real.log (Real.exp (-T₀)) := Real.log_le_log hδ h
    _ = -T₀ := Real.log_exp _

/-- `(κ L)^{-θ} ≤ κ^{-Θ} L^{-θ}` for `0 < κ ≤ 1`, `L > 0`, `0 ≤ θ ≤ Θ`. -/
theorem rpow_kappa_le {κ L θ Θ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hL : 0 < L) (hθ : 0 ≤ θ)
    (hθΘ : θ ≤ Θ) : (κ * L) ^ (-θ) ≤ κ ^ (-Θ) * L ^ (-θ) := by
  rw [Real.mul_rpow hκ.le hL.le]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hκ hκ1 (by linarith))
    (by positivity)

/-- **A3: Theorem A from its named open inputs.** -/
theorem thmA_of_inputs (hI : HabThmAInputs) : UnboundedMagStabThmA := by
  intro s hs1 hs2
  obtain ⟨ε₀, hε₀, hI⟩ := hI s hs1 hs2
  refine ⟨ε₀, hε₀, fun t M ht0 ht1 hM => ?_⟩
  obtain ⟨κ, N0, N1, c1, s₁, C1, C2, K, B, bq, c, s₂, C3, Bq, T₀, hκ, hκ1, hN0, hN1, hc1, hs₁,
    hC1, hC2, hK0, hB0, hbq, hbc, hs₂, hC3, hBq, hT₀, hP⟩ := hI t M ht0 ht1 hM
  set Cc := Real.sqrt (4 * π / 3 * K * (Real.sqrt 2 * C1 + 4 * K * C2) + B)
  set Cq := Real.sqrt (4 * π / 3 * C3 + 2 * Bq)
  set θ₁ := habTheta1 N0 N1 c1 s₁
  set θ₂ := habTheta2 bq c s₂
  have hθ₁ : 0 < θ₁ := habTheta1_pos hN0 hN1 hc1 hs₁
  have hθ₂ : 0 < θ₂ := habTheta2_pos hbq hbc hs₂
  have hCc : 0 ≤ Cc := Real.sqrt_nonneg _
  have hCq : 0 ≤ Cq := Real.sqrt_nonneg _
  have hkp : 0 < κ ^ (-(θ₁ + θ₂)) := Real.rpow_pos_of_pos hκ _
  refine ⟨(Cc + Cq + 1) * κ ^ (-(θ₁ + θ₂)), Real.exp (-(T₀ / κ)), θ₁, θ₂,
    by positivity, Real.exp_pos _, ?_, hθ₁, hθ₂, ?_⟩
  · have := Real.exp_lt_exp.2 (show -(T₀ / κ) < 0 by
      have : 0 < T₀ / κ := div_pos (by linarith) hκ
      linarith)
    rwa [Real.exp_zero] at this
  intro P₁ P₂ h₁ h₂ δ hδ hδ₀ hdata
  obtain ⟨⟨hm, hK, hBm, η, β, hη0, hβ0, hstep, hη, hβ⟩,
    ⟨hqm, hBqm, ηq, βq, Kq, hβq0, hKq, hstepq, hηβq⟩⟩ := hP P₁ P₂ h₁ h₂ δ hδ hδ₀ hdata
  set L := Real.log (1 / δ)
  have hL : T₀ / κ ≤ L := le_log_one_div hδ hδ₀
  have hT : 1 ≤ κ * L := by
    have h := mul_le_mul_of_nonneg_left hL hκ.le
    rw [mul_div_cancel₀ _ hκ.ne'] at h
    linarith
  have hL0 : 0 < L := by
    have : 0 < κ * L := by linarith
    exact pos_of_mul_pos_right this hκ.le
  constructor
  · refine (habCurlRate (hDiff P₁ P₂) hm hN0 hN1 hc1 hs₁ hC1 hC2 hK0 hB0 hT hη0 hβ0 hK hstep
      hη hβ hBm).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cc * (κ * L) ^ (-θ₁) ≤ Cc * (κ ^ (-(θ₁ + θ₂)) * L ^ (-θ₁)) := by
          gcongr; exact rpow_kappa_le hκ hκ1 hL0 hθ₁.le (by linarith)
      _ ≤ (Cc + Cq + 1) * κ ^ (-(θ₁ + θ₂)) * L ^ (-θ₁) := by
          rw [← mul_assoc]; gcongr; linarith
  · refine (habQRate (g0Diff P₁ P₂) (gDiff P₁ P₂) hqm hs₂.le hC3 hBq hT hβq0 hKq hstepq hηβq
      hBqm).trans (ENNReal.ofReal_le_ofReal ?_)
    calc Cq * (κ * L) ^ (-θ₂) ≤ Cq * (κ ^ (-(θ₁ + θ₂)) * L ^ (-θ₂)) := by
          gcongr; exact rpow_kappa_le hκ hκ1 hL0 hθ₂.le (by linarith)
      _ ≤ (Cc + Cq + 1) * κ ^ (-(θ₁ + θ₂)) * L ^ (-θ₂) := by
          rw [← mul_assoc]; gcongr; linarith

end MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
