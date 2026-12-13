/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.RecursiveLeastSquaresEnergy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Adapted

/-!
# Strong consistency and logarithmic regret of recursive least squares

Derives the single-sensor convergence rate (Theorem 3.3 of Xie, Zhang and Guo, IEEE Trans.
Automat. Control, DOI 10.1109/TAC.2020.3047989; Lai and Wei, Ann. Statist. 10 (1982); Chen and
Guo, *Identification and Stochastic Adaptive Control*, Birkhäuser 1991) and the logarithmic
adaptive-prediction regret bound (Theorem 3.2 of Xie, Zhang and Guo) from the shared stochastic
energy estimate `rls_energy_add_half_sum_le_log`.
-/

open MeasureTheory Filter Matrix

@[expose] public section

namespace MathlibExt.Analysis.Control.RecursiveLeastSquares

private theorem eventually_one_le_log_one_add {s : ℕ → ℝ} (hs : Tendsto s atTop atTop) :
    ∀ᶠ t in atTop, (1 : ℝ) ≤ Real.log (1 + s t) := by
  filter_upwards [hs.eventually_ge_atTop (Real.exp 1)] with t ht
  have h1 : Real.exp 1 ≤ 1 + s t := by linarith
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ Real.log (1 + s t) := Real.log_le_log (Real.exp_pos 1) h1

private theorem rls_leverage_nonneg {d : ℕ} {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (φ : ℕ → Fin d → ℝ) (y : ℕ → ℝ) (θ₀ : Fin d → ℝ) (k : ℕ) :
    0 ≤ φ k ⬝ᵥ ((rls φ y θ₀ P₀ k).2 *ᵥ φ k) := by
  rw [rls_snd_eq_inv hP₀]
  simpa only [star_trivial] using
    (posDef_rlsInformation hP₀ φ k).inv.posSemidef.dotProduct_mulVec_nonneg (φ k)

/-- **Convergence rate of recursive least squares under martingale-difference noise**
(Xie, Zhang and Guo, IEEE Trans. Automat. Control, DOI 10.1109/TAC.2020.3047989, Theorem 3.3
with one sensor; Lai and Wei, Ann. Statist. 10 (1982); Chen and Guo, *Identification and
Stochastic Adaptive Control*, Birkhäuser 1991). On the event `∑_{k ≤ t} |φ_k|² → ∞`, almost
surely there is `C` with `λ_min(t) |θ_{t+1} - θ|² ≤ C log(1 + ∑_{k ≤ t} |φ_k|²)` for all large
`t`, where `λ_min(t)` is any lower bound on the smallest eigenvalue of
`P_0⁻¹ + ∑_{k ≤ t} φ_k φ_kᵀ`. -/
theorem rls_error_sq_le_log_div_lambdaMin {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {d : ℕ}
    (θ : Fin d → ℝ) (φ : ℕ → Ω → Fin d → ℝ) (w y : ℕ → Ω → ℝ)
    (hφ : Adapted ℱ φ) (hw : Adapted ℱ w) {β : ℝ} (hβ : 2 < β)
    (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C)
    (hy : ∀ k ω, y (k + 1) ω = φ k ω ⬝ᵥ θ + w (k + 1) ω)
    (θ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t => ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) atTop atTop →
      ∃ C : ℝ, ∀ᶠ t in atTop, ∀ lam : ℝ,
        (∀ x : Fin d → ℝ,
          lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (rlsInformation P₀ (fun k => φ k ω) (t + 1) *ᵥ x)) →
        lam * (((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ) ⬝ᵥ
            ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ)) ≤
          C * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
  have henergy := rls_energy_add_half_sum_le_log μ ℱ θ φ w y hφ hw hβ hint hmart hmom hy θ₀ hP₀
  filter_upwards [henergy] with ω hω hdiv
  obtain ⟨C₀, C₁, hC₀, _, hC⟩ := hω
  refine ⟨C₀ + C₁, ?_⟩
  filter_upwards [hC, eventually_one_le_log_one_add hdiv] with t ht hlog lam hlam
  have hsum_nonneg :
      0 ≤ ∑ k ∈ Finset.range (t + 1),
        (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2 /
          (1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω)) := by
    refine Finset.sum_nonneg fun k _ => ?_
    have hq : 0 ≤ φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω) :=
      rls_leverage_nonneg hP₀ (fun j => φ j ω) (fun j => y j ω) θ₀ k
    exact div_nonneg (sq_nonneg _) (by linarith)
  have hV := hlam ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ)
  have hC₀_le : C₀ ≤ C₀ * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
    nlinarith
  linarith

/-- **Logarithmic regret of the least-squares adaptive predictor** (Xie, Zhang and Guo, IEEE
Trans. Automat. Control, DOI 10.1109/TAC.2020.3047989, Theorem 3.2 with one sensor). If
`φ_tᵀ P_t φ_t` is bounded almost surely, then almost surely on `∑_{k ≤ t} |φ_k|² → ∞`, the
cumulative squared prediction regret satisfies
`∑_{k ≤ t} (φ_kᵀ (θ_k - θ))² ≤ C log(1 + ∑_{k ≤ t} |φ_k|²)` for all large `t`. -/
theorem rls_regret_sum_le_log {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {d : ℕ}
    (θ : Fin d → ℝ) (φ : ℕ → Ω → Fin d → ℝ) (w y : ℕ → Ω → ℝ)
    (hφ : Adapted ℱ φ) (hw : Adapted ℱ w) {β : ℝ} (hβ : 2 < β)
    (hint : ∀ k, Integrable (fun ω => |w (k + 1) ω| ^ β) μ)
    (hmart : ∀ k, μ[w (k + 1) | ℱ k] =ᵐ[μ] 0)
    (hmom : ∃ C : Ω → ℝ, ∀ k, μ[fun ω => |w (k + 1) ω| ^ β | ℱ k] ≤ᵐ[μ] C)
    (hy : ∀ k ω, y (k + 1) ω = φ k ω ⬝ᵥ θ + w (k + 1) ω)
    (θ₀ : Fin d → ℝ) {P₀ : Matrix (Fin d) (Fin d) ℝ} (hP₀ : P₀.PosDef)
    (hbdd : ∀ᵐ ω ∂μ, ∃ B : ℝ, ∀ t,
      φ t ω ⬝ᵥ ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ t).2 *ᵥ φ t ω) ≤ B) :
    ∀ᵐ ω ∂μ,
      Tendsto (fun t => ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) atTop atTop →
      ∃ C : ℝ, ∀ᶠ t in atTop,
        ∑ k ∈ Finset.range (t + 1),
            (φ k ω ⬝ᵥ ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ k).1 - θ)) ^ 2 ≤
          C * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
  have henergy := rls_energy_add_half_sum_le_log μ ℱ θ φ w y hφ hw hβ hint hmart hmom hy θ₀ hP₀
  filter_upwards [henergy, hbdd] with ω hω hB hdiv
  obtain ⟨C₀, C₁, hC₀, _, hC⟩ := hω
  obtain ⟨B, hB⟩ := hB
  let M : ℝ := 1 + max B 0
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨2 * M * (C₀ + C₁), ?_⟩
  filter_upwards [hC, eventually_one_le_log_one_add hdiv] with t ht hlog
  have hV_nonneg :
      0 ≤ ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ) ⬝ᵥ
        (rlsInformation P₀ (fun k => φ k ω) (t + 1) *ᵥ
          ((rls (fun k => φ k ω) (fun k => y k ω) θ₀ P₀ (t + 1)).1 - θ)) := by
    simpa only [star_trivial] using
      (posDef_rlsInformation hP₀ (fun k => φ k ω) (t + 1)).posSemidef.dotProduct_mulVec_nonneg _
  have hsum_le :
      ∑ k ∈ Finset.range (t + 1),
          (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2 ≤
        M * ∑ k ∈ Finset.range (t + 1),
          (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2 /
            (1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    have hq_nn : 0 ≤ φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω) :=
      rls_leverage_nonneg hP₀ (fun j => φ j ω) (fun j => y j ω) θ₀ k
    have hden_pos :
        0 < 1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω) := by
      linarith
    have hden_le :
        1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω) ≤ M := by
      have hBk := hB k
      have hmax : B ≤ max B 0 := le_max_left B 0
      dsimp [M]
      linarith
    rw [mul_div_assoc', le_div_iff₀ hden_pos, mul_comm M]
    exact mul_le_mul_of_nonneg_left hden_le (sq_nonneg _)
  have hC₀_le : C₀ ≤ C₀ * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
    nlinarith
  have hweighted :
      ∑ k ∈ Finset.range (t + 1),
          (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2 /
            (1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω)) ≤
        2 * (C₀ + C₁) * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
    linarith
  calc ∑ k ∈ Finset.range (t + 1),
          (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2
      ≤ M * ∑ k ∈ Finset.range (t + 1),
          (φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).1 - θ)) ^ 2 /
            (1 + φ k ω ⬝ᵥ ((rls (fun j => φ j ω) (fun j => y j ω) θ₀ P₀ k).2 *ᵥ φ k ω)) :=
        hsum_le
    _ ≤ M * (2 * (C₀ + C₁) * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω)) :=
        mul_le_mul_of_nonneg_left hweighted hM.le
    _ = 2 * M * (C₀ + C₁) * Real.log (1 + ∑ k ∈ Finset.range (t + 1), φ k ω ⬝ᵥ φ k ω) := by
        ring

end MathlibExt.Analysis.Control.RecursiveLeastSquares
