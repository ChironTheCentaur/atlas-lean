/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.KernelToBox3D

/-!
# Far decay of the true normal kernel: the weight beats the conjugation (tensor rigidity, K2B-5a)

The normal operator `N` (`KernelToBox3D.normalFn`) integrates, along each launch `(μ, θ)` from `z`,
the own-bend weight `W′ = ownBendWeightCut F S χ ζ x κ μ` against the conjugation factor
`e^{F (X(γ s) - X(z))}` (`X = 1/x`). Along a launch with bend at least `(1 - ε) κ` (`ε ≤ 1/20`),
`X(z) - X(γ s) ≥ μ s + (1 - ε) κ s²`. This file shows that the Gaussian part `e^{-F μ²/(2κ)}` of
`W′` beats the growth of the conjugation, with room to spare for decay in the scattering distance:

* `quad_lower`: for `ε ≤ 1/20`, the exact quadratic inequality
  `(1/5)(|μ s| + κ s²) + (1/100)(κ s² + μ²/κ) ≤ μ s + (1 - ε) κ s² + μ²/(2κ)`;
* `weight_conj_le`: hence
  `W′ · e^{-F Δ} ≤ (launchMoment / (2κ)) · e^{-(F/5)(|μ s| + κ s²) - (F/100)(κ s² + μ²/κ)}`
  whenever `Δ ≥ μ s + (1 - ε) κ s²` (the cutoff `ζ ∈ [0, 1]` only lowers the weight);
* `quad_absorb_linear`: the spare `κ s²` absorbs any linear term,
  `L |s| ≤ (F/100) κ s² + 25 L²/(F κ)`;
* control `quarter_gaussian_no_decay`: with the Gaussian `e^{-F μ²/(4κ)}` instead of
  `e^{-F μ²/(2κ)}` (and `ε = 0`) no bound `≤ A e^{-c |μ s + κ s²|}` with `c > 0` holds: along
  `μ = -2κ s` the product is `1` while `|μ s + κ s²| = κ s²` is unbounded. The rate `1/5` is below
  the exact threshold `√5 - 2`
  (`kernel2box/k2b5/decay_check.py`).

## Scope
Pure real inequalities about the weight; the curve-shape input `Δ ≥ μ s + (1 - ε) κ s²` is a
hypothesis (its supplier is K2B-4's `X″` bound with `LaunchStayPositive3D.taylor_lower`). The kernel
bounds and the far-pair form `TrueNormalKernelDecay` of rung 4f-B2 are later steps (K5c, K5d).

No mathematical novelty is claimed. The method follows P. Stefanov, G. Uhlmann, A. Vasy
(J. Anal. Math. 136 (2018), arXiv:1410.5145).
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D

open Real MathlibExt.Analysis.Scattering.KernelToBox3D

/-- The quadratic core in homogeneous form (`a = μ`, `b = κ s`). -/
theorem quad_lower_hom {ε a b : ℝ} (hε : ε ≤ 1 / 20) :
    (1 / 5) * (|a * b| + b ^ 2) + (1 / 100) * (b ^ 2 + a ^ 2) ≤
      a * b + (1 - ε) * b ^ 2 + a ^ 2 / 2 := by
  have hb : ε * b ^ 2 ≤ (1 / 20) * b ^ 2 := mul_le_mul_of_nonneg_right hε (sq_nonneg b)
  rcases le_total 0 (a * b) with h | h
  · rw [abs_of_nonneg h]
    nlinarith [sq_nonneg a, sq_nonneg b]
  · rw [abs_of_nonpos h]
    nlinarith [sq_nonneg (49 * a + 60 * b), sq_nonneg b]

/-- **The exact quadratic inequality**: for `κ > 0` and `0 ≤ ε ≤ 1/20`,
`(1/5)(|μ s| + κ s²) + (1/100)(κ s² + μ²/κ) ≤ μ s + (1 - ε) κ s² + μ²/(2κ)`. -/
theorem quad_lower {ε κ μ s : ℝ} (hκ : 0 < κ) (hε : ε ≤ 1 / 20) :
    (1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ) ≤
      μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ) := by
  have h := quad_lower_hom (a := μ) (b := κ * s) hε
  have hab : |μ * (κ * s)| = κ * |μ * s| := by
    rw [show μ * (κ * s) = κ * (μ * s) by ring, abs_mul, abs_of_pos hκ]
  rw [hab] at h
  have key : κ * ((1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) ≤
      κ * (μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ)) := by
    have e1 : κ * ((1 / 5) * (|μ * s| + κ * s ^ 2) + (1 / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) =
        (1 / 5) * (κ * |μ * s| + (κ * s) ^ 2) + (1 / 100) * ((κ * s) ^ 2 + μ ^ 2) := by
      field_simp
    have e2 : κ * (μ * s + (1 - ε) * κ * s ^ 2 + μ ^ 2 / (2 * κ)) =
        μ * (κ * s) + (1 - ε) * (κ * s) ^ 2 + μ ^ 2 / 2 := by
      field_simp
    rw [e1, e2]; exact h
  exact le_of_mul_le_mul_left key hκ

/-- **The spare quadratic absorbs any linear term**: `L |s| ≤ (F/100) κ s² + 25 L²/(F κ)`. -/
theorem quad_absorb_linear {F κ L s : ℝ} (hF : 0 < F) (hκ : 0 < κ) :
    L * |s| ≤ (F / 100) * (κ * s ^ 2) + 25 * L ^ 2 / (F * κ) := by
  have hFκ : 0 < F * κ := mul_pos hF hκ
  have h : 0 ≤ (F * κ * |s| - 50 * L) ^ 2 := sq_nonneg _
  have hs : |s| ^ 2 = s ^ 2 := sq_abs s
  rw [← sub_nonneg]
  have e : (F / 100) * (κ * s ^ 2) + 25 * L ^ 2 / (F * κ) - L * |s| =
      (F * κ * |s| - 50 * L) ^ 2 / (100 * (F * κ)) := by
    field_simp; rw [← hs]; ring
  rw [e]; positivity

/-- **The weight beats the conjugation.** If the launch's normal displacement satisfies
`Δ ≥ μ s + (1 - ε) κ s²` (`Δ = X(z) - X(γ s)`, `ε ≤ 1/20`), then
`W′ · e^{-F Δ} ≤ (launchMoment / (2κ)) · e^{-(F/5)(|μ s| + κ s²) - (F/100)(κ s² + μ²/κ)}`. -/
theorem weight_conj_le {F S x κ μ s ε Δ : ℝ} {χ ζ : ℝ → ℝ} (hF : 0 ≤ F) (hS : 0 ≤ S)
    (hκ : 0 < κ) (hζ1 : ∀ t, ζ t ≤ 1) (hε : ε ≤ 1 / 20)
    (hΔ : μ * s + (1 - ε) * κ * s ^ 2 ≤ Δ) :
    ownBendWeightCut F S χ ζ x κ μ * exp (-F * Δ) ≤
      launchMoment F S χ κ / (2 * κ) *
        exp (-(F / 5) * (|μ * s| + κ * s ^ 2) - (F / 100) * (κ * s ^ 2 + μ ^ 2 / κ)) := by
  have hm : 0 ≤ launchMoment F S χ κ / (2 * κ) := by
    have : 0 ≤ launchMoment F S χ κ :=
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => by positivity
    positivity
  have hq := quad_lower (μ := μ) (s := s) hκ hε
  unfold ownBendWeightCut ownBendWeight
  calc launchMoment F S χ κ / (2 * κ) * exp (-F * μ ^ 2 / (2 * κ)) * ζ (x * μ ^ 2 / (4 * κ)) *
        exp (-F * Δ)
      ≤ launchMoment F S χ κ / (2 * κ) * exp (-F * μ ^ 2 / (2 * κ)) * 1 * exp (-F * Δ) := by
        gcongr
        exact hζ1 _
    _ = launchMoment F S χ κ / (2 * κ) * exp (-F * (Δ + μ ^ 2 / (2 * κ))) := by
        rw [mul_one, mul_assoc, ← exp_add]; ring_nf
    _ ≤ _ := by
        gcongr
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add_right hΔ (μ ^ 2 / (2 * κ))) hF]

/-- **Control: the Gaussian `e^{-F μ²/(4κ)}` gives no decay.** For `F > 0`, `κ > 0` there are no
`A` and `c > 0` with `e^{-F(μ s + κ s²)} e^{-F μ²/(4κ)} ≤ A e^{-c |μ s + κ s²|}` for all `μ, s`:
along `μ = -2κ s` the left side is `1` and `|μ s + κ s²| = κ s²`. -/
theorem quarter_gaussian_no_decay {F κ : ℝ} (hκ : 0 < κ) :
    ¬ ∃ A c : ℝ, 0 < c ∧ ∀ μ s : ℝ,
      exp (-F * (μ * s + κ * s ^ 2)) * exp (-F * μ ^ 2 / (4 * κ)) ≤
        A * exp (-c * |μ * s + κ * s ^ 2|) := by
  rintro ⟨A, c, hc, h⟩
  have hline : ∀ s : ℝ, 1 ≤ A * exp (-c * (κ * s ^ 2)) := by
    intro s
    have h1 := h (-2 * κ * s) s
    have e1 : (-2 * κ * s) * s + κ * s ^ 2 = -(κ * s ^ 2) := by ring
    have e2 : -F * (-(κ * s ^ 2)) + -F * (-2 * κ * s) ^ 2 / (4 * κ) = 0 := by
      field_simp; ring
    rw [e1, ← exp_add, e2, exp_zero, abs_neg,
      abs_of_nonneg (by positivity : 0 ≤ κ * s ^ 2)] at h1
    exact h1
  -- `A > 0` from `s = 0`, then the right side tends to `0`.
  have hA : 0 < A := by
    have := hline 0; simp at this; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, log A < c * (κ * s ^ 2) := by
    refine ⟨Real.sqrt ((|log A| + 1) / (c * κ)), ?_⟩
    have hcκ : 0 < c * κ := mul_pos hc hκ
    rw [sq_sqrt (by positivity)]
    have : c * (κ * ((|log A| + 1) / (c * κ))) = |log A| + 1 := by field_simp
    rw [this]; linarith [le_abs_self (log A)]
  have h2 := hline s
  have : A * exp (-c * (κ * s ^ 2)) < 1 := by
    rw [← exp_log hA, ← exp_add, ← exp_zero]; exact exp_lt_exp.2 (by linarith)
  linarith

end MathlibExt.Analysis.Scattering.NormalKernelFarDecay3D
