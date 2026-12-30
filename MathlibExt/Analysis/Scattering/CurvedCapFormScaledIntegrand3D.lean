/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D

/-!
# Curved against frozen weight in scaled launch variables (BR-11a-6, piece C1)

The curved cap form, written in #1565's scaled launch variables `(θ, l, τ)` at a box centre `z₀`,
carries the weight `e^{-X}` with `X = (D(γ_h(τ)) - D(z))/h` the scaled phase. #1545's frozen
launch operator carries `e^{-(l τ + α(θ) τ²)}`. This file bounds the difference pointwise, with a
Gaussian majorant that makes it integrable in `(l, τ)` on `|l| ≤ S`:

* `abs_exp_sub_one_le`, `abs_exp_neg_sub_le`: `|e^{-X} - e^{-Y}| ≤ |X - Y| e^{-Y + |X - Y|}`.
* `abs_exp_phase_sub_le`: a phase error `√h N (|τ| + τ² + |τ|³)` with `α ≥ a > 0` and the
  smallness `N (√h + T) ≤ a/2`, `√h |τ| ≤ T`, gives a weight error of the same size times
  `e^{-(l τ + (a/2) τ²) + √h N |τ|}` (the cubic term is absorbed into half the bend).
* `exponent_le_gauss`, `abs_exp_phase_sub_le_gauss`: completing the square, the majorant is
  `e^{(S + 1)²/a} e^{-(a/4) τ²}`.
* `abs_amp_exp_sub_le`: splitting an amplitude-times-weight difference.
* `IsGeodesicFamily.exists_scaled_weight_bound` (headline): composed with #1565's
  `exists_scaled_curve_bound` (coordinate 2), for the curved geodesic family.

## Not in this file (released, see `herglotz-d1/br11a-6/OPEN_CHECK.md`)

* The cap bound `α ≥ a > 0` is a hypothesis here (cap convexity, #1538's `capDepth_ge`, not wired).
* The amplitude comparison `f(z + √h Y_curved) - f(z + √h Y_frozen)` for Lipschitz `f` (from
  #1565's coordinates 0 and 1) is not proved; only the algebraic split `abs_amp_exp_sub_le` is.
* The sphere-to-`(θ, l)` change of variables and `t = √h τ` (C2), the tail `√h |τ| > T` and
  integrability (C3), and the remainder in #1546's split form `b + c_diag` with `C¹` bounds (C4):
  #1565 gives only sup bounds on the curve error, so C4 needs its derivatives.
* The chord bridge and the capForm assembly into #1556's kernel are BR-11a-5 rung 2.
* The smallness `K (1 + M)(√h + t) ≤ a/2` ties the time window `t` to `M`: the remainder is
  `O(√h (1 + M))` against the Gaussian, with an `M`-free `√h` part, not `O(M √h)`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Exponentials -/

/-- `|e^u - 1| ≤ |u| e^{|u|}`. -/
theorem abs_exp_sub_one_le (u : ℝ) : |Real.exp u - 1| ≤ |u| * Real.exp |u| := by
  rcases le_total 0 u with hu | hu
  · have h1 : 1 ≤ Real.exp u := Real.one_le_exp hu
    have h2 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
    have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hu]
    nlinarith [Real.exp_pos u]
  · have h1 : Real.exp u ≤ 1 := Real.exp_le_one_iff.2 hu
    have h2 : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
    have h3 : 1 ≤ Real.exp (-u) := Real.one_le_exp (by linarith)
    rw [abs_of_nonpos (by linarith), abs_of_nonpos hu]
    nlinarith [mul_le_mul_of_nonneg_left h3 (neg_nonneg.2 hu)]

/-- `|e^{-X} - e^{-Y}| ≤ |X - Y| e^{-Y + |X - Y|}`. -/
theorem abs_exp_neg_sub_le (X Y : ℝ) :
    |Real.exp (-X) - Real.exp (-Y)| ≤ |X - Y| * Real.exp (-Y + |X - Y|) := by
  have e : Real.exp (-X) - Real.exp (-Y) = Real.exp (-Y) * (Real.exp (Y - X) - 1) := by
    rw [mul_sub, ← Real.exp_add, mul_one]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _), Real.exp_add, abs_sub_comm X Y]
  calc Real.exp (-Y) * |Real.exp (Y - X) - 1| ≤ Real.exp (-Y) * (|Y - X| * Real.exp |Y - X|) :=
        mul_le_mul_of_nonneg_left (abs_exp_sub_one_le _) (Real.exp_pos _).le
    _ = _ := by ring

/-- **The scaled phase comparison.** If the curved phase `X` is within
`√h N (|τ| + τ² + |τ|³)` of the frozen phase `l τ + α τ²` with `α ≥ a > 0`, and
`N (√h + T) ≤ a / 2` with `√h |τ| ≤ T`, then the weights `e^{-X}` and `e^{-(l τ + α τ²)}`
differ by at most `√h N (|τ| + τ² + |τ|³) e^{-(l τ + (a/2) τ²) + √h N |τ|}`. -/
theorem abs_exp_phase_sub_le {X l τ α a N h T : ℝ} (hN : 0 ≤ N) (ha : a ≤ α)
    (hX : |X - (l * τ + α * τ ^ 2)| ≤ √h * (N * (|τ| + τ ^ 2 + |τ| ^ 3)))
    (hτ : √h * |τ| ≤ T) (hsmall : N * (√h + T) ≤ a / 2) :
    |Real.exp (-X) - Real.exp (-(l * τ + α * τ ^ 2))| ≤
      √h * (N * (|τ| + τ ^ 2 + |τ| ^ 3)) *
        Real.exp (-(l * τ + a / 2 * τ ^ 2) + √h * N * |τ|) := by
  have hs : 0 ≤ √h := Real.sqrt_nonneg h
  have hτ0 : 0 ≤ |τ| := abs_nonneg τ
  have hd : |X - (l * τ + α * τ ^ 2)| ≤ √h * N * |τ| + a / 2 * τ ^ 2 := by
    have h3 : √h * (N * |τ| ^ 3) ≤ N * T * τ ^ 2 := by
      have : √h * |τ| ^ 3 = (√h * |τ|) * τ ^ 2 := by rw [pow_succ, ← sq_abs τ]; ring
      calc √h * (N * |τ| ^ 3) = N * ((√h * |τ|) * τ ^ 2) := by rw [← this]; ring
        _ ≤ N * (T * τ ^ 2) := by gcongr
        _ = _ := by ring
    have h2 : √h * (N * τ ^ 2) + N * T * τ ^ 2 ≤ a / 2 * τ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hsmall (sq_nonneg τ)
      nlinarith
    nlinarith
  refine (abs_exp_neg_sub_le X _).trans ?_
  rw [abs_sub_comm] at hX hd ⊢
  have hτ2 : a * τ ^ 2 ≤ α * τ ^ 2 := mul_le_mul_of_nonneg_right ha (sq_nonneg τ)
  refine mul_le_mul hX (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)

/-- Completing the square: `-l τ - (a/2) τ² + c |τ| ≤ -(a/4) τ² + (|l| + c)² / a`. -/
theorem exponent_le_gauss {l τ a c : ℝ} (ha : 0 < a) :
    -(l * τ + a / 2 * τ ^ 2) + c * |τ| ≤ -(a / 4 * τ ^ 2) + (|l| + c) ^ 2 / a := by
  have h1 : -(l * τ) ≤ |l| * |τ| := by
    have := neg_le_abs (l * τ); rwa [abs_mul] at this
  have h2 : (|l| + c) * |τ| ≤ a / 4 * τ ^ 2 + (|l| + c) ^ 2 / a := by
    rw [← sq_abs τ]
    have : 0 ≤ (a / 2 * |τ| - (|l| + c)) ^ 2 / a := by positivity
    have e : (a / 2 * |τ| - (|l| + c)) ^ 2 / a =
        a / 4 * |τ| ^ 2 - (|l| + c) * |τ| + (|l| + c) ^ 2 / a := by field_simp; ring
    linarith
  nlinarith [abs_nonneg τ]

/-- **Gaussian majorant.** Under the hypotheses of `abs_exp_phase_sub_le`, with `|l| ≤ S` and
`√h N ≤ 1`, the weights differ by at most `√h N (|τ| + τ² + |τ|³) e^{(S + 1)²/a} e^{-(a/4) τ²}`. -/
theorem abs_exp_phase_sub_le_gauss {X l τ α a N h T S : ℝ} (hN : 0 ≤ N)
    (ha0 : 0 < a) (ha : a ≤ α) (hlS : |l| ≤ S)
    (hX : |X - (l * τ + α * τ ^ 2)| ≤ √h * (N * (|τ| + τ ^ 2 + |τ| ^ 3)))
    (hτ : √h * |τ| ≤ T) (hsmall : N * (√h + T) ≤ a / 2) (h1 : √h * N ≤ 1) :
    |Real.exp (-X) - Real.exp (-(l * τ + α * τ ^ 2))| ≤
      √h * (N * (|τ| + τ ^ 2 + |τ| ^ 3)) * Real.exp ((S + 1) ^ 2 / a) *
        Real.exp (-(a / 4 * τ ^ 2)) := by
  refine (abs_exp_phase_sub_le hN ha hX hτ hsmall).trans ?_
  rw [mul_assoc _ (Real.exp ((S + 1) ^ 2 / a)), ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  have hc : 0 ≤ √h * N := mul_nonneg (Real.sqrt_nonneg h) hN
  have := exponent_le_gauss (l := l) (τ := τ) (c := √h * N) ha0
  have hS : (|l| + √h * N) ^ 2 ≤ (S + 1) ^ 2 := by
    have : 0 ≤ |l| + √h * N := by positivity
    exact pow_le_pow_left₀ this (by linarith) 2
  have : (|l| + √h * N) ^ 2 / a ≤ (S + 1) ^ 2 / a := div_le_div_of_nonneg_right hS ha0.le
  linarith

/-- The product of an amplitude and a weight: `|A e^{-X} - A' e^{-Y}| ≤ |A - A'| e^{-X} +
|A'| |e^{-X} - e^{-Y}|`. -/
theorem abs_amp_exp_sub_le (A A' X Y : ℝ) :
    |A * Real.exp (-X) - A' * Real.exp (-Y)| ≤
      |A - A'| * Real.exp (-X) + |A'| * |Real.exp (-X) - Real.exp (-Y)| := by
  have e : A * Real.exp (-X) - A' * Real.exp (-Y) =
      (A - A') * Real.exp (-X) + A' * (Real.exp (-X) - Real.exp (-Y)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]

/-! ## The curved weight along the scaled geodesic -/

open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.CurvedHScalePhasePerturbation3D
open MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D
open MathlibExt.Analysis.Scattering.CurvedHScaleFrameAndCurve3D.IsGeodesicFamily (frozenBend)

section Geodesic

variable {g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ} {W : Set E3} {C S : Set (E3 × E3)} {δ T : ℝ}
  {φ : E3 × E3 → ℝ → E3 × E3} {P : Set (E3 × E3)}

/-- **Curved against frozen weight, with a Gaussian majorant.** In the setting of #1565's
`exists_scaled_curve_bound`, assume the frozen bend is at least `a > 0` in every direction (cap
convexity). Then there are `r > 0` and `K ≥ 0` such that for `0 < h ≤ r`, `‖z - z₀‖ ≤ M √h ≤ r`,
`|l| ≤ S` and `√h |τ| ≤ t ≤ t₁` with the smallness `K (1 + M)(√h + t) ≤ a / 2`,
`√h K (1 + M) ≤ 1`, the curved weight `e^{-(D(γ_h(τ)) - D(z))/h}` is within
`√h K (1 + M)(|τ| + τ² + |τ|³) e^{(S + 1)²/a} e^{-(a/4) τ²}` of the frozen launchOp weight
`e^{-(l τ + α(θ) τ²)}`. -/
theorem IsGeodesicFamily.exists_scaled_weight_bound (hF : IsGeodesicFamily g W C S δ T φ P)
    (c : E3) (ρ : ℝ) {z₀ e₁ e₂ : E3} (hp : z₀ + c ≠ 0)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (h1p : ⟪e₁, z₀ + c⟫ = 0)
    (h2p : ⟪e₂, z₀ + c⟫ = 0) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hQP : closedBall z₀ r₀ ×ˢ closedBall (0 : E3) 2 ⊆ P) (Sl : ℝ) {t₁ : ℝ} (ht₁ : t₁ < T)
    {a : ℝ} (ha : 0 < a) (hα : ∀ θ, a ≤ frozenBend g φ c e₁ e₂ z₀ θ) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ (M h t : ℝ) (z : E3) (θ l τ : ℝ), 0 < h → h ≤ r →
      ‖z - z₀‖ ≤ M * √h → M * √h ≤ r → |l| ≤ Sl → √h * |τ| ≤ t → t ≤ t₁ →
      K * (1 + M) * (√h + t) ≤ a / 2 → √h * (K * (1 + M)) ≤ 1 →
        |Real.exp (-((depth c ρ (φ (z, launchVec h c e₁ e₂ z θ l) (√h * τ)).1 -
              depth c ρ z) / h)) -
            Real.exp (-(l * τ + frozenBend g φ c e₁ e₂ z₀ θ * τ ^ 2))| ≤
          √h * (K * (1 + M) * (|τ| + τ ^ 2 + |τ| ^ 3)) * Real.exp ((Sl + 1) ^ 2 / a) *
            Real.exp (-(a / 4 * τ ^ 2)) := by
  obtain ⟨r, K, hr, hK, hb⟩ :=
    CurvedHScaleFrameAndCurve3D.IsGeodesicFamily.exists_scaled_curve_bound hF c ρ hp he₁ he₂ h12
      h1p h2p hr₀ hQP Sl ht₁
  refine ⟨r, K, hr, hK, fun M h t z θ l τ hh hhr hz hMr hl hτ ht hsm h1 => ?_⟩
  have hM : 0 ≤ M := by
    by_contra hM
    have : M * √h < 0 :=
      mul_neg_of_neg_of_pos (lt_of_not_ge hM) (Real.sqrt_pos.2 hh)
    linarith [norm_nonneg (z - z₀)]
  have hN : 0 ≤ K * (1 + M) := mul_nonneg hK (by linarith)
  have h2 := hb M h z θ l τ hh hhr hz hMr hl (hτ.trans ht) 2
  rw [scaledCoord_two, frozenCurve_two] at h2
  have := abs_exp_phase_sub_le_gauss hN ha (hα θ) hl h2 hτ hsm h1
  simpa only [mul_assoc] using this

end Geodesic

end MathlibExt.Analysis.Scattering.CurvedCapFormScaledIntegrand3D
