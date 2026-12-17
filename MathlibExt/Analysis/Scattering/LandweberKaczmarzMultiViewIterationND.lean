/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Nonlinear Landweber and loping Landweber–Kaczmarz iteration for multi-view inverse problems

Track R, rung R4. The abstract Hilbert-space theory of the nonlinear Landweber iteration
(Hanke–Neubauer–Scherzer 1995) and of its cyclic multi-view variant, the loping
Landweber–Kaczmarz iteration (Haltmeier–Leitão–Scherzer 2007), for forward maps
`F : X → Y` between real Hilbert spaces (in particular `X = EuclideanSpace ℝ (Fin d)` or any
`L²` space; nothing here depends on the dimension). The `p` views share one data space `Y`.

The standing hypothesis is the **tangential cone condition** on a set `D` with constant `η`,
`‖F x' - F x - F' x (x' - x)‖ ≤ η ‖F x' - F x‖` (`TangentialCone`). The operators `F' x` need not
be derivatives: every result holds for any family satisfying the cone condition. Steps are damped
by `ω` with `ω ‖F' x‖² ≤ 1` on `D` (the usual scaling `‖F'‖ ≤ 1` is `ω = 1`).

## Main results

1. `landweberStep_sq_le`: one step from `x` with residual `r` satisfies
   `‖x⁺ - x†‖² ≤ ‖x - x†‖² + ω ‖r‖ (2 (1 + η) δ - (1 - 2η) ‖r‖)` (HNS Prop. 2.2).
2. `landweber_discrepancy_stop`: for `δ > 0` and `2 (1 + η) < (1 - 2η) τ` the Morozov stopping
   index exists, `k_* ω c(η,τ) (τδ)² ≤ ‖x₀ - x†‖²` (so `k_* = O(δ⁻²)`), and the error is
   monotonically nonincreasing up to `k_*`.
3. `landweber_tendsto_solution`: for exact data and `0 ≤ η < 1/2` the iterates converge to a
   solution of `F x = y` in the ball around `x†` through `x₀` (HNS Thm. 2.4), with square-summable
   residuals.
4. `landweber_discrepancy_regularization`: Landweber with the discrepancy principle is a
   convergent regularisation method: for every `δ_n → 0`, the stopped noisy iterates converge to
   the exact-data limit (HNS Thm. 2.6). Needs the ball inside the interior of `D` and `F'`
   continuous on `D`.
5. `LopingKaczmarz.lkIter_discrepancy_stop`: the loping Landweber–Kaczmarz iteration over `p`
   views stops by itself: there is `k_*` with `‖y^δ_i - F_i x_{k_*}‖ ≤ τδ` for **every** view,
   the iteration is stationary from `k_*` on, and `k_* ω c(η,τ) (τδ)² ≤ p ‖x₀ - x†‖²`.
   `LopingKaczmarz.lkIter_exact_descent`: exact multi-view data give monotone errors and
   square-summable active-view residuals.
6. `linearLandweber_rate`: linear `A` with `‖A‖ ≤ 1`, exact data, source condition
   `x₀ - x† = A^* w`: `(k + 1) ‖A x_k - y‖² ≤ ‖w‖²` and `(k + 1) ‖x_k - x†‖⁴ ≤ ‖w‖⁴`.

## Scope (not attacked)

* Convergence of the cyclic Kaczmarz iteration for exact data and the regularisation property
  of the loping Kaczmarz iteration (only stopping, monotonicity and residual budgets are proved).
* Identification of the limit as the `x₀`-minimum-norm solution (needs
  `N(F'(x†)) ⊆ N(F'(x))`).
* Rates for the nonlinear iteration and for noisy data; the optimal spectral linear rate
  `‖x_k - x†‖ = O(k^{-1/2})` (the elementary `O(k^{-1/4})` above is what is proved).
* Verifying the cone condition for any concrete scattering forward map.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND

open Filter Topology Metric ContinuousLinearMap

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-! ## Section 1: tangential cone condition and one Landweber step -/

/-- The tangential cone condition (Hanke–Neubauer–Scherzer) on a set `D` with constant `η`:
`‖F x' - F x - F' x (x' - x)‖ ≤ η ‖F x' - F x‖` for all `x, x' ∈ D`. No differentiability of
`F` is assumed; `F'` is any family of bounded operators satisfying the cone condition (for
instance the Fréchet derivative, when it satisfies it). -/
def TangentialCone (F : X → Y) (F' : X → X →L[ℝ] Y) (D : Set X) (η : ℝ) : Prop :=
  ∀ x ∈ D, ∀ x' ∈ D, ‖F x' - F x - F' x (x' - x)‖ ≤ η * ‖F x' - F x‖

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Every bounded linear forward map satisfies the cone condition with `η = 0` on any set, so all
results below apply (non-vacuously) to linear multi-view problems. -/
theorem tangentialCone_linear (A : X →L[ℝ] Y) (D : Set X) :
    TangentialCone (fun x => A x) (fun _ => A) D 0 := by
  intro x _ x' _
  simp [map_sub]

/-- One (damped) Landweber step `x ↦ x + ω F'(x)^* (y^δ - F x)`. -/
def landweberStep (F : X → Y) (F' : X → X →L[ℝ] Y) (ω : ℝ) (yδ : Y) (x : X) : X :=
  x + ω • adjoint (F' x) (yδ - F x)

/-- The nonlinear Landweber iteration started at `x₀`. -/
def landweberIter (F : X → Y) (F' : X → X →L[ℝ] Y) (ω : ℝ) (yδ : Y) (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => landweberStep F F' ω yδ (landweberIter F F' ω yδ x₀ k)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Cone condition, upper half: `‖F' x (x' - x)‖ ≤ (1 + η) ‖F x' - F x‖`. -/
theorem norm_deriv_le_of_tangentialCone {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η : ℝ}
    (hT : TangentialCone F F' D η) {x x' : X} (hx : x ∈ D) (hx' : x' ∈ D) :
    ‖F' x (x' - x)‖ ≤ (1 + η) * ‖F x' - F x‖ := by
  have h := hT x hx x' hx'
  have : ‖F' x (x' - x)‖ ≤ ‖F x' - F x‖ + ‖F x' - F x - F' x (x' - x)‖ := by
    have := norm_sub_le (F x' - F x) (F x' - F x - F' x (x' - x))
    simpa using this
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Cone condition, lower half: `(1 - η) ‖F x' - F x‖ ≤ ‖F' x (x' - x)‖`. In particular `F` is
continuous within `D` at every point of `D` when `η < 1`. -/
theorem norm_sub_le_of_tangentialCone {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η : ℝ}
    (hT : TangentialCone F F' D η) {x x' : X} (hx : x ∈ D) (hx' : x' ∈ D) :
    (1 - η) * ‖F x' - F x‖ ≤ ‖F' x (x' - x)‖ := by
  have h := hT x hx x' hx'
  have : ‖F x' - F x‖ ≤ ‖F x' - F x - F' x (x' - x)‖ + ‖F' x (x' - x)‖ := by
    have := norm_add_le (F x' - F x - F' x (x' - x)) (F' x (x' - x))
    simpa using this
  linarith

/-- **One-step error identity bound** (Hanke–Neubauer–Scherzer, Prop. 2.2). If `x, x† ∈ D`,
`‖y^δ - F x†‖ ≤ δ`, and `0 ≤ ω`, `ω ‖F' x‖² ≤ 1`, then with `r = y^δ - F x`,
`‖x⁺ - x†‖² ≤ ‖x - x†‖² + ω ‖r‖ (2 (1 + η) δ - (1 - 2η) ‖r‖)`. -/
theorem landweberStep_sq_le {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω δ : ℝ}
    {yδ : Y} {x xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hx : x ∈ D)
    (hxd : xd ∈ D) (hω0 : 0 ≤ ω) (hω : ω * ‖F' x‖ ^ 2 ≤ 1) (hδ : ‖yδ - F xd‖ ≤ δ) :
    ‖landweberStep F F' ω yδ x - xd‖ ^ 2 ≤
      ‖x - xd‖ ^ 2 + ω * ‖yδ - F x‖ * (2 * (1 + η) * δ - (1 - 2 * η) * ‖yδ - F x‖) := by
  set A := F' x
  set r := yδ - F x
  set h := x - xd
  have hstep : landweberStep F F' ω yδ x - xd = h + ω • adjoint A r := by
    simp only [landweberStep, h, A, r]; abel
  have hinner : inner ℝ h (ω • adjoint A r) = ω * inner ℝ (A h) r := by
    rw [real_inner_smul_right, adjoint_inner_right]
  have hnA : ‖adjoint A r‖ ≤ ‖A‖ * ‖r‖ := by
    have := (adjoint A).le_opNorm r
    rwa [LinearIsometryEquiv.norm_map adjoint A] at this
  have hsq : ‖ω • adjoint A r‖ ^ 2 ≤ ω * ‖r‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hω0, mul_pow]
    have h1 : ‖adjoint A r‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖r‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hnA 2
    calc ω ^ 2 * ‖adjoint A r‖ ^ 2 ≤ ω ^ 2 * (‖A‖ ^ 2 * ‖r‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg ω)
      _ = ω * (ω * ‖A‖ ^ 2) * ‖r‖ ^ 2 := by ring
      _ ≤ ω * 1 * ‖r‖ ^ 2 := by gcongr
      _ = ω * ‖r‖ ^ 2 := by ring
  -- `A h + r` splits into the noise and the linearisation error at `x` towards `xd`.
  have hsplit : A h + r = (yδ - F xd) + (F xd - F x - A (xd - x)) := by
    have : A h = - A (xd - x) := by
      rw [← map_neg]; congr 1; simp only [h]; abel
    rw [this]; simp only [r]; abel
  have hlin : ‖F xd - F x - A (xd - x)‖ ≤ η * ‖F xd - F x‖ := hT x hx xd hxd
  have hFF : ‖F xd - F x‖ ≤ δ + ‖r‖ := by
    have : F xd - F x = -(yδ - F xd) + r := by simp only [r]; abel
    rw [this]
    calc ‖-(yδ - F xd) + r‖ ≤ ‖-(yδ - F xd)‖ + ‖r‖ := norm_add_le _ _
      _ ≤ δ + ‖r‖ := by rw [norm_neg]; linarith
  have hAhr : ‖A h + r‖ ≤ δ + η * (δ + ‖r‖) := by
    rw [hsplit]
    calc _ ≤ ‖yδ - F xd‖ + ‖F xd - F x - A (xd - x)‖ := norm_add_le _ _
      _ ≤ δ + η * (δ + ‖r‖) := by
        have := mul_le_mul_of_nonneg_left hFF hη
        linarith
  have hip : inner ℝ (A h + r) r ≤ (δ + η * (δ + ‖r‖)) * ‖r‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hAhr (norm_nonneg _))
  have hexp : inner ℝ (A h + r) r = inner ℝ (A h) r + ‖r‖ ^ 2 := by
    rw [inner_add_left, real_inner_self_eq_norm_sq]
  rw [hstep, norm_add_pow_two_real, hinner]
  have hωip := mul_le_mul_of_nonneg_left hip hω0
  nlinarith [hsq, hωip, hexp]

/-! ## Section 2: monotonicity, Morozov discrepancy stopping, exact-data descent -/

omit [InnerProductSpace ℝ X] [CompleteSpace X] in
/-- Generic descent bookkeeping: if every step taken from a point of `D` decreases the squared
error to `xd` by `a i ≥ 0`, and `D` contains the closed ball around `xd` through `x 0`, then the
first `n` iterates stay in that ball, the errors are nonincreasing, and the decrements sum to at
most the initial squared error. -/
theorem descent_of_step {x : ℕ → X} {xd : X} {D : Set X} {a : ℕ → ℝ} {n : ℕ}
    (hball : closedBall xd ‖x 0 - xd‖ ⊆ D)
    (hstep : ∀ i < n, x i ∈ D → 0 ≤ a i ∧ ‖x (i + 1) - xd‖ ^ 2 + a i ≤ ‖x i - xd‖ ^ 2) :
    (∀ i ≤ n, x i ∈ closedBall xd ‖x 0 - xd‖) ∧ (∀ i < n, ‖x (i + 1) - xd‖ ≤ ‖x i - xd‖) ∧
      ‖x n - xd‖ ^ 2 + ∑ i ∈ Finset.range n, a i ≤ ‖x 0 - xd‖ ^ 2 := by
  induction n with
  | zero =>
    refine ⟨fun i hi => ?_, fun i hi => absurd hi (Nat.not_lt_zero _), by simp⟩
    rw [Nat.le_zero.mp hi, mem_closedBall, dist_eq_norm]
  | succ n ih =>
    obtain ⟨hb, hm, hs⟩ := ih (fun i hi => hstep i (Nat.lt_succ_of_lt hi))
    have hxn : x n ∈ D := hball (hb n le_rfl)
    obtain ⟨ha, hn⟩ := hstep n (Nat.lt_succ_self n) hxn
    have hle : ‖x (n + 1) - xd‖ ≤ ‖x n - xd‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)
    refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
    · rcases Nat.lt_or_eq_of_le hi with hi | rfl
      · exact hb i (Nat.lt_succ_iff.mp hi)
      · have := hb n le_rfl
        rw [mem_closedBall, dist_eq_norm] at this ⊢
        exact hle.trans this
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hi | rfl
      · exact hm i hi
      · exact hle
    · rw [Finset.sum_range_succ]; linarith

/-- The constant `c(η, τ) = 1 - 2η - 2(1 + η)/τ` of the discrepancy-principle descent. -/
def lkConst (η τ : ℝ) : ℝ := 1 - 2 * η - 2 * (1 + η) / τ

/-- For `0 < τ`, the condition `2 (1 + η) < (1 - 2η) τ` forces `η < 1/2`. -/
theorem one_sub_two_mul_pos {η τ : ℝ} (hτ0 : 0 < τ)
    (hτ : 2 * (1 + η) < (1 - 2 * η) * τ) : 0 < 1 - 2 * η := by
  by_contra h
  have h' : (1 - 2 * η) * τ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) hτ0.le
  linarith

/-- Under `0 < τ` and `2 (1 + η) < (1 - 2η) τ` (equivalently `η < 1/2` and
`τ > 2 (1 + η)/(1 - 2η)`), the descent constant is positive. -/
theorem lkConst_pos {η τ : ℝ} (hτ0 : 0 < τ)
    (hτ : 2 * (1 + η) < (1 - 2 * η) * τ) : 0 < lkConst η τ := by
  unfold lkConst
  rw [sub_pos, div_lt_iff₀ hτ0]; linarith

/-- One step under the discrepancy condition `τ δ < ‖y^δ - F x‖` decreases the squared error by
at least `ω c(η, τ) ‖y^δ - F x‖²`. -/
theorem landweberStep_descent {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω δ τ : ℝ}
    {yδ : Y} {x xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hτ0 : 0 < τ) (hx : x ∈ D)
    (hxd : xd ∈ D) (hω0 : 0 ≤ ω) (hω : ω * ‖F' x‖ ^ 2 ≤ 1) (hδ : ‖yδ - F xd‖ ≤ δ)
    (hdisc : τ * δ < ‖yδ - F x‖) :
    ‖landweberStep F F' ω yδ x - xd‖ ^ 2 + ω * lkConst η τ * ‖yδ - F x‖ ^ 2 ≤
      ‖x - xd‖ ^ 2 := by
  have h1 := landweberStep_sq_le hT hη hx hxd hω0 hω hδ
  set r := ‖yδ - F x‖
  have hr0 : 0 ≤ r := norm_nonneg _
  -- `2 (1 + η) δ ≤ (2 (1 + η) / τ) r`
  have hkey : 2 * (1 + η) * δ ≤ 2 * (1 + η) / τ * r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hτ0]
    nlinarith
  have : ω * r * (2 * (1 + η) * δ - (1 - 2 * η) * r) ≤ -(ω * lkConst η τ * r ^ 2) := by
    unfold lkConst
    have : 2 * (1 + η) * δ - (1 - 2 * η) * r ≤ -((1 - 2 * η - 2 * (1 + η) / τ) * r) := by
      nlinarith
    have hωr : 0 ≤ ω * r := mul_nonneg hω0 hr0
    nlinarith [mul_le_mul_of_nonneg_left this hωr]
  linarith

/-- **Noisy data, before the discrepancy stop.** As long as all residuals exceed `τ δ`, the
Landweber iterates stay in the ball around `x†` through `x₀`, the errors `‖x_k - x†‖` are
nonincreasing, and `‖x_n - x†‖² + ω c(η,τ) ∑_{k<n} ‖y^δ - F x_k‖² ≤ ‖x₀ - x†‖²`. -/
theorem landweber_discrepancy_descent {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X}
    {η ω δ τ : ℝ} {yδ : Y} {x₀ xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η)
    (hτ0 : 0 < τ) (hτ : 2 * (1 + η) < (1 - 2 * η) * τ) (hball : closedBall xd ‖x₀ - xd‖ ⊆ D)
    (hω0 : 0 ≤ ω) (hω : ∀ x ∈ D, ω * ‖F' x‖ ^ 2 ≤ 1) (hδ : ‖yδ - F xd‖ ≤ δ) {n : ℕ}
    (hdisc : ∀ k < n, τ * δ < ‖yδ - F (landweberIter F F' ω yδ x₀ k)‖) :
    (∀ k ≤ n, landweberIter F F' ω yδ x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k < n, ‖landweberIter F F' ω yδ x₀ (k + 1) - xd‖ ≤
        ‖landweberIter F F' ω yδ x₀ k - xd‖) ∧
      ‖landweberIter F F' ω yδ x₀ n - xd‖ ^ 2 +
        ∑ k ∈ Finset.range n, ω * lkConst η τ * ‖yδ - F (landweberIter F F' ω yδ x₀ k)‖ ^ 2
        ≤ ‖x₀ - xd‖ ^ 2 := by
  have hxd : xd ∈ D := hball (mem_closedBall_self (norm_nonneg _))
  exact descent_of_step (x := landweberIter F F' ω yδ x₀) hball fun k hk hxk =>
    ⟨mul_nonneg (mul_nonneg hω0 (lkConst_pos hτ0 hτ).le) (sq_nonneg _),
      landweberStep_descent hT hη hτ0 hxk hxd hω0 (hω _ hxk) hδ (hdisc k hk)⟩

/-- **Morozov discrepancy principle terminates.** For noisy data `‖y^δ - F x†‖ ≤ δ` with `δ > 0`,
the stopping index `k_*` (the first `k` with `‖y^δ - F x_k‖ ≤ τ δ`) exists and satisfies
`k_* · ω c(η,τ) (τ δ)² ≤ ‖x₀ - x†‖²`, i.e. `k_* = O(δ⁻²)`; up to `k_*` the iterates stay in the
ball and the error is monotonically nonincreasing. -/
theorem landweber_discrepancy_stop {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X}
    {η ω δ τ : ℝ} {yδ : Y} {x₀ xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η)
    (hτ0 : 0 < τ) (hτ : 2 * (1 + η) < (1 - 2 * η) * τ) (hball : closedBall xd ‖x₀ - xd‖ ⊆ D)
    (hω0 : 0 < ω) (hω : ∀ x ∈ D, ω * ‖F' x‖ ^ 2 ≤ 1) (hδ0 : 0 < δ)
    (hδ : ‖yδ - F xd‖ ≤ δ) :
    ∃ kstar : ℕ, ‖yδ - F (landweberIter F F' ω yδ x₀ kstar)‖ ≤ τ * δ ∧
      (∀ k < kstar, τ * δ < ‖yδ - F (landweberIter F F' ω yδ x₀ k)‖) ∧
      (kstar : ℝ) * (ω * lkConst η τ * (τ * δ) ^ 2) ≤ ‖x₀ - xd‖ ^ 2 ∧
      (∀ k ≤ kstar, landweberIter F F' ω yδ x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k < kstar, ‖landweberIter F F' ω yδ x₀ (k + 1) - xd‖ ≤
        ‖landweberIter F F' ω yδ x₀ k - xd‖) := by
  set x := landweberIter F F' ω yδ x₀
  have hc := lkConst_pos hτ0 hτ
  have hq : 0 < ω * lkConst η τ * (τ * δ) ^ 2 := by positivity
  -- the bound along any stretch on which the discrepancy has not yet been reached
  have hbound : ∀ n, (∀ k < n, τ * δ < ‖yδ - F (x k)‖) →
      (n : ℝ) * (ω * lkConst η τ * (τ * δ) ^ 2) ≤ ‖x₀ - xd‖ ^ 2 := by
    intro n hn
    obtain ⟨-, -, hs⟩ := landweber_discrepancy_descent hT hη hτ0 hτ hball hω0.le hω hδ hn
    have hsum : (n : ℝ) * (ω * lkConst η τ * (τ * δ) ^ 2) ≤
        ∑ k ∈ Finset.range n, ω * lkConst η τ * ‖yδ - F (x k)‖ ^ 2 := by
      have := Finset.card_nsmul_le_sum (Finset.range n)
        (fun k => ω * lkConst η τ * ‖yδ - F (x k)‖ ^ 2) (ω * lkConst η τ * (τ * δ) ^ 2)
        (fun k hk => by
          have h1 := hn k (Finset.mem_range.mp hk)
          have h2 : (τ * δ) ^ 2 ≤ ‖yδ - F (x k)‖ ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1.le 2
          exact mul_le_mul_of_nonneg_left h2 (by positivity))
      simpa [nsmul_eq_mul] using this
    nlinarith [sq_nonneg ‖x n - xd‖]
  have hex : ∃ k, ‖yδ - F (x k)‖ ≤ τ * δ := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := exists_nat_gt (‖x₀ - xd‖ ^ 2 / (ω * lkConst η τ * (τ * δ) ^ 2))
    have := hbound n (fun k _ => h k)
    rw [div_lt_iff₀ hq] at hn
    linarith
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, fun k hk => ?_, ?_, ?_, ?_⟩
  · exact lt_of_not_ge (Nat.find_min hex hk)
  · exact hbound _ fun k hk => lt_of_not_ge (Nat.find_min hex hk)
  · exact (landweber_discrepancy_descent hT hη hτ0 hτ hball hω0.le hω hδ
      fun k hk => lt_of_not_ge (Nat.find_min hex hk)).1
  · exact (landweber_discrepancy_descent hT hη hτ0 hτ hball hω0.le hω hδ
      fun k hk => lt_of_not_ge (Nat.find_min hex hk)).2.1

/-- **Exact data descent.** With `y = F x†` exactly and `0 ≤ η < 1/2`, every Landweber iterate
stays in the ball around `x†` through `x₀`, the error is monotonically nonincreasing, and
`‖x_n - x†‖² + ω (1 - 2η) ∑_{k<n} ‖y - F x_k‖² ≤ ‖x₀ - x†‖²` for every `n`. -/
theorem landweber_exact_descent {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω : ℝ}
    {x₀ xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hη2 : η < 1 / 2)
    (hball : closedBall xd ‖x₀ - xd‖ ⊆ D) (hω0 : 0 ≤ ω) (hω : ∀ x ∈ D, ω * ‖F' x‖ ^ 2 ≤ 1)
    (n : ℕ) :
    (∀ k ≤ n, landweberIter F F' ω (F xd) x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k < n, ‖landweberIter F F' ω (F xd) x₀ (k + 1) - xd‖ ≤
        ‖landweberIter F F' ω (F xd) x₀ k - xd‖) ∧
      ‖landweberIter F F' ω (F xd) x₀ n - xd‖ ^ 2 +
        ∑ k ∈ Finset.range n, ω * (1 - 2 * η) * ‖F xd - F (landweberIter F F' ω (F xd) x₀ k)‖ ^ 2
        ≤ ‖x₀ - xd‖ ^ 2 := by
  have hxd : xd ∈ D := hball (mem_closedBall_self (norm_nonneg _))
  refine descent_of_step (x := landweberIter F F' ω (F xd) x₀) hball fun k _ hxk => ⟨?_, ?_⟩
  · exact mul_nonneg (mul_nonneg hω0 (by linarith)) (sq_nonneg _)
  · have := landweberStep_sq_le (yδ := F xd) (δ := 0) hT hη hxk hxd hω0 (hω _ hxk)
      (by simp)
    simp only [landweberIter]
    nlinarith [this]

/-! ## Section 3: convergence for exact data (Hanke–Neubauer–Scherzer, Thm. 2.4) -/

/-- The inner product of one exact-data Landweber increment at `x` with an error `z - x†` is
controlled by residuals only: `|⟪x⁺ - x, z - x†⟫| ≤ ω (1 + η) ‖r(x)‖ (2 ‖r(x)‖ + ‖r(z)‖)`,
where `r(·) = F x† - F ·`. -/
theorem abs_inner_landweberStep_le {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω : ℝ}
    {x z xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hx : x ∈ D) (hz : z ∈ D)
    (hxd : xd ∈ D) (hω0 : 0 ≤ ω) :
    |inner ℝ (landweberStep F F' ω (F xd) x - x) (z - xd)| ≤
      ω * (1 + η) * ‖F xd - F x‖ * (2 * ‖F xd - F x‖ + ‖F xd - F z‖) := by
  set A := F' x
  set r := F xd - F x
  have hinc : landweberStep F F' ω (F xd) x - x = ω • adjoint A r := by
    simp only [landweberStep, A, r]; abel
  rw [hinc, real_inner_smul_left, adjoint_inner_left, abs_mul, abs_of_nonneg hω0]
  have hsplit : A (z - xd) = A (z - x) - A (xd - x) := by
    rw [← map_sub]; congr 1; abel
  have h1 : ‖A (z - x)‖ ≤ (1 + η) * (‖r‖ + ‖F xd - F z‖) := by
    refine (norm_deriv_le_of_tangentialCone hT hx hz).trans ?_
    have : F z - F x = r - (F xd - F z) := by simp only [r]; abel
    rw [this]
    exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by linarith)
  have h2 : ‖A (xd - x)‖ ≤ (1 + η) * ‖r‖ := norm_deriv_le_of_tangentialCone hT hx hxd
  have hA : ‖A (z - xd)‖ ≤ (1 + η) * (2 * ‖r‖ + ‖F xd - F z‖) := by
    rw [hsplit]
    calc _ ≤ ‖A (z - x)‖ + ‖A (xd - x)‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  calc ω * |inner ℝ r (A (z - xd))| ≤ ω * (‖r‖ * ‖A (z - xd)‖) :=
        mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hω0
    _ ≤ ω * (‖r‖ * ((1 + η) * (2 * ‖r‖ + ‖F xd - F z‖))) := by
        gcongr
    _ = _ := by ring

/-- **Convergence of the nonlinear Landweber iteration for exact data** (Hanke–Neubauer–Scherzer
1995, Thm. 2.4). Let `F x† = y`, let the tangential cone condition hold on `D` with
`0 ≤ η < 1/2`, let `0 < ω` with `ω ‖F' x‖² ≤ 1` on `D`, and let `D` contain the closed ball
around `x†` through `x₀`. Then the Landweber iterates converge to a solution `x*` of `F x = y`
lying in that ball, and the residuals are square summable. -/
theorem landweber_tendsto_solution {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω : ℝ}
    {x₀ xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hη2 : η < 1 / 2)
    (hball : closedBall xd ‖x₀ - xd‖ ⊆ D) (hω0 : 0 < ω) (hω : ∀ x ∈ D, ω * ‖F' x‖ ^ 2 ≤ 1) :
    ∃ xs ∈ closedBall xd ‖x₀ - xd‖, F xs = F xd ∧
      Tendsto (landweberIter F F' ω (F xd) x₀) atTop (𝓝 xs) ∧
      Summable fun k => ‖F xd - F (landweberIter F F' ω (F xd) x₀ k)‖ ^ 2 := by
  set x := landweberIter F F' ω (F xd) x₀ with hxdef
  set B := closedBall xd ‖x₀ - xd‖
  set ρ : ℕ → ℝ := fun k => ‖F xd - F (x k)‖ ^ 2
  have hxd : xd ∈ D := hball (mem_closedBall_self (norm_nonneg _))
  have h12 : 0 < 1 - 2 * η := by linarith
  have hdesc := landweber_exact_descent hT hη hη2 hball hω0.le hω
  have hB : ∀ k, x k ∈ B := fun k => (hdesc k).1 k le_rfl
  have hD : ∀ k, x k ∈ D := fun k => hball (hB k)
  -- square summability of the residuals
  have hρ0 : ∀ k, 0 ≤ ρ k := fun k => sq_nonneg _
  have hsumle : ∀ n, ∑ k ∈ Finset.range n, ρ k ≤ ‖x₀ - xd‖ ^ 2 / (ω * (1 - 2 * η)) := by
    intro n
    obtain ⟨-, -, hs⟩ := hdesc n
    rw [le_div_iff₀ (by positivity), Finset.sum_mul]
    have : ∑ k ∈ Finset.range n, ρ k * (ω * (1 - 2 * η)) =
        ∑ k ∈ Finset.range n, ω * (1 - 2 * η) * ‖F xd - F (x k)‖ ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_; simp only [ρ]; ring
    rw [this]; nlinarith [sq_nonneg ‖x n - xd‖]
  have hsum : Summable ρ := summable_of_sum_range_le hρ0 hsumle
  -- monotone errors
  set a : ℕ → ℝ := fun k => ‖x k - xd‖ ^ 2
  have hanti : Antitone a := by
    refine antitone_nat_of_succ_le fun k => ?_
    have := (hdesc (k + 1)).2.1 k (Nat.lt_succ_self k)
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have hbdd : BddBelow (Set.range a) := ⟨0, by rintro _ ⟨k, rfl⟩; exact sq_nonneg _⟩
  set m := ⨅ k, a k
  have ham : Tendsto a atTop (𝓝 m) := tendsto_atTop_ciInf hanti hbdd
  have hma : ∀ k, m ≤ a k := fun k => ciInf_le hbdd k
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, ρ k
  set L := ∑' k, ρ k
  have hSL : Tendsto S atTop (𝓝 L) := hsum.hasSum.tendsto_sum_nat
  have hSle : ∀ n, S n ≤ L := fun n => hsum.sum_le_tsum (Finset.range n) (fun i _ => hρ0 i)
  set C := 3 * ω * (1 + η)
  have hC : 0 ≤ C := by positivity
  -- the key inner-product estimate, for a residual-minimising index `l`
  have hstep : ∀ i l, ‖F xd - F (x l)‖ ≤ ‖F xd - F (x i)‖ →
      |inner ℝ (x (i + 1) - x i) (x l - xd)| ≤ C * ρ i := by
    intro i l hli
    have := abs_inner_landweberStep_le hT hη (hD i) (hD l) hxd hω0.le (ω := ω)
    simp only [hxdef, landweberIter] at this ⊢
    refine this.trans ?_
    simp only [C, ρ]
    have hn : 0 ≤ ‖F xd - F (landweberIter F F' ω (F xd) x₀ i)‖ := norm_nonneg _
    have hωη : 0 ≤ ω * (1 + η) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hli (mul_nonneg hωη hn)]
  have hIco : ∀ N l j, N ≤ l → l ≤ j → (∀ i ∈ Finset.Ico l j, ‖F xd - F (x l)‖ ≤
      ‖F xd - F (x i)‖) → |inner ℝ (x j - x l) (x l - xd)| ≤ C * (L - S N) := by
    intro N l j hNl hlj hmin
    rw [← Finset.sum_Ico_sub x hlj, sum_inner]
    calc _ ≤ ∑ i ∈ Finset.Ico l j, |inner ℝ (x (i + 1) - x i) (x l - xd)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico l j, C * ρ i :=
          Finset.sum_le_sum fun i hi => hstep i l (hmin i hi)
      _ ≤ ∑ i ∈ Finset.Ico N j, C * ρ i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hNl)
            fun i _ _ => mul_nonneg hC (hρ0 i)
      _ = C * (S j - S N) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ (hNl.trans hlj)]
      _ ≤ C * (L - S N) := by gcongr; exact hSle j
  have hIco' : ∀ N l, N ≤ l → (∀ i ∈ Finset.Ico N l, ‖F xd - F (x l)‖ ≤
      ‖F xd - F (x i)‖) → |inner ℝ (x l - x N) (x l - xd)| ≤ C * (L - S N) := by
    intro N l hNl hmin
    rw [← Finset.sum_Ico_sub x hNl, sum_inner]
    calc _ ≤ ∑ i ∈ Finset.Ico N l, |inner ℝ (x (i + 1) - x i) (x l - xd)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico N l, C * ρ i :=
          Finset.sum_le_sum fun i hi => hstep i l (hmin i hi)
      _ = C * (S l - S N) := by
          rw [← Finset.mul_sum, Finset.sum_Ico_eq_sub _ hNl]
      _ ≤ C * (L - S N) := by gcongr; exact hSle l
  -- the gauge `g N → 0`
  set g : ℕ → ℝ := fun N => (a N - m) + 2 * C * (L - S N)
  have hg : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => a N - m) atTop (𝓝 0) := by
      simpa using ham.sub_const m
    have h2 : Tendsto (fun N => 2 * C * (L - S N)) atTop (𝓝 0) := by
      have : Tendsto (fun N => L - S N) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := L)).sub hSL
      simpa using this.const_mul (2 * C)
    simpa using h1.add h2
  have hcauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hg.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (ε / 2) ^ 2))).exists
    refine ⟨N, fun j hj => ?_⟩
    obtain ⟨l, hl, hlmin⟩ := (Finset.Icc N j).exists_min_image (fun i => ‖F xd - F (x i)‖)
      ⟨N, Finset.left_mem_Icc.mpr hj⟩
    obtain ⟨hNl, hlj⟩ := Finset.mem_Icc.mp hl
    have hm1 := hIco N l j hNl hlj fun i hi =>
      hlmin i (Finset.mem_Icc.mpr ⟨hNl.trans (Finset.mem_Ico.mp hi).1,
        (Finset.mem_Ico.mp hi).2.le⟩)
    have hm2 := hIco' N l hNl fun i hi =>
      hlmin i (Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hi).1,
        ((Finset.mem_Ico.mp hi).2.trans_le hlj).le⟩)
    have hLS : 0 ≤ L - S N := sub_nonneg.mpr (hSle N)
    have haN : a l ≤ a N := hanti hNl
    have hal : a j ≤ a l := hanti hlj
    -- polarisation: ‖u - v‖² = ‖v‖² - ‖u‖² + 2 ⟪u - v, u⟫ with u = x l - xd
    have hpol0 : ∀ u v : X, ‖u - v‖ ^ 2 = ‖v‖ ^ 2 - ‖u‖ ^ 2 + 2 * inner ℝ (u - v) u := by
      intro u v
      rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm]
      ring
    have hpol : ∀ v : X, ‖(x l - xd) - v‖ ^ 2 =
        ‖v‖ ^ 2 - ‖x l - xd‖ ^ 2 + 2 * inner ℝ ((x l - xd) - v) (x l - xd) :=
      fun v => hpol0 _ v
    have hjl : ‖x j - x l‖ ^ 2 ≤ g N := by
      have e2 := hpol (x j - xd)
      have e3 : (x l - xd) - (x j - xd) = -(x j - x l) := by abel
      have e4 : ‖x j - x l‖ = ‖(x l - xd) - (x j - xd)‖ := by rw [e3, norm_neg]
      rw [e4, e2, e3, inner_neg_left]
      have := neg_abs_le (inner ℝ (x j - x l) (x l - xd))
      simp only [g, a] at haN hal hma ⊢
      nlinarith [hma l]
    have hlN : ‖x l - x N‖ ^ 2 ≤ g N := by
      have e2 := hpol (x N - xd)
      have e3 : (x l - xd) - (x N - xd) = x l - x N := by abel
      rw [e3] at e2
      rw [e2]
      have := le_abs_self (inner ℝ (x l - x N) (x l - xd))
      simp only [g, a] at haN hal hma ⊢
      nlinarith [hma l]
    have hgN : g N < (ε / 2) ^ 2 := hN
    have h1 : ‖x j - x l‖ < ε / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    have h2 : ‖x l - x N‖ < ε / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (by linarith)
    rw [dist_eq_norm]
    calc ‖x j - x N‖ = ‖(x j - x l) + (x l - x N)‖ := by abel_nf
      _ ≤ ‖x j - x l‖ + ‖x l - x N‖ := norm_add_le _ _
      _ < ε := by linarith
  obtain ⟨xs, hxs⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hxsB : xs ∈ B := isClosed_closedBall.mem_of_tendsto hxs (Eventually.of_forall hB)
  have hxsD : xs ∈ D := hball hxsB
  -- residuals tend to zero
  have hres : Tendsto (fun k => F (x k)) atTop (𝓝 (F xd)) := by
    have h0 : Tendsto ρ atTop (𝓝 0) := hsum.tendsto_atTop_zero
    have h1 : Tendsto (fun k => ‖F xd - F (x k)‖) atTop (𝓝 0) := by
      have := h0.sqrt
      simpa [ρ, Real.sqrt_sq (norm_nonneg _)] using this
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa [norm_sub_rev] using h1
  -- `F` is continuous at `xs` along the iterates, by the cone condition
  have hFx : Tendsto (fun k => F (x k)) atTop (𝓝 (F xs)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle : ∀ k, ‖F (x k) - F xs‖ ≤ ‖F' xs‖ * ‖x k - xs‖ / (1 - η) := by
      intro k
      rw [le_div_iff₀ (by linarith), mul_comm]
      exact (norm_sub_le_of_tangentialCone hT hxsD (hD k)).trans ((F' xs).le_opNorm _)
    have hz : Tendsto (fun k => ‖F' xs‖ * ‖x k - xs‖ / (1 - η)) atTop (𝓝 0) := by
      have : Tendsto (fun k => ‖x k - xs‖) atTop (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero).mp hxs
      simpa using (this.const_mul ‖F' xs‖).div_const (1 - η)
    exact squeeze_zero (fun k => norm_nonneg _) hle hz
  exact ⟨xs, hxsB, tendsto_nhds_unique hFx hres, hxs, hsum⟩

/-! ## Section 4: loping Landweber–Kaczmarz iteration for `p` views -/

namespace LopingKaczmarz

variable {p : ℕ} [NeZero p]

/-- The view used at step `k` of the cyclic sweep: `k mod p`. -/
def viewIdx (p : ℕ) [NeZero p] (k : ℕ) : Fin p :=
  ⟨k % p, Nat.mod_lt _ (Nat.pos_of_neZero p)⟩

/-- One loping Landweber–Kaczmarz step (Haltmeier–Leitão–Scherzer 2007): at step `k` use view
`i = k mod p`, and take a Landweber step for that view only if its residual exceeds `τ δ`;
otherwise skip (the "loping" switch `ω_k ∈ {0, ω}`). -/
def lkStep (F : Fin p → X → Y) (F' : Fin p → X → X →L[ℝ] Y) (ω τ δ : ℝ) (yδ : Fin p → Y)
    (k : ℕ) (x : X) : X :=
  if τ * δ < ‖yδ (viewIdx p k) - F (viewIdx p k) x‖ then
    landweberStep (F (viewIdx p k)) (F' (viewIdx p k)) ω (yδ (viewIdx p k)) x
  else x

/-- The loping Landweber–Kaczmarz iteration started at `x₀`. With `δ = 0` it is the plain
cyclic Landweber–Kaczmarz iteration (a step with zero residual does not move). -/
def lkIter (F : Fin p → X → Y) (F' : Fin p → X → X →L[ℝ] Y) (ω τ δ : ℝ) (yδ : Fin p → Y)
    (x₀ : X) : ℕ → X
  | 0 => x₀
  | k + 1 => lkStep F F' ω τ δ yδ k (lkIter F F' ω τ δ yδ x₀ k)

/-- The squared-error gain of step `k` from `x`: `ω c(η,τ) ‖r‖²` if the step is taken, else `0`. -/
def lkGain (F : Fin p → X → Y) (ω η τ δ : ℝ) (yδ : Fin p → Y) (k : ℕ) (x : X) : ℝ :=
  if τ * δ < ‖yδ (viewIdx p k) - F (viewIdx p k) x‖ then
    ω * lkConst η τ * ‖yδ (viewIdx p k) - F (viewIdx p k) x‖ ^ 2
  else 0

/-- One loping step decreases the squared error by its gain. -/
theorem lkStep_descent {F : Fin p → X → Y} {F' : Fin p → X → X →L[ℝ] Y} {D : Set X}
    {η ω δ τ : ℝ} {yδ : Fin p → Y} {x xd : X} (hT : ∀ i, TangentialCone (F i) (F' i) D η)
    (hη : 0 ≤ η) (hτ0 : 0 < τ) (hx : x ∈ D) (hxd : xd ∈ D) (hω0 : 0 ≤ ω)
    (hω : ∀ i, ∀ x ∈ D, ω * ‖F' i x‖ ^ 2 ≤ 1) (hδ : ∀ i, ‖yδ i - F i xd‖ ≤ δ) (k : ℕ) :
    ‖lkStep F F' ω τ δ yδ k x - xd‖ ^ 2 + lkGain F ω η τ δ yδ k x ≤ ‖x - xd‖ ^ 2 := by
  unfold lkStep lkGain
  split_ifs with h
  · exact landweberStep_descent (hT _) hη hτ0 hx hxd hω0 (hω _ _ hx) (hδ _) h
  · simp

/-- **Loping Landweber–Kaczmarz: monotonicity and gain budget.** For noisy multi-view data
`‖y^δ_i - F_i x†‖ ≤ δ`, all iterates stay in the ball around `x†` through `x₀`, the error is
nonincreasing at every step, and the total gain is at most `‖x₀ - x†‖²`. -/
theorem lkIter_descent {F : Fin p → X → Y} {F' : Fin p → X → X →L[ℝ] Y} {D : Set X}
    {η ω δ τ : ℝ} {yδ : Fin p → Y} {x₀ xd : X} (hT : ∀ i, TangentialCone (F i) (F' i) D η)
    (hη : 0 ≤ η) (hτ0 : 0 < τ) (hτ : 2 * (1 + η) < (1 - 2 * η) * τ)
    (hball : closedBall xd ‖x₀ - xd‖ ⊆ D) (hω0 : 0 ≤ ω)
    (hω : ∀ i, ∀ x ∈ D, ω * ‖F' i x‖ ^ 2 ≤ 1) (hδ : ∀ i, ‖yδ i - F i xd‖ ≤ δ) (n : ℕ) :
    (∀ k ≤ n, lkIter F F' ω τ δ yδ x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k < n, ‖lkIter F F' ω τ δ yδ x₀ (k + 1) - xd‖ ≤ ‖lkIter F F' ω τ δ yδ x₀ k - xd‖) ∧
      ‖lkIter F F' ω τ δ yδ x₀ n - xd‖ ^ 2 +
        ∑ k ∈ Finset.range n, lkGain F ω η τ δ yδ k (lkIter F F' ω τ δ yδ x₀ k)
        ≤ ‖x₀ - xd‖ ^ 2 := by
  have hxd : xd ∈ D := hball (mem_closedBall_self (norm_nonneg _))
  refine descent_of_step (x := lkIter F F' ω τ δ yδ x₀) hball fun k _ hxk => ⟨?_, ?_⟩
  · unfold lkGain; split_ifs
    · exact mul_nonneg (mul_nonneg hω0 (lkConst_pos hτ0 hτ).le) (sq_nonneg _)
    · exact le_rfl
  · exact lkStep_descent hT hη hτ0 hxk hxd hω0 hω hδ k

/-- **Loping Landweber–Kaczmarz stops by itself, at the multi-view discrepancy principle.**
For `δ > 0`, `0 ≤ η`, `0 < τ`, `2 (1 + η) < (1 - 2η) τ`, there is a stopping index `k_*` with:
every view satisfies the discrepancy `‖y^δ_i - F_i x_{k_*}‖ ≤ τ δ`; the iteration is stationary
from `k_*` on; `k_* · ω c(η,τ) (τ δ)² ≤ p ‖x₀ - x†‖²` (so `k_* = O(p δ⁻²)`); and all iterates
stay in the ball with nonincreasing error. -/
theorem lkIter_discrepancy_stop {F : Fin p → X → Y} {F' : Fin p → X → X →L[ℝ] Y} {D : Set X}
    {η ω δ τ : ℝ} {yδ : Fin p → Y} {x₀ xd : X} (hT : ∀ i, TangentialCone (F i) (F' i) D η)
    (hη : 0 ≤ η) (hτ0 : 0 < τ) (hτ : 2 * (1 + η) < (1 - 2 * η) * τ)
    (hball : closedBall xd ‖x₀ - xd‖ ⊆ D) (hω0 : 0 < ω)
    (hω : ∀ i, ∀ x ∈ D, ω * ‖F' i x‖ ^ 2 ≤ 1) (hδ0 : 0 < δ) (hδ : ∀ i, ‖yδ i - F i xd‖ ≤ δ) :
    ∃ kstar : ℕ, (∀ i, ‖yδ i - F i (lkIter F F' ω τ δ yδ x₀ kstar)‖ ≤ τ * δ) ∧
      (∀ k, kstar ≤ k → lkIter F F' ω τ δ yδ x₀ k = lkIter F F' ω τ δ yδ x₀ kstar) ∧
      (kstar : ℝ) * (ω * lkConst η τ * (τ * δ) ^ 2) ≤ p * ‖x₀ - xd‖ ^ 2 ∧
      (∀ k, lkIter F F' ω τ δ yδ x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k, ‖lkIter F F' ω τ δ yδ x₀ (k + 1) - xd‖ ≤ ‖lkIter F F' ω τ δ yδ x₀ k - xd‖) := by
  set x := lkIter F F' ω τ δ yδ x₀ with hxdef
  set a : ℕ → ℝ := fun k => lkGain F ω η τ δ yδ k (x k)
  set q := ω * lkConst η τ * (τ * δ) ^ 2
  have hc := lkConst_pos hτ0 hτ
  have hq : 0 < q := by positivity
  have hp : 0 < p := Nat.pos_of_neZero p
  have hdesc := lkIter_descent hT hη hτ0 hτ hball hω0.le hω hδ
  have ha0 : ∀ k, 0 ≤ a k := by
    intro k; simp only [a, lkGain]; split_ifs
    · exact mul_nonneg (mul_nonneg hω0.le hc.le) (sq_nonneg _)
    · exact le_rfl
  -- an active step gains at least `q`
  set act : ℕ → Prop := fun k => τ * δ < ‖yδ (viewIdx p k) - F (viewIdx p k) (x k)‖
  have hact : ∀ k, act k → q ≤ a k := by
    intro k hk
    simp only [a, lkGain, act] at hk ⊢
    simp only [hk, ↓reduceIte]
    have : (τ * δ) ^ 2 ≤ ‖yδ (viewIdx p k) - F (viewIdx p k) (x k)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hk.le 2
    exact mul_le_mul_of_nonneg_left this (mul_nonneg hω0.le hc.le)
  -- if every cycle below `M` has an active step, then `M q ≤ ‖x₀ - x†‖²`
  have hcount : ∀ M, (∀ m < M, ∃ j < p, act (m * p + j)) →
      (M : ℝ) * q ≤ ∑ k ∈ Finset.range (M * p), a k := by
    intro M
    induction M with
    | zero => intro _; simp
    | succ M ih =>
      intro hM
      have h1 := ih fun m hm => hM m (Nat.lt_succ_of_lt hm)
      obtain ⟨j, hj, hjact⟩ := hM M (Nat.lt_succ_self M)
      have hsplit : ∑ k ∈ Finset.range ((M + 1) * p), a k =
          ∑ k ∈ Finset.range (M * p), a k + ∑ k ∈ Finset.Ico (M * p) ((M + 1) * p), a k := by
        rw [Finset.sum_range_add_sum_Ico _ (Nat.mul_le_mul_right p (Nat.le_succ M))]
      have hblock : q ≤ ∑ k ∈ Finset.Ico (M * p) ((M + 1) * p), a k := by
        refine (hact _ hjact).trans (Finset.single_le_sum (fun k _ => ha0 k) ?_)
        rw [Finset.mem_Ico]; constructor
        · omega
        · rw [Nat.succ_mul]; omega
      rw [hsplit]; push_cast; linarith
  have hbudget : ∀ M, (∀ m < M, ∃ j < p, act (m * p + j)) → (M : ℝ) * q ≤ ‖x₀ - xd‖ ^ 2 := by
    intro M hM
    have h1 := hcount M hM
    obtain ⟨-, -, h2⟩ := hdesc (M * p)
    nlinarith [sq_nonneg ‖x (M * p) - xd‖]
  -- some cycle has no active step
  have hex : ∃ M, ∀ j < p, ¬ act (M * p + j) := by
    by_contra h
    push Not at h
    obtain ⟨M, hM⟩ := exists_nat_gt (‖x₀ - xd‖ ^ 2 / q)
    have := hbudget M fun m _ => h m
    rw [div_lt_iff₀ hq] at hM
    linarith
  classical
  set M := Nat.find hex
  have hMspec : ∀ j < p, ¬ act (M * p + j) := Nat.find_spec hex
  -- the iterate is frozen during cycle `M`
  have hfrozen : ∀ j ≤ p, x (M * p + j) = x (M * p) := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      have hj' : j < p := hj
      have hskip := hMspec j hj'
      change lkStep F F' ω τ δ yδ (M * p + j) (x (M * p + j)) = x (M * p)
      unfold lkStep
      split_ifs with hc
      · exact absurd hc hskip
      · exact ih hj'.le
  have hdisc : ∀ i : Fin p, ‖yδ i - F i (x (M * p))‖ ≤ τ * δ := by
    intro i
    have hskip := hMspec i.1 i.2
    have hv : viewIdx p (M * p + i.1) = i := by
      ext; simp [viewIdx, Nat.mul_add_mod_of_lt i.2]
    simp only [act, hv, hfrozen i.1 i.2.le] at hskip
    exact not_lt.mp hskip
  refine ⟨M * p, hdisc, ?_, ?_, fun k => (hdesc k).1 k le_rfl,
    fun k => (hdesc (k + 1)).2.1 k (Nat.lt_succ_self k)⟩
  · intro k hk
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction t with
    | zero => rfl
    | succ t ih =>
      change lkStep F F' ω τ δ yδ (M * p + t) (x (M * p + t)) = x (M * p)
      have ht := ih (Nat.le_add_right _ _)
      unfold lkStep
      rw [ht]
      simp only [not_lt.mpr (hdisc _), ↓reduceIte]
  · have hM := hbudget M fun m hm => by
      have := Nat.find_min hex hm
      push Not at this
      exact this
    push_cast
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hx0 : 0 ≤ ‖x₀ - xd‖ ^ 2 := sq_nonneg _
    nlinarith

/-- **Exact multi-view data: cyclic Landweber–Kaczmarz descent.** With `y_i = F_i x†` for every
view and `δ = 0`, all iterates stay in the ball around `x†` through `x₀`, the error is
nonincreasing, and `‖x_n - x†‖² + ω (1 - 2η) ∑_{k<n} ‖y_{[k]} - F_{[k]} x_k‖² ≤ ‖x₀ - x†‖²`, so the
residual of the active view is square summable along the sweep. -/
theorem lkIter_exact_descent {F : Fin p → X → Y} {F' : Fin p → X → X →L[ℝ] Y} {D : Set X}
    {η ω τ : ℝ} {x₀ xd : X} (hT : ∀ i, TangentialCone (F i) (F' i) D η) (hη : 0 ≤ η)
    (hη2 : η < 1 / 2) (hball : closedBall xd ‖x₀ - xd‖ ⊆ D) (hω0 : 0 ≤ ω)
    (hω : ∀ i, ∀ x ∈ D, ω * ‖F' i x‖ ^ 2 ≤ 1) (n : ℕ) :
    (∀ k ≤ n, lkIter F F' ω τ 0 (fun i => F i xd) x₀ k ∈ closedBall xd ‖x₀ - xd‖) ∧
      (∀ k < n, ‖lkIter F F' ω τ 0 (fun i => F i xd) x₀ (k + 1) - xd‖ ≤
        ‖lkIter F F' ω τ 0 (fun i => F i xd) x₀ k - xd‖) ∧
      ‖lkIter F F' ω τ 0 (fun i => F i xd) x₀ n - xd‖ ^ 2 +
        ∑ k ∈ Finset.range n, ω * (1 - 2 * η) *
          ‖F (viewIdx p k) xd - F (viewIdx p k) (lkIter F F' ω τ 0 (fun i => F i xd) x₀ k)‖ ^ 2
        ≤ ‖x₀ - xd‖ ^ 2 := by
  have hxd : xd ∈ D := hball (mem_closedBall_self (norm_nonneg _))
  refine descent_of_step (x := lkIter F F' ω τ 0 (fun i => F i xd) x₀) hball
    fun k _ hxk => ⟨mul_nonneg (mul_nonneg hω0 (by linarith)) (sq_nonneg _), ?_⟩
  change ‖lkStep F F' ω τ 0 (fun i => F i xd) k _ - xd‖ ^ 2 + _ ≤ _
  unfold lkStep
  split_ifs with h
  · have := landweberStep_sq_le (yδ := F (viewIdx p k) xd) (δ := 0) (hT (viewIdx p k)) hη hxk hxd
      hω0 (hω (viewIdx p k) _ hxk) (by simp)
    nlinarith [this]
  · rw [mul_zero, not_lt, norm_le_zero_iff] at h
    rw [h, norm_zero]; simp

end LopingKaczmarz

/-! ## Section 5: rates for the linear case under a source condition -/

/-- For a contraction `T` (`‖T‖ ≤ 1`), one Landweber step for `T` on `v` satisfies
`‖v - T^* T v‖² + ‖T v‖² ≤ ‖v‖²`. -/
theorem norm_sub_adjoint_comp_sq_le {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (T : E →L[ℝ] G) (hT : ‖T‖ ≤ 1) (v : E) :
    ‖v - adjoint T (T v)‖ ^ 2 + ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
  have hin : inner ℝ v (adjoint T (T v)) = ‖T v‖ ^ 2 := by
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq]
  have hn : ‖adjoint T (T v)‖ ≤ ‖T v‖ := by
    have := (adjoint T).le_opNorm (T v)
    rw [LinearIsometryEquiv.norm_map adjoint T] at this
    exact this.trans (by nlinarith [norm_nonneg (T v)])
  rw [norm_sub_pow_two_real, hin]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hn 2]

/-- **Linear Landweber under the source condition `x₀ - x† = A^* w`** (exact data, `‖A‖ ≤ 1`,
`ω = 1`): the residual decays like `k^{-1/2}` and the error like `k^{-1/4}`,
`(k + 1) ‖A x_k - y‖² ≤ ‖w‖²` and `(k + 1) ‖x_k - x†‖⁴ ≤ ‖w‖⁴`. (These elementary rates are
not the optimal `O(k^{-1/2})` error rate of spectral theory; they need no functional
calculus.) -/
theorem linearLandweber_rate (A : X →L[ℝ] Y) (hA : ‖A‖ ≤ 1) {x₀ xd : X} {w : Y}
    (hsrc : x₀ - xd = adjoint A w) (k : ℕ) :
    ((k : ℝ) + 1) * ‖A (landweberIter (fun x => A x) (fun _ => A) 1 (A xd) x₀ k) - A xd‖ ^ 2
        ≤ ‖w‖ ^ 2 ∧
      ((k : ℝ) + 1) * ‖landweberIter (fun x => A x) (fun _ => A) 1 (A xd) x₀ k - xd‖ ^ 4
        ≤ ‖w‖ ^ 4 := by
  set x := landweberIter (fun x => A x) (fun _ => A) 1 (A xd) x₀
  set e : ℕ → X := fun k => x k - xd
  have hAd : ‖adjoint A‖ ≤ 1 := by rwa [LinearIsometryEquiv.norm_map adjoint A]
  -- error recursion `e_{k+1} = e_k - A^* A e_k`
  have he : ∀ k, e (k + 1) = e k - adjoint A (A (e k)) := by
    intro k
    simp only [e, x, landweberIter, landweberStep, one_smul, map_sub]
    abel
  -- dual iterates `w_{k+1} = w_k - A A^* w_k` with `e_k = A^* w_k`
  set wk : ℕ → Y := fun k => (fun v => v - A (adjoint A v))^[k] w
  have hwk : ∀ k, wk (k + 1) = wk k - A (adjoint A (wk k)) := by
    intro k; simp only [wk, Function.iterate_succ_apply']
  have hew : ∀ k, e k = adjoint A (wk k) := by
    intro k
    induction k with
    | zero => simpa [e, x, wk, landweberIter] using hsrc
    | succ k ih => rw [he, ih, hwk, map_sub]
  have hwn : ∀ k, ‖wk k‖ ≤ ‖w‖ := by
    intro k
    induction k with
    | zero => simp [wk]
    | succ k ih =>
      have := norm_sub_adjoint_comp_sq_le (adjoint A) hAd (wk k)
      rw [adjoint_adjoint] at this
      rw [hwk]
      refine le_trans ?_ ih
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
        (by nlinarith [sq_nonneg ‖adjoint A (wk k)‖])
  -- energy decrease and monotone residuals
  have hdec : ∀ k, ‖e (k + 1)‖ ^ 2 + ‖A (e k)‖ ^ 2 ≤ ‖e k‖ ^ 2 := by
    intro k; rw [he]; exact norm_sub_adjoint_comp_sq_le A hA (e k)
  have hres : ∀ k, ‖A (e (k + 1))‖ ≤ ‖A (e k)‖ := by
    intro k
    have := norm_sub_adjoint_comp_sq_le (adjoint A) hAd (A (e k))
    rw [adjoint_adjoint] at this
    have h' : A (e (k + 1)) = A (e k) - A (adjoint A (A (e k))) := by rw [he, map_sub]
    rw [h']
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
      (by nlinarith [sq_nonneg ‖adjoint A (A (e k))‖])
  have hresanti : Antitone fun k => ‖A (e k)‖ := antitone_nat_of_succ_le hres
  have hsum : ∀ n, ‖e n‖ ^ 2 + ∑ i ∈ Finset.range n, ‖A (e i)‖ ^ 2 ≤ ‖e 0‖ ^ 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ]; linarith [hdec n]
  have he0 : ‖e 0‖ ≤ ‖w‖ := by
    rw [hew 0]; refine ((adjoint A).le_opNorm _).trans ?_
    calc ‖adjoint A‖ * ‖wk 0‖ ≤ 1 * ‖w‖ :=
          mul_le_mul hAd (hwn 0) (norm_nonneg _) zero_le_one
      _ = ‖w‖ := one_mul _
  have hrate : ((k : ℝ) + 1) * ‖A (e k)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : ((k : ℝ) + 1) * ‖A (e k)‖ ^ 2 ≤ ∑ i ∈ Finset.range (k + 1), ‖A (e i)‖ ^ 2 := by
      have := Finset.card_nsmul_le_sum (Finset.range (k + 1)) (fun i => ‖A (e i)‖ ^ 2)
        (‖A (e k)‖ ^ 2) fun i hi =>
          pow_le_pow_left₀ (norm_nonneg _)
            (hresanti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))) 2
      simpa [nsmul_eq_mul] using this
    have h2 := hsum (k + 1)
    have h3 : ‖e 0‖ ^ 2 ≤ ‖w‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he0 2
    nlinarith [sq_nonneg ‖e (k + 1)‖]
  have hek : ‖e k‖ ^ 2 ≤ ‖A (e k)‖ * ‖w‖ := by
    have : ‖e k‖ ^ 2 = inner ℝ (A (e k)) (wk k) := by
      have h1 : inner ℝ (e k) (e k) = inner ℝ (e k) (adjoint A (wk k)) := by rw [← hew k]
      rw [← real_inner_self_eq_norm_sq, h1, adjoint_inner_right]
    rw [this]
    exact (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hwn k) (norm_nonneg _))
  have hAe : A (e k) = A (x k) - A xd := map_sub A _ _
  refine ⟨by rw [← hAe]; exact hrate, ?_⟩
  have h4 : ‖e k‖ ^ 4 ≤ ‖A (e k)‖ ^ 2 * ‖w‖ ^ 2 := by
    have h0 : 0 ≤ ‖e k‖ ^ 2 := sq_nonneg _
    calc ‖e k‖ ^ 4 = (‖e k‖ ^ 2) ^ 2 := by ring
      _ ≤ (‖A (e k)‖ * ‖w‖) ^ 2 := pow_le_pow_left₀ h0 hek 2
      _ = ‖A (e k)‖ ^ 2 * ‖w‖ ^ 2 := by ring
  calc ((k : ℝ) + 1) * ‖e k‖ ^ 4 ≤ ((k : ℝ) + 1) * (‖A (e k)‖ ^ 2 * ‖w‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = (((k : ℝ) + 1) * ‖A (e k)‖ ^ 2) * ‖w‖ ^ 2 := by ring
    _ ≤ ‖w‖ ^ 2 * ‖w‖ ^ 2 := mul_le_mul_of_nonneg_right hrate (sq_nonneg _)
    _ = ‖w‖ ^ 4 := by ring

/-! ## Section 6: Landweber + discrepancy principle is a convergent regularisation method -/

omit [CompleteSpace X] [CompleteSpace Y] in
/-- The cone condition with `η < 1` makes `F` continuous at every interior point of `D`. -/
theorem continuousAt_of_tangentialCone {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η : ℝ}
    (hT : TangentialCone F F' D η) (hη1 : η < 1) {x : X} (hx : x ∈ interior D) :
    ContinuousAt F x := by
  have hxD : x ∈ D := interior_subset hx
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun x' => ‖F' x‖ * ‖x' - x‖ / (1 - η)) (𝓝 x) (𝓝 0) := by
    have : Tendsto (fun x' => ‖x' - x‖) (𝓝 x) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).norm.tendsto' x 0 (by simp)
    simpa using (this.const_mul ‖F' x‖).div_const (1 - η)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [mem_interior_iff_mem_nhds.mp hx] with x' hx'
  rw [le_div_iff₀ (by linarith), mul_comm]
  exact (norm_sub_le_of_tangentialCone hT hxD hx').trans ((F' x).le_opNorm _)

/-- **Stability in the data for a fixed number of steps.** If `y_n → F x†`, then for every
fixed `j` the `j`-th Landweber iterate for data `y_n` converges to the `j`-th exact-data iterate,
provided the exact iterates stay in the interior of `D` and `F'` is continuous on `D`. -/
theorem tendsto_landweberIter_data {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X} {η ω : ℝ}
    {x₀ xd : X} (hT : TangentialCone F F' D η) (hη1 : η < 1) (hF' : ContinuousOn F' D)
    (hint : ∀ j, landweberIter F F' ω (F xd) x₀ j ∈ interior D) {yn : ℕ → Y}
    (hy : Tendsto yn atTop (𝓝 (F xd))) (j : ℕ) :
    Tendsto (fun n => landweberIter F F' ω (yn n) x₀ j) atTop
      (𝓝 (landweberIter F F' ω (F xd) x₀ j)) := by
  induction j with
  | zero => simp only [landweberIter]; exact tendsto_const_nhds
  | succ j ih =>
    simp only [landweberIter, landweberStep]
    set xj := landweberIter F F' ω (F xd) x₀ j
    have hxj := hint j
    have hFc : Tendsto (fun n => F (landweberIter F F' ω (yn n) x₀ j)) atTop (𝓝 (F xj)) :=
      (continuousAt_of_tangentialCone hT hη1 hxj).tendsto.comp ih
    have hF'c : Tendsto (fun n => F' (landweberIter F F' ω (yn n) x₀ j)) atTop (𝓝 (F' xj)) :=
      ((hF'.continuousAt (mem_interior_iff_mem_nhds.mp hxj)).tendsto).comp ih
    have hadj : Tendsto (fun n => adjoint (F' (landweberIter F F' ω (yn n) x₀ j))) atTop
        (𝓝 (adjoint (F' xj))) :=
      ((LinearIsometryEquiv.continuous adjoint).tendsto _).comp hF'c
    have happ := ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Y) (F := X)).continuous.tendsto
      (adjoint (F' xj), F xd - F xj)).comp (hadj.prodMk_nhds (hy.sub hFc))
    exact ih.add (happ.const_smul ω)

/-- **Regularisation property** (Hanke–Neubauer–Scherzer 1995, Thm. 2.6). Assume the hypotheses
of `landweber_tendsto_solution`, that the closed ball lies in the interior of `D`, that `F'` is
continuous on `D`, and `2 (1 + η) < (1 - 2η) τ`, `0 < τ`. Let `x*` be the limit of the exact-data
iterates. Then for any noise levels `δ_n → 0`, data `‖y_n - F x†‖ ≤ δ_n`, and discrepancy stopping
indices `k_n` (the first `k` with `‖y_n - F x^{(n)}_k‖ ≤ τ δ_n`), the stopped iterates converge:
`x^{(n)}_{k_n} → x*`. -/
theorem landweber_discrepancy_regularization {F : X → Y} {F' : X → X →L[ℝ] Y} {D : Set X}
    {η ω τ : ℝ} {x₀ xd : X} (hT : TangentialCone F F' D η) (hη : 0 ≤ η) (hτ0 : 0 < τ)
    (hτ : 2 * (1 + η) < (1 - 2 * η) * τ) (hball : closedBall xd ‖x₀ - xd‖ ⊆ interior D)
    (hω0 : 0 < ω) (hω : ∀ x ∈ D, ω * ‖F' x‖ ^ 2 ≤ 1) (hF' : ContinuousOn F' D) :
    ∃ xs ∈ closedBall xd ‖x₀ - xd‖, F xs = F xd ∧
      Tendsto (landweberIter F F' ω (F xd) x₀) atTop (𝓝 xs) ∧
      ∀ (δ : ℕ → ℝ) (yn : ℕ → Y) (kn : ℕ → ℕ), Tendsto δ atTop (𝓝 0) →
        (∀ n, ‖yn n - F xd‖ ≤ δ n) →
        (∀ n, ‖yn n - F (landweberIter F F' ω (yn n) x₀ (kn n))‖ ≤ τ * δ n) →
        (∀ n, ∀ k < kn n, τ * δ n < ‖yn n - F (landweberIter F F' ω (yn n) x₀ k)‖) →
        Tendsto (fun n => landweberIter F F' ω (yn n) x₀ (kn n)) atTop (𝓝 xs) := by
  have hballD : closedBall xd ‖x₀ - xd‖ ⊆ D := hball.trans interior_subset
  have h12 : 0 < 1 - 2 * η := one_sub_two_mul_pos hτ0 hτ
  have hη2 : η < 1 / 2 := by linarith
  have hη1 : η < 1 := by linarith
  obtain ⟨xs, hxsB, hFxs, hlim, -⟩ := landweber_tendsto_solution hT hη hη2 hballD hω0 hω
  refine ⟨xs, hxsB, hFxs, hlim, fun δ yn kn hδ hyδ hstop hbefore => ?_⟩
  set x := landweberIter F F' ω (F xd) x₀
  set xn : ℕ → ℕ → X := fun n => landweberIter F F' ω (yn n) x₀
  have hxsD : xs ∈ D := hballD hxsB
  have hxd : xd ∈ D := hballD (mem_closedBall_self (norm_nonneg _))
  have hint : ∀ j, x j ∈ interior D := fun j =>
    hball ((landweber_exact_descent hT hη hη2 hballD hω0.le hω j).1 j le_rfl)
  have hy : Tendsto yn atTop (𝓝 (F xd)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) hyδ hδ
  have hcont := tendsto_landweberIter_data hT hη1 hF' hint hy
  -- noisy iterates before the stop: in the ball, and monotone towards `xs`
  have hδn : ∀ n, 0 ≤ δ n := fun n => (norm_nonneg _).trans (hyδ n)
  have hnoisy := fun n => landweber_discrepancy_descent hT hη hτ0 hτ hballD hω0.le hω
    (yδ := yn n) (hyδ n) (hbefore n)
  have hmono : ∀ n, ∀ m ≤ kn n, ‖xn n (kn n) - xs‖ ≤ ‖xn n m - xs‖ := by
    intro n m hm
    have key : ∀ t, m + t ≤ kn n → ‖xn n (m + t) - xs‖ ≤ ‖xn n m - xs‖ := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro hle
        have hlt : m + t < kn n := by omega
        refine le_trans ?_ (ih hlt.le)
        have hD : xn n (m + t) ∈ D := hballD ((hnoisy n).1 _ hlt.le)
        have hδs : ‖yn n - F xs‖ ≤ δ n := by rw [hFxs]; exact hyδ n
        have := landweberStep_descent hT hη hτ0 hD hxsD hω0.le (hω _ hD) hδs
          (hbefore n _ hlt)
        have hc := lkConst_pos hτ0 hτ
        have hnn : 0 ≤ ω * lkConst η τ * ‖yn n - F (xn n (m + t))‖ ^ 2 := by positivity
        have e : xn n (m + (t + 1)) = landweberStep F F' ω (yn n) (xn n (m + t)) := rfl
        rw [e]
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
          (by linarith)
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hm
    have := key t (by omega)
    rwa [← ht] at this
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- choose `m` with the exact iterates `ε/2`-close to `xs` from `m` on
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by positivity)
  -- small stopping indices: for each `j < m`, eventually `k_n = j` forces closeness
  have hsmall : ∀ j ∈ Finset.range m, ∀ᶠ n in atTop, kn n = j → dist (xn n j) xs < ε := by
    intro j _
    by_cases hsol : F (x j) = F xd
    · -- `x j` is already a solution, so the exact iteration is stationary at it
      have hstat : ∀ t, x (j + t) = x j := by
        intro t
        induction t with
        | zero => rfl
        | succ t ih =>
          change landweberStep F F' ω (F xd) (x (j + t)) = x j
          rw [ih, landweberStep, hsol, sub_self, map_zero, smul_zero, add_zero]
      have hxj : xs = x j := by
        refine tendsto_nhds_unique hlim ?_
        refine (tendsto_const_nhds (x := x j)).congr' ?_
        filter_upwards [eventually_ge_atTop j] with k hk
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        exact (hstat t).symm
      have := (Metric.tendsto_atTop.mp (hcont j)) ε hε
      obtain ⟨N, hN⟩ := this
      filter_upwards [eventually_ge_atTop N] with n hn _
      rw [hxj]; exact hN n hn
    · -- otherwise its residual is bounded away from `0` while `τ δ_n → 0`
      have hc : 0 < ‖F xd - F (x j)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hsol))
      have hres : Tendsto (fun n => ‖yn n - F (xn n j)‖ - τ * δ n) atTop
          (𝓝 ‖F xd - F (x j)‖) := by
        have h1 : Tendsto (fun n => F (xn n j)) atTop (𝓝 (F (x j))) :=
          (continuousAt_of_tangentialCone hT hη1 (hint j)).tendsto.comp (hcont j)
        have h2 := ((hy.sub h1).norm).sub (hδ.const_mul τ)
        simpa using h2
      filter_upwards [hres.eventually (lt_mem_nhds hc)] with n hn hkn
      exfalso
      have := hstop n
      rw [hkn] at this
      linarith
  have hall := (eventually_all_finset (Finset.range m)).mpr hsmall
  have hmid := (Metric.tendsto_atTop.mp (hcont m)) (ε / 2) (by positivity)
  obtain ⟨N1, hN1⟩ := hall.exists_forall_of_atTop
  obtain ⟨N2, hN2⟩ := hmid
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rcases lt_or_ge (kn n) m with hk | hk
  · exact hN1 n (le_of_max_le_left hn) (kn n) (Finset.mem_range.mpr hk) rfl
  · have h1 := hmono n m hk
    have h2 := hN2 n (le_of_max_le_right hn)
    have h3 := hm m le_rfl
    rw [dist_eq_norm] at h2 h3 ⊢
    calc ‖xn n (kn n) - xs‖ ≤ ‖xn n m - xs‖ := h1
      _ = ‖(xn n m - x m) + (x m - xs)‖ := by abel_nf
      _ ≤ ‖xn n m - x m‖ + ‖x m - xs‖ := norm_add_le _ _
      _ < ε := by linarith

end MathlibExt.Analysis.Scattering.LandweberKaczmarzMultiViewIterationND
