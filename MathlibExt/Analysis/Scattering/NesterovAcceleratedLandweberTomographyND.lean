/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Convex.AcceleratedGradient
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Nesterov-accelerated Landweber iteration for linear tomography (Track X, rung X1)

This module treats linear tomography `A x = y` with a bounded forward operator `A : E →L[ℝ] F`
between real Hilbert spaces (any dimension, so any discretised or continuum tomography operator) and
the least-squares misfit `lsq A d x = ½‖A x − d‖²`. Its gradient is the Landweber direction
`A†(A x − d)`, and with `‖A‖ ≤ ℓ` it is `ℓ²`-Lipschitz.

* Landweber `x_{k+1} = x_k − ω A†(A x_k − d)` (`0 < ω ≤ 1/ℓ²`) has the `O(1/k)` misfit rate
  `lsq x_k − lsq u ≤ ‖x₀ − u‖² / (2ωk)` (`lw_rate`), for every comparison point `u`.
* Nesterov-accelerated Landweber (`nlState`, step `1/ℓ²`, coupling `k/(k+2)`) has the `O(1/k²)`
  rate `lsq y_k − lsq u ≤ 2ℓ²‖z₀ − u‖² / (k (k + 1))` (`nl_rate`). This instantiates the incumbent
  `MathlibExt.Analysis.Convex.AcceleratedGradient.nesterov_accelerated_rate` (Wilson–Recht–Jordan
  Lyapunov proof) at the least-squares misfit; it is not re-proved here.
* `nl_bound_le_lw_bound`: the Nesterov bound is below the Landweber bound for `k ≥ 3`.
  `lw_sharp_nl_better`: the Landweber `O(1/k)` cannot be improved uniformly in `‖A‖ ≤ ℓ` (an
  explicit operator on `ℝ` for each `k` has gap `≥ ℓ²‖x₀‖²/(16k)`), and on that operator Nesterov is
  strictly better for `k ≥ 32`.
* Noise: the scheme is affine in (data, start) (`nlState_sub`); the noise-only run satisfies
  `‖z_k‖ ≤ (k + 1)δ/(2ℓ)`, `‖y_k‖ ≤ 3kδ/(2ℓ)` and `‖A y_k − d‖ ≤ ‖d‖` (`nlZ_noise`, `nlY_noise`,
  `nl_noise_resid`), giving the error split `‖y_k^δ − x‖ ≤ ‖y_k − x‖ + 3kδ/(2ℓ)` (`nl_error_split`).
* Under an approximation-rate hypothesis `‖y_k − x†‖ ≤ ρ/k` on the exact-data run (it holds under a
  source condition, Neubauer 2017; that implication is NOT proved here), the error is
  `≤ 2(ρ²/k² + 9k²δ²/(4ℓ²))` and stopping at `k* = ⌈√(2ℓρ/(3δ))⌉ ∝ δ^{-1/2}` gives `O(√(ρδ/ℓ))`
  (`nl_semiconvergence`, `nl_balanced_stop`).
* Discrepancy principle, unconditional: Nesterov reaches `‖A y_k − yδ‖ ≤ τδ` once
  `2ℓ‖z₀ − x†‖ ≤ δ√(τ² − 1) k`, i.e. after `O(1/δ)` steps (`nl_discrepancy`,
  `nl_discrepancy_of_index`), against `‖x₀ − x†‖² ≤ (τ² − 1)δ²ωk`, i.e. `O(1/δ²)` steps, for
  Landweber (`lw_discrepancy`).

Not attacked: Chebyshev / ν-method acceleration, the source-condition rate itself, convergence of
the noisy iterates in the solution space without a rate hypothesis.

Related: the incumbent accelerated-gradient files `MathlibExt/Analysis/Convex/AcceleratedGradient`
and `EstimateSequence`; Landweber–Kaczmarz (Track R4, PR #656) and CGLS/CGNE (Track T3, PR #663).
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND

open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-! ## 1. The least-squares misfit -/

/-- The least-squares misfit `½‖A x − d‖²` of a linear forward operator `A` and data `d`. -/
noncomputable def lsq (A : E →L[ℝ] F) (d : F) (x : E) : ℝ := ‖A x - d‖ ^ 2 / 2

/-- Exact second-order expansion of the misfit:
`lsq (x + h) = lsq x + ⟪A†(A x − d), h⟫ + ½‖A h‖²`. -/
theorem lsq_add (A : E →L[ℝ] F) (d : F) (x h : E) :
    lsq A d (x + h) = lsq A d x + ⟪adjoint A (A x - d), h⟫ + ‖A h‖ ^ 2 / 2 := by
  have e : A (x + h) - d = (A x - d) + A h := by rw [map_add]; abel
  simp only [lsq, e, norm_add_sq_real, adjoint_inner_left]
  ring

omit [CompleteSpace E] [CompleteSpace F] in
/-- The misfit is nonnegative. -/
theorem lsq_nonneg (A : E →L[ℝ] F) (d : F) (x : E) : 0 ≤ lsq A d x := by
  unfold lsq; positivity

/-- The gradient of the misfit is the Landweber direction `A†(A x − d)`. -/
theorem hasGradientAt_lsq (A : E →L[ℝ] F) (d : F) (x : E) :
    HasGradientAt (lsq A d) (adjoint A (A x - d)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (((A.hasFDerivAt (x := x)).sub_const d).norm_sq).const_smul (1 / 2 : ℝ)
  have hf : lsq A d = fun x => (1 / 2 : ℝ) • ‖A x - d‖ ^ 2 := by
    funext x; simp only [lsq, smul_eq_mul]; ring
  rw [hf]
  convert h using 1
  ext v
  simp [toDual_apply_apply, adjoint_inner_left]

theorem gradient_lsq (A : E →L[ℝ] F) (d : F) :
    gradient (lsq A d) = fun x => adjoint A (A x - d) :=
  funext fun x => (hasGradientAt_lsq A d x).gradient

theorem differentiable_lsq (A : E →L[ℝ] F) (d : F) : Differentiable ℝ (lsq A d) :=
  fun x => (hasGradientAt_lsq A d x).differentiableAt

/-- The misfit is convex. -/
theorem convexOn_lsq (A : E →L[ℝ] F) (d : F) : ConvexOn ℝ Set.univ (lsq A d) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  set v := a • x + b • y
  have hx : x = v + b • (x - y) := by
    simp only [v, smul_sub]; rw [show a = 1 - b by linarith]; module
  have hy : y = v + (-a) • (x - y) := by
    simp only [v, smul_sub]; rw [show b = 1 - a by linarith]; module
  have ex := lsq_add A d v (b • (x - y))
  have ey := lsq_add A d v ((-a) • (x - y))
  rw [← hx] at ex; rw [← hy] at ey
  simp only [map_smul, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
    sq_abs] at ex ey
  rw [ex, ey, smul_eq_mul, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖A (x - y)‖)]

/-- The adjoint does not increase norms beyond `‖A‖`. -/
theorem norm_adjoint_apply_le (A : E →L[ℝ] F) (r : F) : ‖adjoint A r‖ ≤ ‖A‖ * ‖r‖ := by
  calc ‖adjoint A r‖ ≤ ‖adjoint A‖ * ‖r‖ := le_opNorm _ _
    _ = ‖A‖ * ‖r‖ := by rw [LinearIsometryEquiv.norm_map]

/-- With `‖A‖ ≤ ℓ`, the gradient of the misfit is `ℓ²`-Lipschitz. -/
theorem lipschitzWith_gradient_lsq (A : E →L[ℝ] F) (d : F) {ℓ : ℝ} (hA : ‖A‖ ≤ ℓ) :
    LipschitzWith ⟨ℓ ^ 2, sq_nonneg ℓ⟩ (gradient (lsq A d)) := by
  rw [gradient_lsq]
  refine LipschitzWith.of_dist_le_mul fun x x' => ?_
  rw [dist_eq_norm, dist_eq_norm]
  change _ ≤ ℓ ^ 2 * _
  have e : adjoint A (A x - d) - adjoint A (A x' - d) = adjoint A (A (x - x')) := by
    rw [← map_sub, map_sub A]; congr 1; abel
  rw [e]
  have h0 : 0 ≤ ‖A‖ := norm_nonneg _
  calc ‖adjoint A (A (x - x'))‖ ≤ ‖A‖ * ‖A (x - x')‖ := norm_adjoint_apply_le A _
    _ ≤ ‖A‖ * (‖A‖ * ‖x - x'‖) := mul_le_mul_of_nonneg_left (le_opNorm _ _) h0
    _ = (‖A‖ * ‖A‖) * ‖x - x'‖ := by ring
    _ ≤ ℓ ^ 2 * ‖x - x'‖ :=
      mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)

/-! ## 2. Landweber iteration and its `O(1/k)` rate -/

/-- Landweber iteration `x_{k+1} = x_k − ω A†(A x_k − d)` from `x₀`. -/
noncomputable def lw (A : E →L[ℝ] F) (ω : ℝ) (d : F) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => lw A ω d x₀ k - ω • adjoint A (A (lw A ω d x₀ k) - d)

/-- One Landweber step with `0 < ω`, `ω ℓ² ≤ 1`, `‖A‖ ≤ ℓ`: the misfit does not increase, and
against any comparison point `u`, `2ω (lsq x' − lsq u) ≤ ‖x − u‖² − ‖x' − u‖²`. -/
theorem lw_step (A : E →L[ℝ] F) (d : F) {ℓ ω : ℝ} (hA : ‖A‖ ≤ ℓ) (hω : 0 < ω)
    (hωℓ : ω * ℓ ^ 2 ≤ 1) (x u : E) :
    lsq A d (x - ω • adjoint A (A x - d)) ≤ lsq A d x ∧
      2 * ω * (lsq A d (x - ω • adjoint A (A x - d)) - lsq A d u) ≤
        ‖x - u‖ ^ 2 - ‖x - ω • adjoint A (A x - d) - u‖ ^ 2 := by
  set g := adjoint A (A x - d) with hg
  have e1 := lsq_add A d x ((-ω) • g)
  rw [neg_smul, ← sub_eq_add_neg] at e1
  have hAg : ‖A g‖ ≤ ℓ * ‖g‖ :=
    (le_opNorm A g).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg g))
  have hAg2 : ‖A g‖ ^ 2 ≤ ℓ ^ 2 * ‖g‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hAg 2; nlinarith
  rw [map_neg, map_smul, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hω, inner_neg_right,
    inner_smul_right, real_inner_self_eq_norm_sq] at e1
  have e2 := lsq_add A d x (u - x)
  rw [← hg, show x + (u - x) = u by abel] at e2
  have e3 : ‖x - ω • g - u‖ ^ 2 = ‖x - u‖ ^ 2 - 2 * ω * ⟪g, x - u⟫ + ω ^ 2 * ‖g‖ ^ 2 := by
    rw [show x - ω • g - u = (x - u) - ω • g by abel, norm_sub_sq_real, inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_pos hω, real_inner_comm]
    ring
  have e4 : ⟪g, u - x⟫ = -⟪g, x - u⟫ := by rw [← inner_neg_right, neg_sub]
  have hg2 : 0 ≤ ‖g‖ ^ 2 := sq_nonneg _
  have hq : 0 ≤ ‖A (u - x)‖ ^ 2 := sq_nonneg _
  have key : ω ^ 2 * (ℓ ^ 2 * ‖g‖ ^ 2) ≤ ω * ‖g‖ ^ 2 := by
    have := mul_le_mul_of_nonneg_right hωℓ (mul_nonneg hω.le hg2); nlinarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hAg2 (sq_nonneg ω)]
  · rw [e3, e1, e2, e4]
    nlinarith [mul_le_mul_of_nonneg_left hAg2 (sq_nonneg ω)]

/-- **Landweber `O(1/k)` (multiplied form).** For `0 < ω`, `ω ℓ² ≤ 1`, `‖A‖ ≤ ℓ` and every
comparison point `u`: `2ωk (lsq x_k − lsq u) + ‖x_k − u‖² ≤ ‖x₀ − u‖²`. -/
theorem lw_lyapunov (A : E →L[ℝ] F) (d : F) {ℓ ω : ℝ} (hA : ‖A‖ ≤ ℓ) (hω : 0 < ω)
    (hωℓ : ω * ℓ ^ 2 ≤ 1) (x₀ u : E) (k : ℕ) :
    2 * ω * k * (lsq A d (lw A ω d x₀ k) - lsq A d u) + ‖lw A ω d x₀ k - u‖ ^ 2 ≤
      ‖x₀ - u‖ ^ 2 := by
  induction k with
  | zero => simp [lw]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := lw_step A d hA hω hωℓ (lw A ω d x₀ k) u
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [lw, Nat.cast_succ]
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hω.le hk)]

/-- **Landweber `O(1/k)` rate** for `k ≥ 1`: `lsq x_k − lsq u ≤ ‖x₀ − u‖² / (2ωk)`. -/
theorem lw_rate (A : E →L[ℝ] F) (d : F) {ℓ ω : ℝ} (hA : ‖A‖ ≤ ℓ) (hω : 0 < ω)
    (hωℓ : ω * ℓ ^ 2 ≤ 1) (x₀ u : E) {k : ℕ} (hk : 0 < k) :
    lsq A d (lw A ω d x₀ k) - lsq A d u ≤ ‖x₀ - u‖ ^ 2 / (2 * ω * k) := by
  have h := lw_lyapunov A d hA hω hωℓ x₀ u k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg ‖lw A ω d x₀ k - u‖]

/-! ## 3. Nesterov-accelerated Landweber iteration and its `O(1/k²)` rate -/

/-- The coupling step `(k/(k+2)) y + (2/(k+2)) z` of Nesterov's method. -/
noncomputable def nlCouple (k : ℕ) (y z : E) : E :=
  ((k : ℝ) / (k + 2)) • y + (2 / ((k : ℝ) + 2)) • z

/-- State `(y_k, z_k)` of Nesterov-accelerated Landweber with operator bound `ℓ ≥ ‖A‖`
(step `1/ℓ²`), data `d` and start `y₀ = z₀`:
`x_{k+1} = (k/(k+2)) y_k + (2/(k+2)) z_k`, `y_{k+1} = x_{k+1} − ℓ⁻² A†(A x_{k+1} − d)`,
`z_{k+1} = z_k − ((k+1)/(2ℓ²)) A†(A x_{k+1} − d)`. -/
noncomputable def nlState (A : E →L[ℝ] F) (ℓ : ℝ) (d : F) (z₀ : E) : ℕ → E × E
  | 0 => (z₀, z₀)
  | k + 1 =>
    (nlCouple k (nlState A ℓ d z₀ k).1 (nlState A ℓ d z₀ k).2 - (1 / ℓ ^ 2) •
        adjoint A (A (nlCouple k (nlState A ℓ d z₀ k).1 (nlState A ℓ d z₀ k).2) - d),
      (nlState A ℓ d z₀ k).2 - (((k : ℝ) + 1) / (2 * ℓ ^ 2)) •
        adjoint A (A (nlCouple k (nlState A ℓ d z₀ k).1 (nlState A ℓ d z₀ k).2) - d))

/-- The output sequence `y_k` of Nesterov-accelerated Landweber. -/
noncomputable def nlY (A : E →L[ℝ] F) (ℓ : ℝ) (d : F) (z₀ : E) (k : ℕ) : E :=
  (nlState A ℓ d z₀ k).1

/-- The dual-averaging sequence `z_k` of Nesterov-accelerated Landweber. -/
noncomputable def nlZ (A : E →L[ℝ] F) (ℓ : ℝ) (d : F) (z₀ : E) (k : ℕ) : E :=
  (nlState A ℓ d z₀ k).2

/-- The coupled points `x_k` (`x₀ = z₀`, never used by the scheme). -/
noncomputable def nlX (A : E →L[ℝ] F) (ℓ : ℝ) (d : F) (z₀ : E) : ℕ → E
  | 0 => z₀
  | k + 1 => nlCouple k (nlY A ℓ d z₀ k) (nlZ A ℓ d z₀ k)

/-- **Nesterov-accelerated Landweber `O(1/k²)` rate.** With `‖A‖ ≤ ℓ`, for every comparison point
`u` and `k ≥ 1`: `lsq y_k − lsq u ≤ 2ℓ² ‖z₀ − u‖² / (k (k + 1))`. This is the incumbent
`AcceleratedGradient.nesterov_accelerated_rate` instantiated at the least-squares misfit. -/
theorem nl_rate (A : E →L[ℝ] F) (d : F) {ℓ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (z₀ u : E)
    {k : ℕ} (hk : 0 < k) :
    lsq A d (nlY A ℓ d z₀ k) - lsq A d u ≤ 2 * ℓ ^ 2 * ‖z₀ - u‖ ^ 2 / ((k : ℝ) * (k + 1)) :=
  MathlibExt.Analysis.Convex.AcceleratedGradient.nesterov_accelerated_rate (pow_pos hℓ 2)
    (convexOn_lsq A d) (differentiable_lsq A d) (lipschitzWith_gradient_lsq A d hA) u
    (x := nlX A ℓ d z₀) (y := nlY A ℓ d z₀) (z := nlZ A ℓ d z₀) (fun _ => rfl)
    (fun _ => by rw [gradient_lsq]; rfl) (fun _ => by rw [gradient_lsq]; rfl) hk

/-- **Lyapunov bound** of Nesterov-accelerated Landweber with `A_k = k (k + 1) / (4ℓ²)`:
`A_k (lsq y_k − lsq u) + ‖z_k − u‖² / 2 ≤ ‖z₀ − u‖² / 2`, for every `u` and every `k`
(incumbent `AcceleratedGradient.accelerated_lyapunov_le`). -/
theorem nl_lyapunov (A : E →L[ℝ] F) (d : F) {ℓ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (z₀ u : E)
    (k : ℕ) :
    (k : ℝ) * (k + 1) / (4 * ℓ ^ 2) * (lsq A d (nlY A ℓ d z₀ k) - lsq A d u) +
      ‖nlZ A ℓ d z₀ k - u‖ ^ 2 / 2 ≤ ‖z₀ - u‖ ^ 2 / 2 := by
  have hL : 0 < ℓ ^ 2 := pow_pos hℓ 2
  set L := ℓ ^ 2 with hLdef
  set Ak : ℕ → ℝ := fun k => (k : ℝ) * (k + 1) / (4 * L) with hAdef
  have hdiffA : ∀ k : ℕ, Ak (k + 1) - Ak k = ((k : ℝ) + 1) / (2 * L) := by
    intro k; simp only [hAdef]; push_cast; field_simp; ring
  have hAmono : ∀ k, Ak k ≤ Ak (k + 1) := by
    intro k
    have := hdiffA k
    have : 0 ≤ ((k : ℝ) + 1) / (2 * L) := by positivity
    linarith
  have hAstep : ∀ k, L * (Ak (k + 1) - Ak k) ^ 2 ≤ Ak (k + 1) := by
    intro k
    rw [hdiffA k]
    simp only [hAdef]; push_cast
    rw [div_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have hk0 : (0 : ℝ) ≤ k := by positivity
    nlinarith [hL, hk0]
  have hx' : ∀ k, Ak (k + 1) • nlX A ℓ d z₀ (k + 1) =
      Ak k • nlY A ℓ d z₀ k + (Ak (k + 1) - Ak k) • nlZ A ℓ d z₀ k := by
    intro k
    rw [show nlX A ℓ d z₀ (k + 1) = nlCouple k (nlY A ℓ d z₀ k) (nlZ A ℓ d z₀ k) from rfl,
      nlCouple, hdiffA k, smul_add, smul_smul, smul_smul]
    congr 2
    · simp only [hAdef]; push_cast; field_simp; ring
    · simp only [hAdef]; push_cast; field_simp; ring
  have hy : ∀ k, nlY A ℓ d z₀ (k + 1) =
      nlX A ℓ d z₀ (k + 1) - (1 / L) • gradient (lsq A d) (nlX A ℓ d z₀ (k + 1)) := by
    intro k; rw [gradient_lsq]; rfl
  have hz : ∀ k, nlZ A ℓ d z₀ (k + 1) =
      nlZ A ℓ d z₀ k - (Ak (k + 1) - Ak k) • gradient (lsq A d) (nlX A ℓ d z₀ (k + 1)) := by
    intro k; rw [hdiffA k, gradient_lsq]; rfl
  have h := MathlibExt.Analysis.Convex.AcceleratedGradient.accelerated_lyapunov_le hL
    (convexOn_lsq A d) (differentiable_lsq A d) (lipschitzWith_gradient_lsq A d hA) u
    (by simp [hAdef]) hAmono hAstep hx' hy hz k
  simpa [hAdef, nlZ, nlState] using h

/-- **Acceleration, bound against bound.** For `k ≥ 3` the Nesterov bound `2ℓ² c / (k (k + 1))`
is at most the Landweber bound `c / (2ωk)` at the largest admissible step `ω = 1/ℓ²`. -/
theorem nl_bound_le_lw_bound {ℓ c : ℝ} (hℓ : 0 < ℓ) (hc : 0 ≤ c) {k : ℕ} (hk : 3 ≤ k) :
    2 * ℓ ^ 2 * c / ((k : ℝ) * (k + 1)) ≤ c / (2 * (1 / ℓ ^ 2) * k) := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : 0 < ℓ ^ 2 := pow_pos hℓ 2
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith [mul_nonneg (mul_nonneg hc hL.le) (by linarith : (0 : ℝ) ≤ k - 3),
    mul_nonneg hc hL.le]

/-! ## 4. Sharpness: Landweber's `O(1/k)` cannot be improved uniformly -/

/-- On `ℝ`, the scaled identity is self-adjoint. -/
theorem adjoint_smul_id (c : ℝ) :
    adjoint (c • ContinuousLinearMap.id ℝ ℝ) = c • ContinuousLinearMap.id ℝ ℝ :=
  ((eq_adjoint_iff _ _).mpr fun x y => by
    simp only [smul_apply, ContinuousLinearMap.id_apply, inner_smul_left,
      inner_smul_right, conj_trivial]).symm

/-- **Sharpness witness.** For every `ℓ > 0` and `k ≥ 1` there is a forward operator on `ℝ` with
`‖A‖ ≤ ℓ` on which Landweber with the largest step `1/ℓ²` (exact data `0`, solution `0`) has
misfit gap at least `ℓ² ‖x₀‖² / (16k)`, while Nesterov-accelerated Landweber from the same start
is strictly better as soon as `k ≥ 32` and `x₀ ≠ 0`. -/
theorem lw_sharp_nl_better {ℓ : ℝ} (hℓ : 0 < ℓ) {k : ℕ} (hk : 0 < k) :
    ∃ A : ℝ →L[ℝ] ℝ, ‖A‖ ≤ ℓ ∧ ∀ x₀ : ℝ,
      ℓ ^ 2 * ‖x₀ - 0‖ ^ 2 / (16 * k) ≤
          lsq A 0 (lw A (1 / ℓ ^ 2) 0 x₀ k) - lsq A 0 0 ∧
        (32 ≤ k → x₀ ≠ 0 →
          lsq A 0 (nlY A ℓ 0 x₀ k) - lsq A 0 0 <
            lsq A 0 (lw A (1 / ℓ ^ 2) 0 x₀ k) - lsq A 0 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  set c := ℓ * √(1 / (4 * k)) with hc
  have hc2 : c ^ 2 = ℓ ^ 2 / (4 * k) := by
    rw [hc, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hc0 : 0 ≤ c := by positivity
  have hcℓ : c ≤ ℓ := by
    rw [hc]
    have : √(1 / (4 * (k : ℝ))) ≤ 1 := by
      rw [Real.sqrt_le_one, div_le_one (by positivity)]
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    nlinarith
  set A := c • ContinuousLinearMap.id ℝ ℝ with hAdef
  have hAnorm : ‖A‖ ≤ ℓ := by
    refine (ContinuousLinearMap.opNorm_le_bound _ hc0 fun x => ?_).trans hcℓ
    simp [hAdef, Real.norm_eq_abs, abs_of_nonneg hc0]
  refine ⟨A, hAnorm, fun x₀ => ?_⟩
  have hlsq : ∀ x : ℝ, lsq A 0 x = (c * x) ^ 2 / 2 := by
    intro x
    simp only [lsq, hAdef, smul_apply, ContinuousLinearMap.id_apply, sub_zero, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
  have hlw : ∀ j : ℕ, lw A (1 / ℓ ^ 2) 0 x₀ j = (1 - 1 / (4 * k)) ^ j * x₀ := by
    intro j
    induction j with
    | zero => simp [lw]
    | succ j ih =>
      rw [lw, ih]
      simp only [hAdef, adjoint_smul_id, smul_apply, ContinuousLinearMap.id_apply, sub_zero,
        smul_eq_mul]
      have hω : 1 / ℓ ^ 2 * (c * c) = 1 / (4 * k) := by
        rw [← sq, hc2]; field_simp
      linear_combination (-(1 - 1 / (4 * (k : ℝ))) ^ j * x₀) * hω
  have hbern : (1 : ℝ) / 2 ≤ (1 - 1 / (4 * k)) ^ (2 * k) := by
    have h := one_add_mul_le_pow (a := -(1 / (4 * (k : ℝ))))
      (by have : 1 / (4 * (k : ℝ)) ≤ 1 := by
            rw [div_le_one (by positivity)]
            have : (1 : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          linarith) (2 * k)
    rw [← sub_eq_add_neg] at h
    have e : (1 : ℝ) + ((2 * k : ℕ) : ℝ) * -(1 / (4 * (k : ℝ))) = 1 / 2 := by
      push_cast; field_simp; ring
    linarith
  have hlow : ℓ ^ 2 * ‖x₀ - 0‖ ^ 2 / (16 * k) ≤
      lsq A 0 (lw A (1 / ℓ ^ 2) 0 x₀ k) - lsq A 0 0 := by
    rw [hlsq, hlsq, hlw, sub_zero, Real.norm_eq_abs, sq_abs, mul_zero]
    have e : (c * ((1 - 1 / (4 * k)) ^ k * x₀)) ^ 2 / 2 - 0 ^ 2 / 2 =
        ℓ ^ 2 / (4 * k) * (1 - 1 / (4 * k)) ^ (2 * k) * x₀ ^ 2 / 2 := by
      rw [← hc2, pow_mul']; ring
    rw [e]
    have hx : 0 ≤ ℓ ^ 2 / (4 * k) * x₀ ^ 2 := by positivity
    have : ℓ ^ 2 * x₀ ^ 2 / (16 * k) = ℓ ^ 2 / (4 * k) * x₀ ^ 2 * (1 / 2) / 2 := by
      field_simp; ring
    rw [this]
    nlinarith
  refine ⟨hlow, fun hk32 hx0 => ?_⟩
  have hn := nl_rate A 0 hℓ hAnorm x₀ 0 hk
  refine lt_of_le_of_lt hn (lt_of_lt_of_le ?_ hlow)
  have hk32' : (32 : ℝ) ≤ k := by exact_mod_cast hk32
  have hx : 0 < ‖x₀ - 0‖ ^ 2 := by rw [sub_zero]; positivity
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_pos (mul_pos (pow_pos hℓ 2) hx) hk', mul_pos (pow_pos hℓ 2) hx]

/-! ## 5. Noise propagation and semi-convergence -/

/-- The scheme is affine in `(data, start)`: the difference of two runs is the run on the
difference of the data, started from the difference of the starts. -/
theorem nlState_sub (A : E →L[ℝ] F) (ℓ : ℝ) (d d' : F) (z₀ z₀' : E) (k : ℕ) :
    nlState A ℓ d z₀ k - nlState A ℓ d' z₀' k = nlState A ℓ (d - d') (z₀ - z₀') k := by
  induction k with
  | zero => simp [nlState]
  | succ k ih =>
    rw [nlState.eq_2, nlState.eq_2, nlState.eq_2, ← ih]
    have hc : ∀ y z y' z' : E,
        nlCouple k (y - y') (z - z') = nlCouple k y z - nlCouple k y' z' := by
      intro y z y' z'; simp only [nlCouple, smul_sub]; abel
    simp only [Prod.fst_sub, Prod.snd_sub, hc, Prod.mk_sub_mk]
    ext <;> simp only [map_sub, smul_sub] <;> abel

/-- With `‖A‖ ≤ ℓ`, the Landweber map `v ↦ v − ℓ⁻² A†A v` is nonexpansive. -/
theorem norm_sub_landweber_le (A : E →L[ℝ] F) {ℓ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (v : E) :
    ‖v - (1 / ℓ ^ 2) • adjoint A (A v)‖ ≤ ‖v‖ := by
  have hL : 0 < ℓ ^ 2 := pow_pos hℓ 2
  have h1 : ‖adjoint A (A v)‖ ≤ ℓ * ‖A v‖ :=
    (norm_adjoint_apply_le A _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have h2 : ‖adjoint A (A v)‖ ^ 2 ≤ ℓ ^ 2 * ‖A v‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) h1 2; nlinarith
  have hi : ⟪v, adjoint A (A v)⟫ = ‖A v‖ ^ 2 := by
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sub_sq_real, inner_smul_right, hi, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / ℓ ^ 2), mul_pow]
  have e : (1 / ℓ ^ 2) ^ 2 * (ℓ ^ 2 * ‖A v‖ ^ 2) = 1 / ℓ ^ 2 * ‖A v‖ ^ 2 := by
    field_simp
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg (1 / ℓ ^ 2)), sq_nonneg ‖A v‖,
    (by positivity : (0 : ℝ) ≤ 1 / ℓ ^ 2)]

/-- Noise-only run, dual sequence: `‖z_k‖² ≤ (k (k + 1) / (4ℓ²)) ‖d‖²`. -/
theorem nlZ_noise_sq (A : E →L[ℝ] F) (d : F) {ℓ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (k : ℕ) :
    ‖nlZ A ℓ d 0 k‖ ^ 2 ≤ (k : ℝ) * (k + 1) / (4 * ℓ ^ 2) * ‖d‖ ^ 2 := by
  have h := nl_lyapunov A d hℓ hA 0 0 k
  have h0 : lsq A d 0 = ‖d‖ ^ 2 / 2 := by simp [lsq]
  have hy := lsq_nonneg A d (nlY A ℓ d 0 k)
  have hc : (0 : ℝ) ≤ (k : ℝ) * (k + 1) / (4 * ℓ ^ 2) := by positivity
  simp only [h0, sub_zero, norm_zero] at h
  nlinarith [mul_nonneg hc hy]

/-- Noise-only run, dual sequence in norm form: `‖d‖ ≤ δ ⇒ ‖z_k‖ ≤ (k + 1) δ / (2ℓ)`. -/
theorem nlZ_noise (A : E →L[ℝ] F) (d : F) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ)
    (hd : ‖d‖ ≤ δ) (k : ℕ) : ‖nlZ A ℓ d 0 k‖ ≤ ((k : ℝ) + 1) * δ / (2 * ℓ) := by
  have h := nlZ_noise_sq A d hℓ hA k
  have hδ : 0 ≤ δ := (norm_nonneg d).trans hd
  have hd2 : ‖d‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg d) hd 2
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h.trans ?_)
  rw [div_pow, mul_pow, mul_pow]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have : (k : ℝ) * (k + 1) ≤ (k + 1) ^ 2 := by nlinarith
  nlinarith [mul_le_mul this hd2 (sq_nonneg _) (by positivity), pow_pos hℓ 2,
    mul_nonneg (mul_nonneg hk (by linarith : (0 : ℝ) ≤ k + 1)) (sq_nonneg δ)]

/-- Noise-only run, output sequence: `‖d‖ ≤ δ ⇒ ‖y_k‖ ≤ 3kδ / (2ℓ)`. Together with
`nlState_sub` this is the stability of Nesterov-accelerated Landweber: the noise is amplified at
most linearly in `k` (Landweber: `√k`). -/
theorem nlY_noise (A : E →L[ℝ] F) (d : F) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ)
    (hd : ‖d‖ ≤ δ) (k : ℕ) : ‖nlY A ℓ d 0 k‖ ≤ 3 * k * δ / (2 * ℓ) := by
  have hδ : 0 ≤ δ := (norm_nonneg d).trans hd
  set B := δ / (2 * ℓ) with hB
  have hB0 : 0 ≤ B := by positivity
  induction k with
  | zero => simp [nlY, nlState]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hz := nlZ_noise A d hℓ hA hd k
    have hy' : nlY A ℓ d 0 (k + 1) =
        (nlCouple k (nlY A ℓ d 0 k) (nlZ A ℓ d 0 k) - (1 / ℓ ^ 2) •
          adjoint A (A (nlCouple k (nlY A ℓ d 0 k) (nlZ A ℓ d 0 k)))) +
          (1 / ℓ ^ 2) • adjoint A d := by
      change (nlState A ℓ d 0 (k + 1)).1 = _
      rw [nlState.eq_2]
      simp only [nlY, nlZ, map_sub, smul_sub]
      abel
    set y := nlY A ℓ d 0 k
    set z := nlZ A ℓ d 0 k
    set x := nlCouple k y z with hx
    have hxn : ‖x‖ ≤ (3 * k + 1) * B := by
      have h1 : ‖x‖ ≤ (k / (k + 2)) * ‖y‖ + (2 / (k + 2)) * ‖z‖ := by
        rw [hx, nlCouple]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have hy3 : ‖y‖ ≤ 3 * k * B := by rw [hB]; convert ih using 1; ring
      have hz3 : ‖z‖ ≤ (k + 1) * B := by rw [hB]; convert hz using 1; ring
      have h2 : (k / (k + 2)) * ‖y‖ + (2 / (k + 2)) * ‖z‖ ≤
          (k / (k + 2)) * (3 * k * B) + (2 / (k + 2)) * ((k + 1) * B) := by
        gcongr
      have h3 : (k / (k + 2)) * (3 * k * B) + (2 / ((k : ℝ) + 2)) * ((k + 1) * B) =
          (3 * k ^ 2 + 2 * k + 2) / (k + 2) * B := by
        field_simp; ring
      have h4 : (3 * (k : ℝ) ^ 2 + 2 * k + 2) / (k + 2) ≤ 3 * k + 1 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith
      nlinarith [mul_le_mul_of_nonneg_right h4 hB0]
    have hdn : ‖(1 / ℓ ^ 2) • adjoint A d‖ ≤ 2 * B := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := (norm_adjoint_apply_le A d).trans
        (mul_le_mul hA hd (norm_nonneg _) hℓ.le)
      rw [hB]
      calc 1 / ℓ ^ 2 * ‖adjoint A d‖ ≤ 1 / ℓ ^ 2 * (ℓ * δ) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ = 2 * (δ / (2 * ℓ)) := by field_simp
    rw [hy']
    calc ‖x - (1 / ℓ ^ 2) • adjoint A (A x) + (1 / ℓ ^ 2) • adjoint A d‖
        ≤ ‖x - (1 / ℓ ^ 2) • adjoint A (A x)‖ + ‖(1 / ℓ ^ 2) • adjoint A d‖ := norm_add_le _ _
      _ ≤ ‖x‖ + 2 * B := add_le_add (norm_sub_landweber_le A hℓ hA x) hdn
      _ ≤ (3 * k + 1) * B + 2 * B := by linarith
      _ = 3 * ((k + 1 : ℕ) : ℝ) * δ / (2 * ℓ) := by rw [hB]; push_cast; ring

/-- Noise-only run, data space: for `k ≥ 1`, `‖A y_k − d‖ ≤ ‖d‖`. -/
theorem nl_noise_resid (A : E →L[ℝ] F) (d : F) {ℓ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) {k : ℕ}
    (hk : 0 < k) : ‖A (nlY A ℓ d 0 k) - d‖ ≤ ‖d‖ := by
  have h := nl_lyapunov A d hℓ hA 0 0 k
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hc : (0 : ℝ) < (k : ℝ) * (k + 1) / (4 * ℓ ^ 2) := by positivity
  have h0 : lsq A d 0 = ‖d‖ ^ 2 / 2 := by simp [lsq]
  simp only [h0, sub_zero, norm_zero] at h
  have hle : lsq A d (nlY A ℓ d 0 k) ≤ ‖d‖ ^ 2 / 2 := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_pos hc (sub_pos.mpr hcon), sq_nonneg ‖nlZ A ℓ d 0 k‖]
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  unfold lsq at hle; linarith

/-- **Error splitting (deterministic semi-convergence inequality).** For data `yδ` with
`‖yδ − y‖ ≤ δ`, the noisy iterate from `z₀` differs from the exact-data iterate from `z₀` by at most
`3kδ / (2ℓ)`; hence for any target `x`, `‖y_k^δ − x‖ ≤ ‖y_k − x‖ + 3kδ / (2ℓ)`. -/
theorem nl_error_split (A : E →L[ℝ] F) {ℓ δ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (y yδ : F)
    (hδ : ‖yδ - y‖ ≤ δ) (z₀ x : E) (k : ℕ) :
    ‖nlY A ℓ yδ z₀ k - x‖ ≤ ‖nlY A ℓ y z₀ k - x‖ + 3 * k * δ / (2 * ℓ) := by
  have e : nlY A ℓ yδ z₀ k - nlY A ℓ y z₀ k = nlY A ℓ (yδ - y) 0 k := by
    have := congrArg Prod.fst (nlState_sub A ℓ yδ y z₀ z₀ k)
    rw [sub_self] at this
    simpa [nlY] using this
  have hn := nlY_noise A (yδ - y) hℓ hA hδ k
  calc ‖nlY A ℓ yδ z₀ k - x‖ = ‖(nlY A ℓ y z₀ k - x) + nlY A ℓ (yδ - y) 0 k‖ := by
        rw [← e]; congr 1; abel
    _ ≤ ‖nlY A ℓ y z₀ k - x‖ + ‖nlY A ℓ (yδ - y) 0 k‖ := norm_add_le _ _
    _ ≤ _ := by linarith

/-- **Semi-convergence in the brief's shape.** If the exact-data iterates approximate `x†` at the
rate `ρ / k` (a hypothesis here; it holds under a source condition, which is not proved in this
file), then the noisy error satisfies `‖y_k^δ − x†‖² ≤ 2 (ρ² / k² + 9 k² δ² / (4ℓ²))`. -/
theorem nl_semiconvergence (A : E →L[ℝ] F) {ℓ δ ρ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (y yδ : F)
    (hδ : ‖yδ - y‖ ≤ δ) (z₀ x : E)
    (hrate : ∀ j : ℕ, 0 < j → ‖nlY A ℓ y z₀ j - x‖ ≤ ρ / j) {k : ℕ} (hk : 0 < k) :
    ‖nlY A ℓ yδ z₀ k - x‖ ^ 2 ≤
      2 * (ρ ^ 2 / (k : ℝ) ^ 2 + 9 * (k : ℝ) ^ 2 * δ ^ 2 / (4 * ℓ ^ 2)) := by
  have h : ‖nlY A ℓ yδ z₀ k - x‖ ≤ ρ / k + 3 * k * δ / (2 * ℓ) := by
    have := nl_error_split A hℓ hA y yδ hδ z₀ x k; have := hrate k hk; linarith
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e1 : (ρ / k) ^ 2 = ρ ^ 2 / (k : ℝ) ^ 2 := by rw [div_pow]
  have e2 : (3 * k * δ / (2 * ℓ)) ^ 2 = 9 * (k : ℝ) ^ 2 * δ ^ 2 / (4 * ℓ ^ 2) := by
    field_simp; ring
  rw [← e1, ← e2]
  have h0 := norm_nonneg (nlY A ℓ yδ z₀ k - x)
  nlinarith [sq_nonneg (ρ / k - 3 * k * δ / (2 * ℓ)), pow_le_pow_left₀ h0 h 2]

/-- **Balanced stopping `k* ∝ δ^{-1/2}`.** Under the same approximation-rate hypothesis, stopping at
`k* = ⌈s⌉`, `s = √(2ℓρ / (3δ))`, gives `‖y_{k*}^δ − x†‖ ≤ 3δ (2s + 1) / (2ℓ)`, i.e. error
`O(√(ρδ/ℓ))`. -/
theorem nl_balanced_stop (A : E →L[ℝ] F) {ℓ δ ρ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (hδ0 : 0 < δ)
    (hρ : 0 < ρ) (y yδ : F) (hδ : ‖yδ - y‖ ≤ δ) (z₀ x : E)
    (hrate : ∀ j : ℕ, 0 < j → ‖nlY A ℓ y z₀ j - x‖ ≤ ρ / j) :
    ‖nlY A ℓ yδ z₀ ⌈√(2 * ℓ * ρ / (3 * δ))⌉₊ - x‖ ≤
      3 * δ * (2 * √(2 * ℓ * ρ / (3 * δ)) + 1) / (2 * ℓ) := by
  set s := √(2 * ℓ * ρ / (3 * δ)) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 2 * ℓ * ρ / (3 * δ) := Real.sq_sqrt (by positivity)
  set k := ⌈s⌉₊ with hkdef
  have hk : 0 < k := Nat.ceil_pos.mpr hs0
  have hks : s ≤ k := Nat.le_ceil s
  have hks1 : (k : ℝ) < s + 1 := Nat.ceil_lt_add_one hs0.le
  have h : ‖nlY A ℓ yδ z₀ k - x‖ ≤ ρ / k + 3 * k * δ / (2 * ℓ) := by
    have := nl_error_split A hℓ hA y yδ hδ z₀ x k; have := hrate k hk; linarith
  have hρs : ρ / k ≤ 3 * δ * s / (2 * ℓ) := by
    have hρ' : ρ = 3 * δ * s ^ 2 / (2 * ℓ) := by rw [hs2]; field_simp
    rw [div_le_div_iff₀ (by positivity) (by positivity), hρ']
    have : 0 ≤ 3 * δ * s / (2 * ℓ) := by positivity
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hks (by positivity : (0 : ℝ) ≤ 3 * δ * s * (2 * ℓ))]
  have hkδ : 3 * k * δ / (2 * ℓ) ≤ 3 * δ * (s + 1) / (2 * ℓ) := by
    apply div_le_div_of_nonneg_right _ (by positivity); nlinarith
  calc _ ≤ ρ / k + 3 * k * δ / (2 * ℓ) := h
    _ ≤ 3 * δ * s / (2 * ℓ) + 3 * δ * (s + 1) / (2 * ℓ) := add_le_add hρs hkδ
    _ = _ := by ring

/-! ## 6. Discrepancy stopping: `k* = O(1/δ)` (Nesterov) against `O(1/δ²)` (Landweber) -/

/-- **Nesterov discrepancy reach.** With `‖A x† − yδ‖ ≤ δ`, `τ ≥ 1`, `k ≥ 1` and
`4ℓ² ‖z₀ − x†‖² ≤ (τ² − 1) δ² k (k + 1)`, the residual is below `τδ`. -/
theorem nl_discrepancy (A : E →L[ℝ] F) {ℓ δ τ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ) (yδ : F)
    (z₀ x : E) (hδ : ‖A x - yδ‖ ≤ δ) (hτ : 1 ≤ τ) {k : ℕ} (hk : 0 < k)
    (hreach : 4 * ℓ ^ 2 * ‖z₀ - x‖ ^ 2 ≤ (τ ^ 2 - 1) * δ ^ 2 * (k * (k + 1))) :
    ‖A (nlY A ℓ yδ z₀ k) - yδ‖ ≤ τ * δ := by
  have hr := nl_rate A yδ hℓ hA z₀ x hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hb : 2 * ℓ ^ 2 * ‖z₀ - x‖ ^ 2 / ((k : ℝ) * (k + 1)) ≤ (τ ^ 2 - 1) * δ ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hd2 : ‖A x - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  unfold lsq at hr
  nlinarith

/-- **Nesterov discrepancy index.** It suffices that `2ℓ ‖z₀ − x†‖ ≤ δ √(τ² − 1) k`: the
discrepancy stopping index is at most `⌈2ℓ ‖z₀ − x†‖ / (δ √(τ² − 1))⌉ = O(1/δ)`. -/
theorem nl_discrepancy_of_index (A : E →L[ℝ] F) {ℓ δ τ : ℝ} (hℓ : 0 < ℓ) (hA : ‖A‖ ≤ ℓ)
    (yδ : F) (z₀ x : E) (hδ : ‖A x - yδ‖ ≤ δ) (hτ : 1 ≤ τ) {k : ℕ} (hk : 0 < k)
    (hidx : 2 * ℓ * ‖z₀ - x‖ ≤ δ * √(τ ^ 2 - 1) * k) :
    ‖A (nlY A ℓ yδ z₀ k) - yδ‖ ≤ τ * δ := by
  refine nl_discrepancy A hℓ hA yδ z₀ x hδ hτ hk ?_
  have hk' : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : 0 ≤ 2 * ℓ * ‖z₀ - x‖ := by positivity
  have hsq := pow_le_pow_left₀ h0 hidx 2
  have hτ2 : 0 ≤ τ ^ 2 - 1 := by nlinarith
  simp only [mul_pow, Real.sq_sqrt hτ2] at hsq
  nlinarith [mul_nonneg (mul_nonneg hτ2 (sq_nonneg δ)) hk']

/-- **Landweber discrepancy reach.** With `‖A x† − yδ‖ ≤ δ`, `τ ≥ 1`, `0 < ω`, `ωℓ² ≤ 1`, `k ≥ 1`
and `‖x₀ − x†‖² ≤ (τ² − 1) δ² ω k`, the residual is below `τδ`: the index bound is
`‖x₀ − x†‖² / ((τ² − 1) δ² ω) = O(1/δ²)`. -/
theorem lw_discrepancy (A : E →L[ℝ] F) {ℓ ω δ τ : ℝ} (hA : ‖A‖ ≤ ℓ) (hω : 0 < ω)
    (hωℓ : ω * ℓ ^ 2 ≤ 1) (yδ : F) (x₀ x : E) (hδ : ‖A x - yδ‖ ≤ δ) (hτ : 1 ≤ τ) {k : ℕ}
    (hk : 0 < k) (hreach : ‖x₀ - x‖ ^ 2 ≤ (τ ^ 2 - 1) * δ ^ 2 * (ω * k)) :
    ‖A (lw A ω yδ x₀ k) - yδ‖ ≤ τ * δ := by
  have hr := lw_rate A yδ hA hω hωℓ x₀ x hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hb : ‖x₀ - x‖ ^ 2 / (2 * ω * k) ≤ (τ ^ 2 - 1) * δ ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hd2 : ‖A x - yδ‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hδ 2
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  unfold lsq at hr
  nlinarith

end MathlibExt.Analysis.Scattering.NesterovAcceleratedLandweberTomographyND
