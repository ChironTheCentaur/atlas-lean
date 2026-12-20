/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# ADMM for composite regularized tomography (Track X2)

We formalize the alternating direction method of multipliers (ADMM) for the linearly constrained
composite problem

  `minimize f x + g z  subject to  A x + B z = c`

on real inner product spaces `X, Z, Y`, with `A : X →ₗ[ℝ] Y`, `B : Z →ₗ[ℝ] Y`, penalty `ρ > 0` and
**exact** subproblem solutions, which enter as hypotheses (the subproblem minimisers are assumed to
exist; their existence is not proved here).  The tomography instance is the composite regularized
reconstruction `minimize ½‖K x - d‖² + g x` (forward operator `K`, data `d`, regularizer `g`) in its
splitting form `x - z = 0`.

## Main results

* `argmin_variational`: a minimiser of `h w + ⟪p, L w⟫ + ρ/2 ‖L w + r‖²` with `h` `μ`-strongly
  convex (`μ = 0`: convex) satisfies the variational inequality
  `μ/2 ‖w - w₀‖² ≤ h w - h w₀ + ⟪p + ρ (L w₀ + r), L (w - w₀)⟫`.
* `admm_step`: the He–Yuan one-step Lyapunov inequality.
* `admm_ergodic_gap` (**He–Yuan O(1/N) ergodic rate**): for every feasible `(xs, zs)` and every
  multiplier `yy`, the ergodic averages satisfy
  `f x̄ + g z̄ - f xs - g zs + ⟪yy, A x̄ + B z̄ - c⟫ ≤ (ρ/2 ‖B (z₀ - zs)‖² + ‖yy - y₀‖²/(2ρ)) / N`.
  Corollaries: `admm_ergodic_objective_le`, `admm_ergodic_feasibility_le`,
  `admm_ergodic_objective_ge` (with a Lagrangian saddle multiplier).
* Douglas–Rachford equivalence (Gabay): with the dual resolvent-type maps `resB`, `resA`
  built from the subproblem selections, `admmIter_isRun` (the selection iteration is an ADMM run)
  and `admm_dr_equivalence`: `v k := y k + ρ (A x (k+1) - c)` obeys exactly the Douglas–Rachford
  recursion `v (k+1) = drOp (v k)` and `y (k+1) = resB (v k)`.  `resB_firm`, `resA_firm`: both maps
  are firmly nonexpansive; `drOp_firm`: the DR operator is firmly nonexpansive;
  `admm_dr_step_antitone`: the DR increments of ADMM are nonincreasing.
* Linear rate (one clean case): `drOp_contraction` and `admm_dual_linear_rate`: if the reflection
  `2 resB - id` is a `q`-contraction, the DR sequence and the ADMM multipliers converge Q-linearly
  with factor `(1 + q)/2`.  `reflB_contraction_consensus`: in the splitting form `B = -id`, a
  `μ`-strongly convex `g` with unique `Lg`-Lipschitz subgradients gives
  `‖R u - R u'‖² ≤ (1 - 4ρμ/(Lg + ρ)²) ‖u - u'‖²` (Deng–Yin type);
  `subgradient_eq_of_hasGradientAt` supplies the unique-subgradient hypothesis for
  differentiable `g`.
* Tomography instance: `tomoFidelity_convex`, `tomo_admm_ergodic_gap`, and for the Tikhonov
  regularizer `λ/2 ‖z‖²` the explicit linear factor `q = |λ - ρ|/(λ + ρ)` (`tikhonov_reflB_sq_le`,
  `tikhonov_admm_linear_rate`), with `ρ = λ` making the reflection constant.

## Not attacked

* Existence of the subproblem minimisers (prox existence for lower semicontinuous `f, g`).
* Identification of `resA`, `resB` with the proximal maps of the conjugate dual functions
  `f* ∘ (-Aᵀ) + ⟪c, ·⟫`, `g* ∘ (-Bᵀ)` (conjugate duality is not used; the DR equivalence is the
  exact algebraic identity above, plus firm nonexpansiveness proved directly).
* Non-ergodic rates, convergence of the iterates in general, and the other Deng–Yin linear-rate
  scenarios (strong convexity of `f` with full-rank `A`, etc.).

Cites Track V1 (atlas-lean draft PR #682, Chambolle–Pock: same ergodic/Lyapunov method with prox
variational inequalities) and Track R4/T3 (#656, #663) for the Landweber-type baselines.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Finset

namespace MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND

/-! ## Section 1. Variational inequality of a penalised minimiser -/

/-- If `0 ≤ a + t b` for every `t ∈ (0, 1]`, then `0 ≤ a`. -/
theorem nonneg_of_forall_small (a b : ℝ) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ a + t * b) :
    0 ≤ a := by
  by_contra ha
  push Not at ha
  set t : ℝ := min 1 (-a / (|b| + 1)) with ht
  have hb1 : 0 < |b| + 1 := by positivity
  have htpos : 0 < t := lt_min one_pos (div_pos (by linarith) hb1)
  have ht1 : t ≤ 1 := min_le_left _ _
  have htle : t ≤ -a / (|b| + 1) := min_le_right _ _
  have h1 := h t htpos ht1
  have h2 : t * b ≤ t * |b| := mul_le_mul_of_nonneg_left (le_abs_self b) htpos.le
  have h3 : t * (|b| + 1) ≤ -a := by rwa [le_div_iff₀ hb1] at htle
  nlinarith

variable {X Z Y W : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- `μ`-strong convexity along segments, in explicit form (`μ = 0`: convexity). -/
def IsStrongConvex (μ : ℝ) (h : W → ℝ) : Prop :=
  ∀ a b : W, ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
    h (a + t • (b - a)) ≤ (1 - t) * h a + t * h b - μ / 2 * t * (1 - t) * ‖b - a‖ ^ 2

/-- A convex function (on the whole space) is `0`-strongly convex. -/
theorem isStrongConvex_zero_of_convexOn {h : W → ℝ} (hh : ConvexOn ℝ Set.univ h) :
    IsStrongConvex 0 h := by
  intro a b t ht0 ht1
  have key := hh.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : (0 : ℝ) ≤ 1 - t) ht0
    (by ring)
  have he : (1 - t) • a + t • b = a + t • (b - a) := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [he] at key
  simp only [smul_eq_mul] at key
  linarith

/-- A `μ`-strongly convex function with `μ ≥ 0` is convex. -/
theorem isStrongConvex_zero_of_strong {μ : ℝ} {h : W → ℝ} (hh : IsStrongConvex μ h) (hμ : 0 ≤ μ) :
    IsStrongConvex 0 h := by
  intro a b t ht0 ht1
  have := hh a b t ht0 ht1
  have : 0 ≤ μ / 2 * t * (1 - t) * ‖b - a‖ ^ 2 := by
    have : 0 ≤ 1 - t := by linarith
    positivity
  linarith

/-- **Variational inequality.** If `w₀` minimises `h w + ⟪p, L w⟫ + ρ/2 ‖L w + r‖²` and `h` is
`μ`-strongly convex, then `μ/2 ‖w - w₀‖² ≤ h w - h w₀ + ⟪p + ρ • (L w₀ + r), L (w - w₀)⟫`. -/
theorem argmin_variational (L : W →ₗ[ℝ] Y) (h : W → ℝ) (p r : Y) (ρ μ : ℝ)
    (hconv : IsStrongConvex μ h) (w₀ : W)
    (hmin : ∀ w, h w₀ + inner ℝ p (L w₀) + ρ / 2 * ‖L w₀ + r‖ ^ 2 ≤
      h w + inner ℝ p (L w) + ρ / 2 * ‖L w + r‖ ^ 2) (w : W) :
    μ / 2 * ‖w - w₀‖ ^ 2 ≤ h w - h w₀ + inner ℝ (p + ρ • (L w₀ + r)) (L (w - w₀)) := by
  set d := w - w₀
  set q := L w₀ + r
  set e := L d
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 →
      0 ≤ (h w - h w₀ + inner ℝ p e + ρ * inner ℝ q e - μ / 2 * ‖d‖ ^ 2) +
        t * (μ / 2 * ‖d‖ ^ 2 + ρ / 2 * ‖e‖ ^ 2) := by
    intro t ht0 ht1
    have h1 := hmin (w₀ + t • d)
    have h2 := hconv w₀ w t ht0.le ht1
    have hL : L (w₀ + t • d) + r = q + t • e := by
      simp only [map_add, map_smul, q, e]; abel
    have hp : inner ℝ p (L (w₀ + t • d)) = inner ℝ p (L w₀) + t * inner ℝ p e := by
      simp [map_add, map_smul, inner_add_right, inner_smul_right, e]
    have hn : ‖q + t • e‖ ^ 2 = ‖q‖ ^ 2 + 2 * t * inner ℝ q e + t ^ 2 * ‖e‖ ^ 2 := by
      rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    rw [hL, hp, hn] at h1
    change h (w₀ + t • d) ≤ (1 - t) * h w₀ + t * h w - μ / 2 * t * (1 - t) * ‖d‖ ^ 2 at h2
    have h3 : 0 ≤ t * ((h w - h w₀ + inner ℝ p e + ρ * inner ℝ q e - μ / 2 * ‖d‖ ^ 2) +
        t * (μ / 2 * ‖d‖ ^ 2 + ρ / 2 * ‖e‖ ^ 2)) := by
      nlinarith
    exact (mul_nonneg_iff_of_pos_left ht0).mp h3
  have := nonneg_of_forall_small _ _ key
  rw [inner_add_left, inner_smul_left]
  simp only [RCLike.conj_to_real]
  linarith

/-! ## Section 2. ADMM and the He–Yuan ergodic rate -/

/-- Augmented Lagrangian `L_ρ(x, z, y) = f x + g z + ⟪y, A x + B z - c⟫ + ρ/2 ‖A x + B z - c‖²`. -/
def augLag (f : X → ℝ) (g : Z → ℝ) (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (ρ : ℝ)
    (x : X) (z : Z) (y : Y) : ℝ :=
  f x + g z + inner ℝ y (A x + B z - c) + ρ / 2 * ‖A x + B z - c‖ ^ 2

/-- An ADMM run with exact subproblem solutions (hypotheses): `x (k+1)` minimises
`L_ρ(·, z k, y k)`, `z (k+1)` minimises `L_ρ(x (k+1), ·, y k)`, and the multiplier update is
`y (k+1) = y k + ρ (A x (k+1) + B z (k+1) - c)`. -/
structure IsADMMRun (f : X → ℝ) (g : Z → ℝ) (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (ρ : ℝ)
    (x : ℕ → X) (z : ℕ → Z) (y : ℕ → Y) : Prop where
  x_min : ∀ k w, augLag f g A B c ρ (x (k + 1)) (z k) (y k) ≤ augLag f g A B c ρ w (z k) (y k)
  z_min : ∀ k w, augLag f g A B c ρ (x (k + 1)) (z (k + 1)) (y k) ≤
    augLag f g A B c ρ (x (k + 1)) w (y k)
  y_upd : ∀ k, y (k + 1) = y k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)

variable {f : X → ℝ} {g : Z → ℝ} {A : X →ₗ[ℝ] Y} {B : Z →ₗ[ℝ] Y} {c : Y} {ρ : ℝ}
  {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}

/-- Optimality of the `x`-step: `0 ≤ f w - f x⁺ + ⟪y k + ρ (A x⁺ + B z k - c), A (w - x⁺)⟫`. -/
theorem IsADMMRun.x_opt (hrun : IsADMMRun f g A B c ρ x z y)
    (hf : IsStrongConvex 0 f) (k : ℕ) (w : X) :
    0 ≤ f w - f (x (k + 1)) +
      inner ℝ (y k + ρ • (A (x (k + 1)) + B (z k) - c)) (A (w - x (k + 1))) := by
  have hv := argmin_variational A f (y k) (B (z k) - c) ρ 0 hf (x (k + 1)) (fun w' => by
    have := hrun.x_min k w'
    simp only [augLag, inner_add_right, inner_sub_right] at this
    have e1 : ∀ u : X, A u + B (z k) - c = A u + (B (z k) - c) := fun u => by abel
    rw [e1, e1] at this
    linarith) w
  have e2 : A (x (k + 1)) + (B (z k) - c) = A (x (k + 1)) + B (z k) - c := by abel
  rw [e2] at hv
  linarith [show (0 : ℝ) / 2 * ‖w - x (k + 1)‖ ^ 2 = 0 by ring]

/-- Optimality of the `z`-step: `0 ≤ g w - g z⁺ + ⟪y (k+1), B (w - z⁺)⟫`. -/
theorem IsADMMRun.z_opt (hrun : IsADMMRun f g A B c ρ x z y)
    (hg : IsStrongConvex 0 g) (k : ℕ) (w : Z) :
    0 ≤ g w - g (z (k + 1)) + inner ℝ (y (k + 1)) (B (w - z (k + 1))) := by
  have hv := argmin_variational B g (y k) (A (x (k + 1)) - c) ρ 0 hg (z (k + 1)) (fun w' => by
    have := hrun.z_min k w'
    simp only [augLag, inner_add_right, inner_sub_right] at this
    have e1 : ∀ u : Z, A (x (k + 1)) + B u - c = B u + (A (x (k + 1)) - c) := fun u => by abel
    rw [e1, e1] at this
    linarith) w
  have e2 : y k + ρ • (B (z (k + 1)) + (A (x (k + 1)) - c)) = y (k + 1) := by
    rw [hrun.y_upd k]; congr 2; abel
  rw [e2] at hv
  linarith [show (0 : ℝ) / 2 * ‖w - z (k + 1)‖ ^ 2 = 0 by ring]

/-- Constraint residual `A x + B z - c`. -/
def resid (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (x : X) (z : Z) : Y := A x + B z - c

/-- The He–Yuan Lyapunov function `ρ/2 ‖B (z k - zs)‖² + ‖yy - y k‖² / (2ρ)`. -/
def admmLyap (B : Z →ₗ[ℝ] Y) (ρ : ℝ) (z : ℕ → Z) (y : ℕ → Y) (zs : Z) (yy : Y) (k : ℕ) : ℝ :=
  ρ / 2 * ‖B (z k - zs)‖ ^ 2 + ‖yy - y k‖ ^ 2 / (2 * ρ)

/-- The vector algebra behind the one-step inequality. -/
theorem step_alg (yk r e q s : Y) (ρ Fx Gz : ℝ) (hρ : 0 < ρ)
    (X1 : 0 ≤ Fx + inner ℝ (yk + ρ • (r + e)) (-r + q))
    (Z1 : 0 ≤ Gz + inner ℝ (yk + ρ • r) (-q)) :
    -Fx - Gz + inner ℝ (s + yk) r ≤
      (ρ / 2 * ‖e + q‖ ^ 2 + ‖s‖ ^ 2 / (2 * ρ)) -
        (ρ / 2 * ‖q‖ ^ 2 + ‖s - ρ • r‖ ^ 2 / (2 * ρ)) := by
  have h1 : ‖s‖ ^ 2 / (2 * ρ) - ‖s - ρ • r‖ ^ 2 / (2 * ρ) = inner ℝ s r - ρ / 2 * ‖r‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp
    ring
  have h3 : 0 ≤ ‖e + r‖ ^ 2 := sq_nonneg _
  rw [norm_add_sq_real] at h3
  rw [norm_add_sq_real e q]
  simp only [inner_add_left, inner_add_right, inner_neg_right, inner_smul_left,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq] at X1 Z1 ⊢
  have h4 := mul_nonneg hρ.le h3
  have hc : ρ * inner ℝ e r = ρ * inner ℝ r e := by rw [real_inner_comm]
  nlinarith

/-- **One-step inequality.** For feasible `(xs, zs)` and any multiplier `yy`,
`f x⁺ + g z⁺ - f xs - g zs + ⟪yy, r⁺⟫ ≤ V k - V (k+1)` with `V = admmLyap`. -/
theorem admm_step (hrun : IsADMMRun f g A B c ρ x z y) (hρ : 0 < ρ)
    (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g) (xs : X) (zs : Z)
    (hfeas : A xs + B zs = c) (yy : Y) (k : ℕ) :
    f (x (k + 1)) + g (z (k + 1)) - f xs - g zs +
        inner ℝ yy (resid A B c (x (k + 1)) (z (k + 1))) ≤
      admmLyap B ρ z y zs yy k - admmLyap B ρ z y zs yy (k + 1) := by
  have X1 := hrun.x_opt hf k xs
  have Z1 := hrun.z_opt hg k zs
  have hy := hrun.y_upd k
  set r := A (x (k + 1)) + B (z (k + 1)) - c with hr
  set e := B (z k) - B (z (k + 1)) with he
  set q := B (z (k + 1)) - B zs with hq
  set s := yy - y k with hs
  have hX : A (xs - x (k + 1)) = -r + q := by
    rw [map_sub, hr, hq, ← hfeas]; abel
  have hX' : y k + ρ • (A (x (k + 1)) + B (z k) - c) = y k + ρ • (r + e) := by
    rw [hr, he]; congr 2; abel
  have hZ : B (zs - z (k + 1)) = -q := by rw [map_sub, hq]; abel
  have hZ' : y (k + 1) = y k + ρ • r := hy
  rw [hX, hX'] at X1
  rw [hZ, hZ'] at Z1
  have hB0 : B (z k - zs) = e + q := by rw [map_sub, he, hq]; abel
  have hB1 : B (z (k + 1) - zs) = q := by rw [map_sub]
  have hy1 : yy - y (k + 1) = s - ρ • r := by rw [hZ', hs]; abel
  have hyy : yy = s + y k := by rw [hs]; abel
  simp only [admmLyap, resid]
  rw [hB0, hB1, hy1, ← hr, ← hs, hyy]
  have := step_alg (y k) r e q s ρ (f xs - f (x (k + 1))) (g zs - g (z (k + 1))) hρ X1 Z1
  linarith

/-- Summed form: `∑_{k<N} (f x(k+1) + g z(k+1) - f xs - g zs + ⟪yy, r(k+1)⟫) ≤ V 0`. -/
theorem admm_sum_le (hrun : IsADMMRun f g A B c ρ x z y) (hρ : 0 < ρ)
    (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g) (xs : X) (zs : Z)
    (hfeas : A xs + B zs = c) (yy : Y) (N : ℕ) :
    ∑ k ∈ range N, (f (x (k + 1)) + g (z (k + 1)) - f xs - g zs +
        inner ℝ yy (resid A B c (x (k + 1)) (z (k + 1)))) ≤ admmLyap B ρ z y zs yy 0 := by
  have h1 := sum_le_sum (fun k (_ : k ∈ range N) => admm_step hrun hρ hf hg xs zs hfeas yy k)
  rw [sum_range_sub'] at h1
  have h2 : 0 ≤ admmLyap B ρ z y zs yy N := by
    unfold admmLyap; have := hρ.le; positivity
  linarith

/-- Ergodic average `(1/N) ∑_{k<N} u (k+1)`. -/
def ergAvg {V : Type*} [AddCommGroup V] [Module ℝ V] (u : ℕ → V) (N : ℕ) : V :=
  (N : ℝ)⁻¹ • ∑ k ∈ range N, u (k + 1)

/-- Jensen along ergodic averages. -/
theorem IsStrongConvex.le_ergAvg {h : W → ℝ} (hh : IsStrongConvex 0 h) (u : ℕ → W) (N : ℕ)
    (hN : 0 < N) : h (ergAvg u N) ≤ (N : ℝ)⁻¹ * ∑ k ∈ range N, h (u (k + 1)) := by
  have hc : ConvexOn ℝ Set.univ h := by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
    have := hh a b t ht (by linarith)
    have e : s • a + t • b = a + t • (b - a) := by
      rw [smul_sub, show s = 1 - t by linarith, sub_smul, one_smul]; abel
    rw [e, smul_eq_mul, smul_eq_mul, show s = 1 - t by linarith]
    nlinarith [sq_nonneg ‖b - a‖, mul_nonneg ht (by linarith : (0 : ℝ) ≤ 1 - t)]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have := hc.map_sum_le (t := range N) (w := fun _ => (N : ℝ)⁻¹) (p := fun k => u (k + 1))
    (fun _ _ => by positivity) (by simp [hNr.ne']) (fun _ _ => Set.mem_univ _)
  simpa [ergAvg, ← smul_sum, smul_eq_mul, mul_sum] using this

/-- **He–Yuan ergodic O(1/N) rate.** For every feasible `(xs, zs)` and every multiplier `yy`,
`f x̄ + g z̄ - f xs - g zs + ⟪yy, A x̄ + B z̄ - c⟫ ≤`
`(ρ/2 ‖B (z 0 - zs)‖² + ‖yy - y 0‖²/(2ρ)) / N`. -/
theorem admm_ergodic_gap (hrun : IsADMMRun f g A B c ρ x z y) (hρ : 0 < ρ)
    (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g) (xs : X) (zs : Z)
    (hfeas : A xs + B zs = c) (yy : Y) (N : ℕ) (hN : 0 < N) :
    f (ergAvg x N) + g (ergAvg z N) - f xs - g zs +
        inner ℝ yy (resid A B c (ergAvg x N) (ergAvg z N)) ≤
      (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + ‖yy - y 0‖ ^ 2 / (2 * ρ)) / N := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hs := admm_sum_le hrun hρ hf hg xs zs hfeas yy N
  have jf := hf.le_ergAvg x N hN
  have jg := hg.le_ergAvg z N hN
  have hres : resid A B c (ergAvg x N) (ergAvg z N) =
      (N : ℝ)⁻¹ • ∑ k ∈ range N, resid A B c (x (k + 1)) (z (k + 1)) := by
    simp only [resid, ergAvg, map_smul, map_sum]
    rw [sum_sub_distrib, sum_add_distrib, sum_const, card_range, smul_sub, smul_add,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hNr.ne', one_smul]
  rw [hres, inner_smul_right, inner_sum]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have jf' := mul_le_mul_of_nonneg_left jf hNr.le
  have jg' := mul_le_mul_of_nonneg_left jg hNr.le
  rw [← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul] at jf' jg'
  unfold admmLyap at hs
  set S := ∑ i ∈ range N, inner ℝ yy (resid A B c (x (i + 1)) (z (i + 1)))
  have hT : f (ergAvg x N) + g (ergAvg z N) - f xs - g zs + (N : ℝ)⁻¹ * S =
      (N : ℝ)⁻¹ * (N * f (ergAvg x N) + N * g (ergAvg z N) - N * f xs - N * g zs + S) := by
    field_simp
  rw [hT, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (by linarith) hNr.le

/-- Objective gap (take `yy = 0`): for every feasible `(xs, zs)`,
`f x̄ + g z̄ - (f xs + g zs) ≤ (ρ/2 ‖B(z₀ - zs)‖² + ‖y₀‖²/(2ρ))/N`. -/
theorem admm_ergodic_objective_le (hrun : IsADMMRun f g A B c ρ x z y) (hρ : 0 < ρ)
    (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g) (xs : X) (zs : Z)
    (hfeas : A xs + B zs = c) (N : ℕ) (hN : 0 < N) :
    f (ergAvg x N) + g (ergAvg z N) - (f xs + g zs) ≤
      (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + ‖y 0‖ ^ 2 / (2 * ρ)) / N := by
  have := admm_ergodic_gap hrun hρ hf hg xs zs hfeas 0 N hN
  simp only [inner_zero_left, add_zero, zero_sub, norm_neg] at this
  linarith

/-- `ys` is a Lagrangian saddle multiplier for the feasible point `(xs, zs)`:
`f xs + g zs ≤ f x + g z + ⟪ys, A x + B z - c⟫` for all `x, z`. -/
def IsSaddleMult (f : X → ℝ) (g : Z → ℝ) (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y)
    (xs : X) (zs : Z) (ys : Y) : Prop :=
  ∀ x' z', f xs + g zs ≤ f x' + g z' + inner ℝ ys (resid A B c x' z')

/-- Objective lower bound from a saddle multiplier: `-‖ys‖ ‖r̄‖ ≤ f x̄ + g z̄ - (f xs + g zs)`. -/
theorem admm_ergodic_objective_ge {xs : X} {zs : Z} {ys : Y}
    (hsad : IsSaddleMult f g A B c xs zs ys) (N : ℕ) :
    -(‖ys‖ * ‖resid A B c (ergAvg x N) (ergAvg z N)‖) ≤
      f (ergAvg x N) + g (ergAvg z N) - (f xs + g zs) := by
  have h1 := hsad (ergAvg x N) (ergAvg z N)
  have h2 := real_inner_le_norm ys (resid A B c (ergAvg x N) (ergAvg z N))
  linarith

/-- **Feasibility rate.** With a saddle multiplier `ys` and any `γ ≥ 0`,
`γ ‖A x̄ + B z̄ - c‖ ≤ (ρ/2 ‖B (z₀ - zs)‖² + (‖ys - y₀‖ + γ)² / (2ρ)) / N`. -/
theorem admm_ergodic_feasibility_le (hrun : IsADMMRun f g A B c ρ x z y) (hρ : 0 < ρ)
    (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g) {xs : X} {zs : Z} {ys : Y}
    (hfeas : A xs + B zs = c) (hsad : IsSaddleMult f g A B c xs zs ys) (γ : ℝ) (hγ : 0 ≤ γ)
    (N : ℕ) (hN : 0 < N) :
    γ * ‖resid A B c (ergAvg x N) (ergAvg z N)‖ ≤
      (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + (‖ys - y 0‖ + γ) ^ 2 / (2 * ρ)) / N := by
  set rb := resid A B c (ergAvg x N) (ergAvg z N)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hRHS : 0 ≤ (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + (‖ys - y 0‖ + γ) ^ 2 / (2 * ρ)) / N := by
    have := hρ.le; positivity
  by_cases h0 : rb = 0
  · rw [h0, norm_zero, mul_zero]; exact hRHS
  have hnr : 0 < ‖rb‖ := norm_pos_iff.mpr h0
  set yy := ys + (γ / ‖rb‖) • rb
  have hg1 := admm_ergodic_gap hrun hρ hf hg xs zs hfeas yy N hN
  have hsd := hsad (ergAvg x N) (ergAvg z N)
  have hin : inner ℝ yy rb = inner ℝ ys rb + γ * ‖rb‖ := by
    simp only [yy, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq]
    field_simp
  have hnorm : ‖yy - y 0‖ ≤ ‖ys - y 0‖ + γ := by
    have e : yy - y 0 = (ys - y 0) + (γ / ‖rb‖) • rb := by simp only [yy]; abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_mul_cancel₀ _ hnr.ne']
  have hsq : ‖yy - y 0‖ ^ 2 ≤ (‖ys - y 0‖ + γ) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hmono : (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + ‖yy - y 0‖ ^ 2 / (2 * ρ)) / N ≤
      (ρ / 2 * ‖B (z 0 - zs)‖ ^ 2 + (‖ys - y 0‖ + γ) ^ 2 / (2 * ρ)) / N := by
    gcongr
  rw [hin] at hg1
  linarith

/-! ## Section 3. Douglas–Rachford equivalence (Gabay) -/

/-- `zsel` selects a minimiser of `g w + ⟪u, B w⟫ + ρ/2 ‖B w‖²` for every `u`. -/
def IsZSel (g : Z → ℝ) (B : Z →ₗ[ℝ] Y) (ρ : ℝ) (zsel : Y → Z) : Prop :=
  ∀ u w, g (zsel u) + inner ℝ u (B (zsel u)) + ρ / 2 * ‖B (zsel u)‖ ^ 2 ≤
    g w + inner ℝ u (B w) + ρ / 2 * ‖B w‖ ^ 2

/-- `xsel` selects a minimiser of `f w + ⟪v, A w⟫ + ρ/2 ‖A w - c‖²` for every `v`. -/
def IsXSel (f : X → ℝ) (A : X →ₗ[ℝ] Y) (c : Y) (ρ : ℝ) (xsel : Y → X) : Prop :=
  ∀ v w, f (xsel v) + inner ℝ v (A (xsel v)) + ρ / 2 * ‖A (xsel v) - c‖ ^ 2 ≤
    f w + inner ℝ v (A w) + ρ / 2 * ‖A w - c‖ ^ 2

/-- Dual map of the `z`-block: `resB u = u + ρ B (zsel u)`. -/
def resB (B : Z →ₗ[ℝ] Y) (ρ : ℝ) (zsel : Y → Z) (u : Y) : Y := u + ρ • B (zsel u)

/-- Dual map of the `x`-block: `resA v = v + ρ (A (xsel v) - c)`. -/
def resA (A : X →ₗ[ℝ] Y) (c : Y) (ρ : ℝ) (xsel : Y → X) (v : Y) : Y :=
  v + ρ • (A (xsel v) - c)

/-- Douglas–Rachford operator `T v = v + J_A (2 J_B v - v) - J_B v`. -/
def drOp (JA JB : Y → Y) (v : Y) : Y := v + JA ((2 : ℝ) • JB v - v) - JB v

/-- One ADMM step from `(z, y)` with the selections. -/
def admmStep (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (ρ : ℝ) (xsel : Y → X) (zsel : Y → Z)
    (s : X × Z × Y) : X × Z × Y :=
  let x' := xsel (s.2.2 + ρ • B s.2.1)
  let z' := zsel (s.2.2 + ρ • (A x' - c))
  (x', z', s.2.2 + ρ • (A x' + B z' - c))

/-- The ADMM iteration driven by the selections, started at `s₀`. -/
def admmIter (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (ρ : ℝ) (xsel : Y → X) (zsel : Y → Z)
    (s₀ : X × Z × Y) : ℕ → X × Z × Y
  | 0 => s₀
  | n + 1 => admmStep A B c ρ xsel zsel (admmIter A B c ρ xsel zsel s₀ n)

/-- The Douglas–Rachford sequence of an ADMM run: `v k = y k + ρ (A x (k+1) - c)`. -/
def drSeq (A : X →ₗ[ℝ] Y) (B : Z →ₗ[ℝ] Y) (c : Y) (ρ : ℝ) (xsel : Y → X) (zsel : Y → Z)
    (s₀ : X × Z × Y) (j : ℕ) : Y :=
  (admmIter A B c ρ xsel zsel s₀ j).2.2 + ρ • (A (admmIter A B c ρ xsel zsel s₀ (j + 1)).1 - c)

/-- The selection iteration is an ADMM run (the selection objectives differ from the augmented
Lagrangian by constants). -/
theorem admmIter_isRun {xsel : Y → X} {zsel : Y → Z} (hx : IsXSel f A c ρ xsel)
    (hz : IsZSel g B ρ zsel) (s₀ : X × Z × Y) :
    IsADMMRun f g A B c ρ (fun k => (admmIter A B c ρ xsel zsel s₀ k).1)
      (fun k => (admmIter A B c ρ xsel zsel s₀ k).2.1)
      (fun k => (admmIter A B c ρ xsel zsel s₀ k).2.2) := by
  refine ⟨fun k w => ?_, fun k w => ?_, fun k => rfl⟩
  · simp only [admmIter, admmStep]
    set zk := (admmIter A B c ρ xsel zsel s₀ k).2.1
    set yk := (admmIter A B c ρ xsel zsel s₀ k).2.2
    have key : ∀ u : X, augLag f g A B c ρ u zk yk = f u + inner ℝ (yk + ρ • B zk) (A u) +
        ρ / 2 * ‖A u - c‖ ^ 2 + (g zk + inner ℝ yk (B zk - c) - ρ * inner ℝ c (B zk) +
        ρ / 2 * ‖B zk‖ ^ 2) := by
      intro u
      have e : A u + B zk - c = (A u - c) + B zk := by abel
      simp only [augLag, e, norm_add_sq_real, inner_add_left, inner_add_right, inner_sub_right,
        inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (B zk) (A u)]
      ring
    rw [key, key]
    linarith [hx (yk + ρ • B zk) w]
  · simp only [admmIter, admmStep]
    set zk := (admmIter A B c ρ xsel zsel s₀ k).2.1
    set yk := (admmIter A B c ρ xsel zsel s₀ k).2.2
    set x' := xsel (yk + ρ • B zk)
    have key : ∀ u : Z, augLag f g A B c ρ x' u yk = g u + inner ℝ (yk + ρ • (A x' - c)) (B u) +
        ρ / 2 * ‖B u‖ ^ 2 + (f x' + inner ℝ yk (A x' - c) + ρ / 2 * ‖A x' - c‖ ^ 2) := by
      intro u
      have e : A x' + B u - c = B u + (A x' - c) := by abel
      simp only [augLag, e, norm_add_sq_real, inner_add_left, inner_add_right,
        inner_smul_left, RCLike.conj_to_real]
      rw [real_inner_comm (A x' - c) (B u)]
      ring
    rw [key, key]
    linarith [hz (yk + ρ • (A x' - c)) w]

/-- **ADMM = Douglas–Rachford on the dual (Gabay), exact algebra.** With
`v k = y k + ρ (A x (k+1) - c)`, the multipliers are `y (k+1) = resB (v k)`, the next `x`-input is
`2 resB (v k) - v k = y (k+1) + ρ B z (k+1)`, and `v (k+1) = drOp resA resB (v k)`. -/
theorem admm_dr_equivalence (xsel : Y → X) (zsel : Y → Z) (s₀ : X × Z × Y) (k : ℕ) :
    (admmIter A B c ρ xsel zsel s₀ (k + 1)).2.2 = resB B ρ zsel (drSeq A B c ρ xsel zsel s₀ k) ∧
    (2 : ℝ) • resB B ρ zsel (drSeq A B c ρ xsel zsel s₀ k) - drSeq A B c ρ xsel zsel s₀ k =
      (admmIter A B c ρ xsel zsel s₀ (k + 1)).2.2 +
        ρ • B (admmIter A B c ρ xsel zsel s₀ (k + 1)).2.1 ∧
    drSeq A B c ρ xsel zsel s₀ (k + 1) =
      drOp (resA A c ρ xsel) (resB B ρ zsel) (drSeq A B c ρ xsel zsel s₀ k) := by
  change let s := admmIter A B c ρ xsel zsel s₀
    let v : ℕ → Y := fun j => (s j).2.2 + ρ • (A (s (j + 1)).1 - c)
    (s (k + 1)).2.2 = resB B ρ zsel (v k) ∧
    (2 : ℝ) • resB B ρ zsel (v k) - v k = (s (k + 1)).2.2 + ρ • B (s (k + 1)).2.1 ∧
    v (k + 1) = drOp (resA A c ρ xsel) (resB B ρ zsel) (v k)
  intro s v
  have hy : (s (k + 1)).2.2 = resB B ρ zsel (v k) := by
    simp only [s, v, admmIter, admmStep, resB, smul_add, smul_sub]
    abel
  have h2 : (2 : ℝ) • resB B ρ zsel (v k) - v k = (s (k + 1)).2.2 + ρ • B (s (k + 1)).2.1 := by
    rw [← hy]
    have e1 : (s (k + 1)).2.2 = (s k).2.2 + ρ • (A (s (k + 1)).1 + B (s (k + 1)).2.1 - c) := by
      simp only [s, admmIter, admmStep]
    simp only [v]
    rw [e1, two_smul]
    simp only [smul_sub, smul_add]
    abel
  refine ⟨hy, h2, ?_⟩
  simp only [drOp]
  rw [h2, ← hy]
  have e2 : (s (k + 1 + 1)).1 = xsel ((s (k + 1)).2.2 + ρ • B (s (k + 1)).2.1) := by
    simp only [s, admmIter, admmStep]
  simp only [v, resA, e2]
  have e1 : (s (k + 1)).2.2 = (s k).2.2 + ρ • (A (s (k + 1)).1 + B (s (k + 1)).2.1 - c) := by
    simp only [s, admmIter, admmStep]
  rw [e1]
  simp only [smul_sub, smul_add]
  abel

/-- `resB` is firmly nonexpansive: `‖J u - J u'‖² ≤ ⟪J u - J u', u - u'⟫` (`g` convex). -/
theorem resB_firm {zsel : Y → Z} (hz : IsZSel g B ρ zsel) (hρ : 0 ≤ ρ)
    (hg : IsStrongConvex 0 g) (u u' : Y) :
    ‖resB B ρ zsel u - resB B ρ zsel u'‖ ^ 2 ≤
      inner ℝ (resB B ρ zsel u - resB B ρ zsel u') (u - u') := by
  have v1 := argmin_variational B g u (0 : Y) ρ 0 hg (zsel u)
    (fun w => by simpa using hz u w) (zsel u')
  have v2 := argmin_variational B g u' (0 : Y) ρ 0 hg (zsel u')
    (fun w => by simpa using hz u' w) (zsel u)
  simp only [add_zero, zero_div, zero_mul, map_sub] at v1 v2
  set b := B (zsel u)
  set b' := B (zsel u')
  set D := resB B ρ zsel u - resB B ρ zsel u'
  have hD : D = (u + ρ • b) - (u' + ρ • b') := rfl
  have key : 0 ≤ inner ℝ D (b' - b) := by
    have e2 : inner ℝ (u' + ρ • b') (b - b') = -inner ℝ (u' + ρ • b') (b' - b) := by
      rw [← inner_neg_right, neg_sub]
    rw [hD, inner_sub_left]
    linarith
  have e : u - u' = D - ρ • (b - b') := by rw [hD, smul_sub]; abel
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_right,
    show b - b' = -(b' - b) by abel, inner_neg_right]
  nlinarith [mul_nonneg hρ key]

/-- `resA` is firmly nonexpansive (`f` convex). -/
theorem resA_firm {xsel : Y → X} (hx : IsXSel f A c ρ xsel) (hρ : 0 ≤ ρ)
    (hf : IsStrongConvex 0 f) (v v' : Y) :
    ‖resA A c ρ xsel v - resA A c ρ xsel v'‖ ^ 2 ≤
      inner ℝ (resA A c ρ xsel v - resA A c ρ xsel v') (v - v') := by
  have v1 := argmin_variational A f v (-c) ρ 0 hf (xsel v)
    (fun w => by simpa [sub_eq_add_neg] using hx v w) (xsel v')
  have v2 := argmin_variational A f v' (-c) ρ 0 hf (xsel v')
    (fun w => by simpa [sub_eq_add_neg] using hx v' w) (xsel v)
  simp only [zero_div, zero_mul, map_sub] at v1 v2
  set b := A (xsel v) + -c
  set b' := A (xsel v') + -c
  have hb : A (xsel v') - A (xsel v) = b' - b := by simp only [b, b']; abel
  have hb' : A (xsel v) - A (xsel v') = b - b' := by simp only [b, b']; abel
  rw [hb] at v1
  rw [hb'] at v2
  set D := resA A c ρ xsel v - resA A c ρ xsel v'
  have hD : D = (v + ρ • b) - (v' + ρ • b') := by
    simp only [D, resA, b, b', sub_eq_add_neg]
  have key : 0 ≤ inner ℝ D (b' - b) := by
    have e2 : inner ℝ (v' + ρ • b') (b - b') = -inner ℝ (v' + ρ • b') (b' - b) := by
      rw [← inner_neg_right, neg_sub]
    rw [hD, inner_sub_left]
    linarith
  have e : v - v' = D - ρ • (b - b') := by rw [hD, smul_sub]; abel
  rw [e, inner_sub_right, real_inner_self_eq_norm_sq, inner_smul_right,
    show b - b' = -(b' - b) by abel, inner_neg_right]
  nlinarith [mul_nonneg hρ key]

/-- Firm nonexpansiveness `‖J u - J u'‖² ≤ ⟪J u - J u', u - u'⟫`. -/
def IsFirm (J : Y → Y) : Prop := ∀ u u', ‖J u - J u'‖ ^ 2 ≤ inner ℝ (J u - J u') (u - u')

/-- Reflection `R_J u = 2 J u - u`. -/
def refl (J : Y → Y) (u : Y) : Y := (2 : ℝ) • J u - u

/-- A firmly nonexpansive map is nonexpansive. -/
theorem IsFirm.nonexp {J : Y → Y} (hJ : IsFirm J) (u u' : Y) : ‖J u - J u'‖ ≤ ‖u - u'‖ := by
  have h1 := hJ u u'
  have h2 := real_inner_le_norm (J u - J u') (u - u')
  by_cases h0 : ‖J u - J u'‖ = 0
  · rw [h0]; exact norm_nonneg _
  have hp : 0 < ‖J u - J u'‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
  nlinarith

/-- The reflection of a firmly nonexpansive map is nonexpansive (squared form). -/
theorem IsFirm.refl_sq {J : Y → Y} (hJ : IsFirm J) (u u' : Y) :
    ‖refl J u - refl J u'‖ ^ 2 ≤ ‖u - u'‖ ^ 2 := by
  have h1 := hJ u u'
  have e : refl J u - refl J u' = (2 : ℝ) • (J u - J u') - (u - u') := by
    simp only [refl, smul_sub]; abel
  rw [e, norm_sub_sq_real, norm_smul, inner_smul_left, RCLike.conj_to_real, mul_pow,
    Real.norm_eq_abs]
  norm_num
  linarith

/-- The reflection of a firmly nonexpansive map is nonexpansive. -/
theorem IsFirm.refl_nonexp {J : Y → Y} (hJ : IsFirm J) (u u' : Y) :
    ‖refl J u - refl J u'‖ ≤ ‖u - u'‖ :=
  (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (hJ.refl_sq u u')

/-- `drOp J_A J_B = ½ (id + R_A ∘ R_B)` (averaged form). -/
theorem drOp_eq_half (JA JB : Y → Y) (v : Y) :
    drOp JA JB v = (1 / 2 : ℝ) • (v + refl JA (refl JB v)) := by
  simp only [drOp, refl, smul_add, smul_sub, smul_smul]
  norm_num
  rw [two_smul]
  module

/-- **The Douglas–Rachford operator is firmly nonexpansive.** -/
theorem drOp_firm {JA JB : Y → Y} (hA : IsFirm JA) (hB : IsFirm JB) : IsFirm (drOp JA JB) := by
  intro v v'
  set d := v - v'
  set E := refl JA (refl JB v) - refl JA (refl JB v')
  have hE : ‖E‖ ^ 2 ≤ ‖d‖ ^ 2 :=
    (hA.refl_sq _ _).trans ((pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero).mpr (hB.refl_nonexp v v'))
  have e : drOp JA JB v - drOp JA JB v' = (1 / 2 : ℝ) • (d + E) := by
    rw [drOp_eq_half, drOp_eq_half, ← smul_sub]; congr 1; simp only [d, E]; abel
  rw [e, norm_smul, mul_pow, inner_smul_left, RCLike.conj_to_real, norm_add_sq_real,
    inner_add_left, real_inner_self_eq_norm_sq, real_inner_comm E d, Real.norm_eq_abs]
  norm_num
  nlinarith

/-- The DR increments of the ADMM dual sequence `v k = y k + ρ (A x (k+1) - c)` are
nonincreasing (`f`, `g` convex). -/
theorem admm_dr_step_antitone {xsel : Y → X} {zsel : Y → Z} (hx : IsXSel f A c ρ xsel)
    (hz : IsZSel g B ρ zsel) (hρ : 0 ≤ ρ) (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g)
    (s₀ : X × Z × Y) (k : ℕ) :
    ‖drSeq A B c ρ xsel zsel s₀ (k + 2) - drSeq A B c ρ xsel zsel s₀ (k + 1)‖ ≤
      ‖drSeq A B c ρ xsel zsel s₀ (k + 1) - drSeq A B c ρ xsel zsel s₀ k‖ := by
  have hT := drOp_firm (fun u u' => resA_firm hx hρ hf u u') (fun u u' => resB_firm hz hρ hg u u')
  have e1 := (admm_dr_equivalence (A := A) (B := B) (c := c) (ρ := ρ) xsel zsel s₀ k).2.2
  have e2 := (admm_dr_equivalence (A := A) (B := B) (c := c) (ρ := ρ) xsel zsel s₀ (k + 1)).2.2
  calc ‖drSeq A B c ρ xsel zsel s₀ (k + 2) - drSeq A B c ρ xsel zsel s₀ (k + 1)‖
      = ‖drOp (resA A c ρ xsel) (resB B ρ zsel) (drSeq A B c ρ xsel zsel s₀ (k + 1)) -
          drOp (resA A c ρ xsel) (resB B ρ zsel) (drSeq A B c ρ xsel zsel s₀ k)‖ := by
        rw [show k + 2 = k + 1 + 1 by ring, e2, ← e1]
    _ ≤ ‖drSeq A B c ρ xsel zsel s₀ (k + 1) - drSeq A B c ρ xsel zsel s₀ k‖ := hT.nonexp _ _

/-! ## Section 4. Linear rate (one clean case) -/

/-- If the reflection of `J_B` is a `q`-contraction and `J_A` is firmly nonexpansive, then the DR
operator is a `(1 + q)/2`-contraction. -/
theorem drOp_contraction {JA JB : Y → Y} (hA : IsFirm JA) (q : ℝ)
    (hRB : ∀ u u', ‖refl JB u - refl JB u'‖ ≤ q * ‖u - u'‖) (v v' : Y) :
    ‖drOp JA JB v - drOp JA JB v'‖ ≤ (1 + q) / 2 * ‖v - v'‖ := by
  have e : drOp JA JB v - drOp JA JB v' =
      (1 / 2 : ℝ) • ((v - v') + (refl JA (refl JB v) - refl JA (refl JB v'))) := by
    rw [drOp_eq_half, drOp_eq_half, ← smul_sub]; congr 1; abel
  rw [e, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := norm_add_le (v - v') (refl JA (refl JB v) - refl JA (refl JB v'))
  have h2 := (hA.refl_nonexp (refl JB v) (refl JB v')).trans (hRB v v')
  nlinarith

/-- Q-linear convergence of a DR orbit to a fixed point. -/
theorem dr_orbit_linear {JA JB : Y → Y} (hA : IsFirm JA) (q : ℝ)
    (hRB : ∀ u u', ‖refl JB u - refl JB u'‖ ≤ q * ‖u - u'‖) (hq : 0 ≤ q) (v : ℕ → Y)
    (hv : ∀ k, v (k + 1) = drOp JA JB (v k)) (vs : Y) (hfix : drOp JA JB vs = vs) (k : ℕ) :
    ‖v k - vs‖ ≤ ((1 + q) / 2) ^ k * ‖v 0 - vs‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hq2 : 0 ≤ (1 + q) / 2 := by linarith
    rw [pow_succ]
    calc ‖v (k + 1) - vs‖ = ‖drOp JA JB (v k) - drOp JA JB vs‖ := by rw [hv k, hfix]
      _ ≤ (1 + q) / 2 * ‖v k - vs‖ := drOp_contraction hA q hRB (v k) vs
      _ ≤ (1 + q) / 2 * (((1 + q) / 2) ^ k * ‖v 0 - vs‖) := mul_le_mul_of_nonneg_left ih hq2
      _ = _ := by ring

/-- **Linear rate of the ADMM multipliers.** If the reflection of `resB` is a `q`-contraction and
`vs` is a fixed point of the DR operator, then `‖y (k+1) - resB vs‖ ≤ ((1+q)/2)^k ‖v 0 - vs‖`. -/
theorem admm_dual_linear_rate {xsel : Y → X} {zsel : Y → Z} (hx : IsXSel f A c ρ xsel)
    (hz : IsZSel g B ρ zsel) (hρ : 0 ≤ ρ) (hf : IsStrongConvex 0 f) (hg : IsStrongConvex 0 g)
    (q : ℝ) (hq : 0 ≤ q)
    (hRB : ∀ u u', ‖refl (resB B ρ zsel) u - refl (resB B ρ zsel) u'‖ ≤ q * ‖u - u'‖)
    (s₀ : X × Z × Y) (vs : Y) (hfix : drOp (resA A c ρ xsel) (resB B ρ zsel) vs = vs) (k : ℕ) :
    ‖(admmIter A B c ρ xsel zsel s₀ (k + 1)).2.2 - resB B ρ zsel vs‖ ≤
      ((1 + q) / 2) ^ k * ‖drSeq A B c ρ xsel zsel s₀ 0 - vs‖ := by
  change let s := admmIter A B c ρ xsel zsel s₀
    let v : ℕ → Y := fun j => (s j).2.2 + ρ • (A (s (j + 1)).1 - c)
    ‖(s (k + 1)).2.2 - resB B ρ zsel vs‖ ≤ ((1 + q) / 2) ^ k * ‖v 0 - vs‖
  intro s v
  have hA : IsFirm (resA A c ρ xsel) := fun u u' => resA_firm hx hρ hf u u'
  have hB : IsFirm (resB B ρ zsel) := fun u u' => resB_firm hz hρ hg u u'
  have hv : ∀ j, v (j + 1) = drOp (resA A c ρ xsel) (resB B ρ zsel) (v j) := fun j =>
    (admm_dr_equivalence (A := A) (B := B) (c := c) (ρ := ρ) xsel zsel s₀ j).2.2
  have hy := (admm_dr_equivalence (A := A) (B := B) (c := c) (ρ := ρ) xsel zsel s₀ k).1
  change (s (k + 1)).2.2 = resB B ρ zsel (v k) at hy
  rw [hy]
  exact (hB.nonexp _ _).trans (dr_orbit_linear hA q hRB hq v hv vs hfix k)

/-- **Deng–Yin-type contraction (splitting form `B = -id`).** If `g` is `μ`-strongly convex and
its subgradients are unique and given by an `Lg`-Lipschitz map `G`, then the reflection of `resB`
satisfies `‖R u - R u'‖² ≤ (1 - 4ρμ/(Lg + ρ)²) ‖u - u'‖²`. -/
theorem reflB_contraction_consensus {g : Y → ℝ} {zsel : Y → Y}
    (hz : IsZSel g (-LinearMap.id) ρ zsel) (μ Lg : ℝ) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hL : 0 ≤ Lg)
    (hgs : IsStrongConvex μ g) (G : Y → Y)
    (hsub : ∀ z s, (∀ w, g z + inner ℝ s (w - z) ≤ g w) → s = G z)
    (hLip : ∀ a b, ‖G a - G b‖ ≤ Lg * ‖a - b‖) (u u' : Y) :
    ‖refl (resB (-LinearMap.id) ρ zsel) u - refl (resB (-LinearMap.id) ρ zsel) u'‖ ^ 2 ≤
      (1 - 4 * ρ * μ / (Lg + ρ) ^ 2) * ‖u - u'‖ ^ 2 := by
  set J := resB (-LinearMap.id) ρ zsel
  have hJ : ∀ w, J w = w - ρ • zsel w := fun w => by
    simp only [J, resB, LinearMap.neg_apply, LinearMap.id_apply, smul_neg, sub_eq_add_neg]
  have var : ∀ w w', μ / 2 * ‖w' - zsel w‖ ^ 2 ≤ g w' - g (zsel w) - inner ℝ (J w) (w' - zsel w) :=
    fun w w' => by
    have := argmin_variational (-LinearMap.id) g w (0 : Y) ρ μ hgs (zsel w)
      (fun w'' => by simpa using hz w w'') w'
    simp only [add_zero, LinearMap.neg_apply, LinearMap.id_apply, inner_neg_right] at this
    rw [hJ]
    have e : w + ρ • -zsel w = w - ρ • zsel w := by rw [smul_neg, sub_eq_add_neg]
    rw [e] at this
    linarith
  have hG : ∀ w, J w = G (zsel w) := fun w => hsub _ _ (fun w' => by
    have := var w w'
    have : 0 ≤ μ / 2 * ‖w' - zsel w‖ ^ 2 := by positivity
    linarith)
  set m := zsel u - zsel u'
  set D := J u - J u'
  have hmon : μ * ‖m‖ ^ 2 ≤ inner ℝ D m := by
    have v1 := var u (zsel u')
    have v2 := var u' (zsel u)
    have n1 : ‖zsel u' - zsel u‖ = ‖m‖ := by rw [norm_sub_rev]
    have i1 : inner ℝ (J u) (zsel u' - zsel u) = -inner ℝ (J u) m := by
      rw [← inner_neg_right, neg_sub]
    rw [n1, i1] at v1
    simp only [D, inner_sub_left]
    nlinarith
  have hd : u - u' = D + ρ • m := by
    simp only [D, m, hJ, smul_sub]; abel
  have hR : refl J u - refl J u' = D - ρ • m := by
    simp only [refl, hJ, D, m, smul_sub]; module
  have hDn : ‖D‖ ≤ Lg * ‖m‖ := by simp only [D, hG]; exact hLip _ _
  have hdn : ‖u - u'‖ ≤ (Lg + ρ) * ‖m‖ := by
    rw [hd]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ]
    nlinarith
  have hd2 : ‖u - u'‖ ^ 2 ≤ (Lg + ρ) ^ 2 * ‖m‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hdn 2
  have hpos : 0 < (Lg + ρ) ^ 2 := by positivity
  have hRn : ‖refl J u - refl J u'‖ ^ 2 = ‖u - u'‖ ^ 2 - 4 * ρ * inner ℝ D m := by
    rw [hR, hd, norm_sub_sq_real, norm_add_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρ]
    ring
  have key : 4 * ρ * μ * ‖u - u'‖ ^ 2 / (Lg + ρ) ^ 2 ≤ 4 * ρ * μ * ‖m‖ ^ 2 := by
    rw [div_le_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 4 * ρ * μ)
    nlinarith
  have eX : (1 - 4 * ρ * μ / (Lg + ρ) ^ 2) * ‖u - u'‖ ^ 2 =
      ‖u - u'‖ ^ 2 - 4 * ρ * μ * ‖u - u'‖ ^ 2 / (Lg + ρ) ^ 2 := by ring
  rw [hRn, eX]
  nlinarith [mul_le_mul_of_nonneg_left hmon (by positivity : (0 : ℝ) ≤ 4 * ρ)]

/-- For a differentiable `g`, any subgradient at `z` equals the gradient. -/
theorem subgradient_eq_of_hasGradientAt [CompleteSpace Y] {g : Y → ℝ} {z G0 s : Y}
    (hgrad : HasGradientAt g G0 z) (hs : ∀ w, g z + inner ℝ s (w - z) ≤ g w) : s = G0 := by
  have h1 := hgrad.hasFDerivAt
  have h2 : HasFDerivAt (fun w => inner ℝ s w) (innerSL ℝ s) z := (innerSL ℝ s).hasFDerivAt
  have hmin : IsLocalMin (fun w => g w - inner ℝ s w) z :=
    Filter.Eventually.of_forall (fun w => by
      have := hs w
      rw [inner_sub_right] at this
      simp only
      linarith)
  have h0 := hmin.hasFDerivAt_eq_zero (h1.sub h2)
  have h4 := congrArg (fun L => L (G0 - s)) h0
  simp only [sub_apply, InnerProductSpace.toDual_apply_apply, coe_innerSL_apply,
    zero_apply] at h4
  rw [← inner_sub_left, real_inner_self_eq_norm_sq] at h4
  have : G0 - s = 0 := by
    rw [← norm_eq_zero]; exact pow_eq_zero_iff (two_ne_zero) |>.mp h4
  exact (sub_eq_zero.mp this).symm

/-! ## Section 5. Composite regularized tomography instance -/

/-- `‖u + t (v - u)‖² = (1 - t)‖u‖² + t‖v‖² - t(1 - t)‖v - u‖²`. -/
theorem sqnorm_segment (u v : Y) (t : ℝ) :
    ‖u + t • (v - u)‖ ^ 2 = (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * ‖v - u‖ ^ 2 := by
  have hv : v = u + (v - u) := by abel
  have h2 : ‖v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u (v - u) + ‖v - u‖ ^ 2 := by
    conv_lhs => rw [hv]
    rw [norm_add_sq_real]
  rw [norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, h2]
  ring

/-- Data-fidelity term `½ ‖K x - d‖²` of the tomography problem. -/
def tomoFidelity (K : X →ₗ[ℝ] Y) (dat : Y) (x : X) : ℝ := 1 / 2 * ‖K x - dat‖ ^ 2

/-- The fidelity `½ ‖K x - d‖²` is convex. -/
theorem tomoFidelity_convex (K : X →ₗ[ℝ] Y) (dat : Y) : IsStrongConvex 0 (tomoFidelity K dat) := by
  intro a b t ht0 ht1
  have e : K (a + t • (b - a)) - dat = (K a - dat) + t • ((K b - dat) - (K a - dat)) := by
    simp only [map_add, map_smul, map_sub]; abel_nf
  simp only [tomoFidelity, e, sqnorm_segment]
  have : 0 ≤ t * (1 - t) * ‖K b - dat - (K a - dat)‖ ^ 2 :=
    mul_nonneg (mul_nonneg ht0 (by linarith)) (sq_nonneg _)
  nlinarith

/-- **ADMM for composite regularized tomography, ergodic O(1/N).** Splitting
`minimize ½‖K x - d‖² + g z s.t. x - z = 0`: for every `xs` and multiplier `yy`,
`½‖K x̄ - d‖² + g z̄ - ½‖K xs - d‖² - g xs + ⟪yy, x̄ - z̄⟫ ≤`
`(ρ/2‖z₀ - xs‖² + ‖yy - y₀‖²/(2ρ))/N`. -/
theorem tomo_admm_ergodic_gap (K : X →ₗ[ℝ] X) (dat : X) {g : X → ℝ} (hg : IsStrongConvex 0 g)
    {x z y : ℕ → X}
    (hrun : IsADMMRun (tomoFidelity K dat) g LinearMap.id (-LinearMap.id) 0 ρ x z y)
    (hρ : 0 < ρ) (xs yy : X) (N : ℕ) (hN : 0 < N) :
    tomoFidelity K dat (ergAvg x N) + g (ergAvg z N) - tomoFidelity K dat xs - g xs +
        inner ℝ yy (ergAvg x N - ergAvg z N) ≤
      (ρ / 2 * ‖z 0 - xs‖ ^ 2 + ‖yy - y 0‖ ^ 2 / (2 * ρ)) / N := by
  have := admm_ergodic_gap hrun hρ (tomoFidelity_convex K dat) hg xs xs (by simp) yy N hN
  rw [norm_sub_rev (z 0) xs]
  simpa [resid, sub_eq_add_neg, norm_neg, map_neg] using this

/-- Tikhonov regularizer `λ/2 ‖z‖²`. -/
def tikhonov (lam : ℝ) (z : Y) : ℝ := lam / 2 * ‖z‖ ^ 2

/-- The Tikhonov regularizer is `λ`-strongly convex (with equality). -/
theorem tikhonov_strongConvex (lam : ℝ) : IsStrongConvex lam (tikhonov lam : Y → ℝ) := by
  intro a b t _ _
  simp only [tikhonov, sqnorm_segment]
  ring_nf
  rfl

/-- The only subgradient of `λ/2 ‖·‖²` at `z` is `λ z`. -/
theorem tikhonov_subgradient_unique (lam : ℝ) (z s : Y)
    (hs : ∀ w, tikhonov lam z + inner ℝ s (w - z) ≤ tikhonov lam w) : s = lam • z := by
  set h := s - lam • z
  have key : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ -‖h‖ ^ 2 + t * (lam / 2 * ‖h‖ ^ 2) := by
    intro t ht _
    have := hs (z + t • h)
    simp only [tikhonov, add_sub_cancel_left, inner_smul_right, norm_add_sq_real, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs] at this
    have hi : inner ℝ s h = inner ℝ h h + lam * inner ℝ z h := by
      simp only [h, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; ring
    rw [hi, real_inner_self_eq_norm_sq] at this
    have h3 : 0 ≤ t * (-‖h‖ ^ 2 + t * (lam / 2 * ‖h‖ ^ 2)) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left ht).mp h3
  have := nonneg_of_forall_small _ _ key
  have h0 : h = 0 := by
    rw [← norm_eq_zero]; nlinarith [sq_nonneg ‖h‖, norm_nonneg h]
  exact sub_eq_zero.mp h0

/-- **Tikhonov contraction factor.** For `g = λ/2 ‖·‖²` in splitting form, the reflection of
`resB` satisfies `‖R u - R u'‖² ≤ ((λ - ρ)/(λ + ρ))² ‖u - u'‖²`. -/
theorem tikhonov_reflB_sq_le {zsel : Y → Y} (lam : ℝ) (hlam : 0 < lam) (hρ : 0 < ρ)
    (hz : IsZSel (tikhonov lam) (-LinearMap.id) ρ zsel) (u u' : Y) :
    ‖refl (resB (-LinearMap.id) ρ zsel) u - refl (resB (-LinearMap.id) ρ zsel) u'‖ ^ 2 ≤
      ((lam - ρ) / (lam + ρ)) ^ 2 * ‖u - u'‖ ^ 2 := by
  have h := reflB_contraction_consensus hz lam lam hρ hlam.le hlam.le (tikhonov_strongConvex lam)
    (fun z => lam • z) (fun z s hs => tikhonov_subgradient_unique lam z s hs)
    (fun a b => by rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hlam]) u u'
  have e : 1 - 4 * ρ * lam / (lam + ρ) ^ 2 = ((lam - ρ) / (lam + ρ)) ^ 2 := by
    have : lam + ρ ≠ 0 := by positivity
    field_simp
    ring
  rwa [e] at h

/-- **Linear rate for Tikhonov-regularized tomography ADMM.** With `q = |λ - ρ|/(λ + ρ)`, the
multipliers satisfy `‖y (k+1) - resB vs‖ ≤ ((1 + q)/2)^k ‖v 0 - vs‖` for any DR fixed point
`vs`. At `ρ = λ` the factor is `1/2`. -/
theorem tikhonov_admm_linear_rate (K : X →ₗ[ℝ] X) (dat : X) (lam : ℝ) (hlam : 0 < lam)
    (hρ : 0 < ρ) {xsel : X → X} {zsel : X → X}
    (hx : IsXSel (tomoFidelity K dat) LinearMap.id 0 ρ xsel)
    (hz : IsZSel (tikhonov lam) (-LinearMap.id) ρ zsel) (s₀ : X × X × X) (vs : X)
    (hfix : drOp (resA LinearMap.id 0 ρ xsel) (resB (-LinearMap.id) ρ zsel) vs = vs) (k : ℕ) :
    ‖(admmIter LinearMap.id (-LinearMap.id) 0 ρ xsel zsel s₀ (k + 1)).2.2 -
        resB (-LinearMap.id) ρ zsel vs‖ ≤
      ((1 + |lam - ρ| / (lam + ρ)) / 2) ^ k *
        ‖drSeq LinearMap.id (-LinearMap.id) 0 ρ xsel zsel s₀ 0 - vs‖ := by
  have hpos : 0 < lam + ρ := by positivity
  have hRB : ∀ u u', ‖refl (resB (-LinearMap.id) ρ zsel) u -
      refl (resB (-LinearMap.id) ρ zsel) u'‖ ≤ |lam - ρ| / (lam + ρ) * ‖u - u'‖ := by
    intro u u'
    have h := tikhonov_reflB_sq_le lam hlam hρ hz u u'
    have hq : ((lam - ρ) / (lam + ρ)) ^ 2 = (|lam - ρ| / (lam + ρ)) ^ 2 := by
      rw [div_pow, div_pow, sq_abs]
    rw [hq, ← mul_pow] at h
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h
  exact admm_dual_linear_rate hx hz hρ.le (tomoFidelity_convex K dat)
    (isStrongConvex_zero_of_strong (tikhonov_strongConvex lam) hlam.le)
    _ (by positivity) hRB s₀ vs hfix k

end MathlibExt.Analysis.Scattering.ADMMCompositeRegularizedTomographyND
