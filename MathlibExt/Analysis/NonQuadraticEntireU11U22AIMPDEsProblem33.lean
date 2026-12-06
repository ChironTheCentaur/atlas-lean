/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Refutation of AimPL Nonlinear PDEs Problem 1.45 (`u₁₁ u₂₂ = 1` without growth condition)

Proves `entireSolutionsQuadratic_refuted` using the explicit smooth non-quadratic entire solution
`u(x, y) = F(x + y) + x³ / 6 + x² y / 2 - x y² / 2 - y³ / 6`, where
`F(t) = ((t² + 1) √(t² + 1)) / 6 + (t log(t + √(t² + 1)) - √(t² + 1)) / 2` satisfies
`F''(t) = √(t² + 1)`. Then `u₁₁(x, y) = √((x + y)² + 1) + (x + y) > 0` and
`u₂₂(x, y) = √((x + y)² + 1) - (x + y)`, so `u₁₁ u₂₂ = 1`, while
`u₁₁(0, 0) = 1 ≠ √2 + 1 = u₁₁(1, 0)`, so `u` is not a quadratic polynomial.
-/

@[expose] public section

namespace MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted

open scoped ContDiff

/-- The pure second derivative `u₁₁(x) = ∂²u/∂x₁²` of `u : ℝ × ℝ → ℝ` at `x`: the second
derivative of the horizontal slice `t ↦ u (t, x₂)` at `x₁`. -/
noncomputable def d11 (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t => u (t, x.2)) x.1

/-- The pure second derivative `u₂₂(x) = ∂²u/∂x₂²` of `u : ℝ × ℝ → ℝ` at `x`: the second
derivative of the vertical slice `t ↦ u (x₁, t)` at `x₂`. -/
noncomputable def d22 (u : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun t => u (x.1, t)) x.2

/-- `u` is a quadratic polynomial in the coordinates `(x₁, x₂)`. -/
def IsQuadraticPolynomial (u : ℝ × ℝ → ℝ) : Prop :=
  ∃ a b c d e f : ℝ, ∀ x : ℝ × ℝ,
    u x = a * x.1 ^ 2 + b * x.1 * x.2 + c * x.2 ^ 2 + d * x.1 + e * x.2 + f

/-- AimPL Problem 1.45 with the growth condition removed: every smooth entire solution
`u : ℝ² → ℝ` of `u₁₁ u₂₂ = 1` that is convex along horizontal lines (`u₁₁ > 0`, the elliptic
branch) is a quadratic polynomial. -/
def entireSolutionsQuadratic : Prop :=
  ∀ u : ℝ × ℝ → ℝ, ContDiff ℝ ∞ u → (∀ x, 0 < d11 u x) → (∀ x, d11 u x * d22 u x = 1) →
    IsQuadraticPolynomial u

private noncomputable def rad (t : ℝ) : ℝ := √(t ^ 2 + 1)

private theorem rad_pos (t : ℝ) : 0 < rad t := Real.sqrt_pos.mpr (by positivity)

private theorem rad_sq (t : ℝ) : rad t ^ 2 = t ^ 2 + 1 := Real.sq_sqrt (by positivity)

private theorem add_rad_pos (t : ℝ) : 0 < t + rad t := by
  nlinarith [rad_sq t, rad_pos t]

private noncomputable def F (t : ℝ) : ℝ :=
  ((t ^ 2 + 1) * rad t) / 6 + (t * Real.log (t + rad t) - rad t) / 2

private noncomputable def F' (t : ℝ) : ℝ :=
  (t * rad t + Real.log (t + rad t)) / 2

private noncomputable def counterU (p : ℝ × ℝ) : ℝ :=
  F (p.1 + p.2) + p.1 ^ 3 / 6 + p.1 ^ 2 * p.2 / 2 - p.1 * p.2 ^ 2 / 2 - p.2 ^ 3 / 6

private theorem hasDerivAt_rad (t : ℝ) : HasDerivAt rad (t / rad t) t := by
  have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  have h2 := h1.sqrt (by positivity : t ^ 2 + 1 ≠ 0)
  have heq : 2 * t / (2 * √(t ^ 2 + 1)) = t / rad t := by
    have hpos := ne_of_gt (rad_pos t)
    dsimp only [rad] at hpos ⊢
    field_simp
  rwa [heq] at h2

private theorem hasDerivAt_log_add_rad (t : ℝ) :
    HasDerivAt (fun x => Real.log (x + rad x)) (1 / rad t) t := by
  have h1 : HasDerivAt (fun x => x + rad x) (1 + t / rad t) t :=
    (hasDerivAt_id t).add (hasDerivAt_rad t)
  have h2 := h1.log (ne_of_gt (add_rad_pos t))
  have heq : (1 + t / rad t) / (t + rad t) = 1 / rad t := by
    have hs := ne_of_gt (rad_pos t)
    have ha := ne_of_gt (add_rad_pos t)
    field_simp
    ring
  rwa [heq] at h2

private theorem hasDerivAt_F (t : ℝ) : HasDerivAt F (F' t) t := by
  have hsq : HasDerivAt (fun x : ℝ => x ^ 2 + 1) (2 * t) t := by
    simpa using (hasDerivAt_pow 2 t).add_const (1 : ℝ)
  have ha : HasDerivAt (fun x => ((x ^ 2 + 1) * rad x) / 6)
      (((2 * t) * rad t + (t ^ 2 + 1) * (t / rad t)) / 6) t :=
    (hsq.mul (hasDerivAt_rad t)).div_const 6
  have hb : HasDerivAt (fun x => (x * Real.log (x + rad x) - rad x) / 2)
      ((1 * Real.log (t + rad t) + t * (1 / rad t) - t / rad t) / 2) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_log_add_rad t)).sub (hasDerivAt_rad t)).div_const 2
  have hsum := ha.add hb
  have heq : ((2 * t) * rad t + (t ^ 2 + 1) * (t / rad t)) / 6 +
      (1 * Real.log (t + rad t) + t * (1 / rad t) - t / rad t) / 2 = F' t := by
    have hs := ne_of_gt (rad_pos t)
    have hr := rad_sq t
    dsimp only [F']
    field_simp
    linear_combination -2 * t * hr
  rwa [heq] at hsum

private theorem hasDerivAt_F' (t : ℝ) : HasDerivAt F' (rad t) t := by
  have h1 : HasDerivAt F' (((1 * rad t + t * (t / rad t)) + 1 / rad t) / 2) t :=
    (((hasDerivAt_id t).mul (hasDerivAt_rad t)).add (hasDerivAt_log_add_rad t)).div_const 2
  have heq : ((1 * rad t + t * (t / rad t)) + 1 / rad t) / 2 = rad t := by
    have hs := ne_of_gt (rad_pos t)
    have hr := rad_sq t
    field_simp
    linear_combination -hr
  rwa [heq] at h1

private theorem contDiff_counterU : ContDiff ℝ ∞ counterU := by
  have hrad : ContDiff ℝ ∞ rad :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt fun t => by positivity
  have hlog : ContDiff ℝ ∞ (fun t => Real.log (t + rad t)) :=
    (contDiff_id.add hrad).log fun t => ne_of_gt (add_rad_pos t)
  have hF : ContDiff ℝ ∞ F :=
    ((((contDiff_id.pow 2).add contDiff_const).mul hrad).div_const 6).add
      (((contDiff_id.mul hlog).sub hrad).div_const 2)
  exact ((((hF.comp (contDiff_fst.add contDiff_snd)).add
    ((contDiff_fst.pow 3).div_const 6)).add
    (((contDiff_fst.pow 2).mul contDiff_snd).div_const 2)).sub
    ((contDiff_fst.mul (contDiff_snd.pow 2)).div_const 2)).sub
    ((contDiff_snd.pow 3).div_const 6)

private theorem d11_counterU (p : ℝ × ℝ) : d11 counterU p = rad (p.1 + p.2) + (p.1 + p.2) := by
  unfold d11
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd1 : deriv (fun t => counterU (t, p.2)) =
      fun t => F' (t + p.2) + t ^ 2 / 2 + t * p.2 - p.2 ^ 2 / 2 := by
    funext t
    have hF : HasDerivAt (fun x => F (x + p.2)) (F' (t + p.2)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_F (t + p.2)).comp t ((hasDerivAt_id t).add_const p.2)
    have h1 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    have h2 := ((hasDerivAt_pow 2 t).mul_const p.2).div_const (2 : ℝ)
    have h3 := ((hasDerivAt_id t).mul_const (p.2 ^ 2)).div_const (2 : ℝ)
    have h4 := hasDerivAt_const t (p.2 ^ 3 / 6)
    have hall := (((hF.add h1).add h2).sub h3).sub h4
    have heq : F' (t + p.2) + (3 : ℕ) * t ^ (3 - 1) / 6 + (2 : ℕ) * t ^ (2 - 1) * p.2 / 2 -
        1 * p.2 ^ 2 / 2 - 0 = F' (t + p.2) + t ^ 2 / 2 + t * p.2 - p.2 ^ 2 / 2 := by
      push_cast; ring
    rw [heq] at hall
    exact hall.deriv
  rw [hd1]
  have hF' : HasDerivAt (fun x => F' (x + p.2)) (rad (p.1 + p.2)) p.1 := by
    simpa [Function.comp_def] using
      (hasDerivAt_F' (p.1 + p.2)).comp p.1 ((hasDerivAt_id p.1).add_const p.2)
  have h1 := (hasDerivAt_pow 2 p.1).div_const (2 : ℝ)
  have h2 := (hasDerivAt_id p.1).mul_const p.2
  have h3 := hasDerivAt_const p.1 (p.2 ^ 2 / 2)
  have hall := ((hF'.add h1).add h2).sub h3
  have heq : rad (p.1 + p.2) + (2 : ℕ) * p.1 ^ (2 - 1) / 2 + 1 * p.2 - 0 =
      rad (p.1 + p.2) + (p.1 + p.2) := by
    push_cast; ring
  rw [heq] at hall
  exact hall.deriv

private theorem d22_counterU (p : ℝ × ℝ) : d22 counterU p = rad (p.1 + p.2) - (p.1 + p.2) := by
  unfold d22
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd1 : deriv (fun t => counterU (p.1, t)) =
      fun t => F' (p.1 + t) + p.1 ^ 2 / 2 - p.1 * t - t ^ 2 / 2 := by
    funext t
    have hF : HasDerivAt (fun y => F (p.1 + y)) (F' (p.1 + t)) t := by
      simpa [Function.comp_def] using
        (hasDerivAt_F (p.1 + t)).comp t ((hasDerivAt_id t).const_add p.1)
    have h1 := hasDerivAt_const t (p.1 ^ 3 / 6)
    have h2 := ((hasDerivAt_id t).const_mul (p.1 ^ 2)).div_const (2 : ℝ)
    have h3 := ((hasDerivAt_pow 2 t).const_mul p.1).div_const (2 : ℝ)
    have h4 := (hasDerivAt_pow 3 t).div_const (6 : ℝ)
    have hall := (((hF.add h1).add h2).sub h3).sub h4
    have heq : F' (p.1 + t) + 0 + p.1 ^ 2 * 1 / 2 - p.1 * ((2 : ℕ) * t ^ (2 - 1)) / 2 -
        (3 : ℕ) * t ^ (3 - 1) / 6 = F' (p.1 + t) + p.1 ^ 2 / 2 - p.1 * t - t ^ 2 / 2 := by
      push_cast; ring
    rw [heq] at hall
    exact hall.deriv
  rw [hd1]
  have hF' : HasDerivAt (fun y => F' (p.1 + y)) (rad (p.1 + p.2)) p.2 := by
    simpa [Function.comp_def] using
      (hasDerivAt_F' (p.1 + p.2)).comp p.2 ((hasDerivAt_id p.2).const_add p.1)
  have h1 := hasDerivAt_const p.2 (p.1 ^ 2 / 2)
  have h2 := (hasDerivAt_id p.2).const_mul p.1
  have h3 := (hasDerivAt_pow 2 p.2).div_const (2 : ℝ)
  have hall := ((hF'.add h1).sub h2).sub h3
  have heq : rad (p.1 + p.2) + 0 - p.1 * 1 - (2 : ℕ) * p.2 ^ (2 - 1) / 2 =
      rad (p.1 + p.2) - (p.1 + p.2) := by
    push_cast; ring
  rw [heq] at hall
  exact hall.deriv

private theorem d11_quad_slice (a d f x : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => a * t ^ 2 + d * t + f) x = 2 * a := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd1 : deriv (fun t : ℝ => a * t ^ 2 + d * t + f) = fun t => 2 * a * t + d := by
    funext t
    have h1 := ((hasDerivAt_pow 2 t).const_mul a).add ((hasDerivAt_id t).const_mul d)
    have h2 := h1.add (hasDerivAt_const t f)
    have heq : a * ((2 : ℕ) * t ^ (2 - 1)) + d * 1 + 0 = 2 * a * t + d := by
      push_cast; ring
    rw [heq] at h2
    exact h2.deriv
  rw [hd1]
  have h3 := ((hasDerivAt_id x).const_mul (2 * a)).add (hasDerivAt_const x d)
  have heq : 2 * a * 1 + 0 = 2 * a := by ring
  rw [heq] at h3
  exact h3.deriv

/--
Resolved false: the growth condition cannot be removed. Mooney and Savin construct non-quadratic
entire solutions of `u₁₁u₂₂ = 1` that are convex along coordinate lines (Theorem 1.7; smooth by
their Corollary 1.5, and by their Corollary 1.2 they grow faster than quadratically, like `|x|² log
|x|` along the diagonals). Source: AimPL: Nonlinear PDEs in real and complex geometry, Section 1
(Monge-Ampère equations), https://aimpl.org/nonlinpdegeom/1/, Problem 1.45 (Xiangwen Zhang);
resolution: C. Mooney and O. Savin, Regularity results for the equation u11u22 = 1, Discrete Contin.
Dyn. Syst. 39 (2019), no. 12, arXiv:1806.05532, Theorem 1.7: there exist non-quadratic entire
solutions to (1), the equation (u11u22)^{1/2} = 1 for coordinate-convex u; Corollary 1.5: viscosity
solutions of (1) are smooth; Corollary 1.2: a smooth entire solution with |u| < C(1 + |x|²) is a
quadratic polynomial; the solution constructed grows like |x|² log |x| along the diagonals,
https://doi.org/10.3934/dcds.2019235.
-/
public theorem entireSolutionsQuadratic_refuted : ¬ entireSolutionsQuadratic := by
  intro hclaim
  have hpos : ∀ p, 0 < d11 counterU p := fun p => by
    rw [d11_counterU]
    linarith [add_rad_pos (p.1 + p.2)]
  have hpde : ∀ p, d11 counterU p * d22 counterU p = 1 := fun p => by
    rw [d11_counterU, d22_counterU]
    linear_combination rad_sq (p.1 + p.2)
  obtain ⟨a, b, c, d, e, f, hquad⟩ := hclaim counterU contDiff_counterU hpos hpde
  have hslice : (fun t => counterU (t, 0)) = fun t => a * t ^ 2 + d * t + f := by
    funext t
    have := hquad (t, 0)
    linarith
  have h0 : d11 counterU (0, 0) = 2 * a := by
    unfold d11; rw [hslice]; exact d11_quad_slice a d f 0
  have h1 : d11 counterU (1, 0) = 2 * a := by
    unfold d11; rw [hslice]; exact d11_quad_slice a d f 1
  rw [d11_counterU] at h0 h1
  have hr0 : rad (0 + 0) = 1 := by simp [rad]
  have hr1 : 0 < rad (1 + 0) := rad_pos (1 + 0)
  linarith

end MathlibExt.Analysis.NonQuadraticEntireU11U22AIMPDEsProblem33Wanted
