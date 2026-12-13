/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import MathlibExt.Analysis.Approximation.ChebyshevLebesgue
public import MathlibExt.Analysis.Approximation.ChebyshevSeries
public import MathlibExt.Analysis.Approximation.Equioscillation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chebyshev approximation: Bernstein ellipse bounds, equioscillation, and near-best interpolation

Proves the five theorems of Trefethen's *Approximation Theory and Approximation Practice* (ATAP)
requested in `WantedExt.Analysis.Approximation.ChebyshevInterpolationWanted`:

1. `abs_sub_chebInterp_le_of_near_best` (ATAP Theorem 16.1): near-best error bound for Chebyshev
   interpolation via the Lebesgue constant bound (`sum_abs_lagrange_basis_chebyshev_le`).
2. `norm_chebCoeff_le_of_analytic` (ATAP Theorem 8.1): exponential decay `‖a_k‖ ≤ 2 M ρ^{-k}` of
   Chebyshev coefficients for functions analytic and bounded by `M` in the open Bernstein ellipse
   `E_ρ`, proved via Cauchy's integral theorem on the periodic rectangle `[0, 2π] × [0, log r]`.
3. `norm_sub_chebProj_le_of_analytic` (ATAP Theorem 8.2a): geometric convergence
   `‖f(x) - f_n(x)‖ ≤ 2 M ρ^{-n} / (ρ - 1)` of Chebyshev projections on `[-1, 1]`.
4. `norm_sub_chebInterp_le_of_analytic` (ATAP Theorem 8.2b): geometric convergence
   `‖f(x) - p_n(x)‖ ≤ 4 M ρ^{-n} / (ρ - 1)` of Chebyshev interpolants on `[-1, 1]` via Chebyshev
   aliasing `T_{2mn ± r}(x_j) = T_r(x_j)`.
5. `exists_equioscillates_of_continuousOn` (ATAP Theorem 10.1): existence and necessity half of
   Chebyshev's equioscillation theorem for continuous functions on `[a, b]`.
-/

@[expose] public section

open Finset Filter MeasureTheory Polynomial Real Topology

namespace MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted

/-! ## Part 1: Near-best Chebyshev interpolation (ATAP Theorem 16.1) -/

private lemma cheb_node_injective' (n : ℕ) :
    Function.Injective (fun j : Fin (n + 1) => Chebyshev.node n j) := by
  intro i j h
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact (ne_of_lt (Chebyshev.node_lt (by omega : j.val ≤ n) hij) h.symm).elim
  · exact Fin.ext hij
  · exact (ne_of_lt (Chebyshev.node_lt (by omega : i.val ≤ n) hij) h).elim

private lemma cheb_node_mem_Icc (n : ℕ) (j : Fin (n + 1)) :
    Chebyshev.node n j ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Chebyshev.node]
  exact ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩

/-- **Chebyshev interpolants are near-best** (ATAP Theorem 16.1): for `n ≥ 1`, if a polynomial
`q` of degree `≤ n` satisfies `|f - q| ≤ E` on `[-1, 1]`, then the Chebyshev interpolant `p_n`
satisfies `|f x - p_n x| ≤ (2 + (2/π) log (n + 1)) E` on `[-1, 1]`. -/
theorem abs_sub_chebInterp_le_of_near_best {f : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {q : ℝ[X]} (hq : q.natDegree ≤ n) {E : ℝ}
    (hE : ∀ y ∈ Set.Icc (-1 : ℝ) 1, |f y - q.eval y| ≤ E) {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) :
    |f x - (Lagrange.interpolate (Finset.univ : Finset (Fin (n + 1)))
        (fun j => Chebyshev.node n j) (fun j => f (Chebyshev.node n j))).eval x| ≤
      (2 + 2 / π * Real.log (n + 1)) * E := by
  let v : Fin (n + 1) → ℝ := fun j => Chebyshev.node n j
  have hv : Set.InjOn v (Finset.univ : Finset (Fin (n + 1))) :=
    Set.injOn_of_injective (cheb_node_injective' n)
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE x hx)
  have hq_deg : q.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : q.natDegree < n + 1))
  have hq_interp : q = Lagrange.interpolate Finset.univ v (fun j => q.eval (v j)) :=
    Lagrange.eq_interpolate hv hq_deg
  have hdiff_eval :
      (Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x - q.eval x =
        ∑ j : Fin (n + 1), (f (v j) - q.eval (v j)) * (Lagrange.basis Finset.univ v j).eval x := by
    conv_lhs => rw [hq_interp]
    simp only [Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hleb := sum_abs_lagrange_basis_chebyshev_le hn hx
  have hsum_le :
      |(Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x - q.eval x| ≤
        (2 / π * Real.log (n + 1) + 1) * E := by
    rw [hdiff_eval]
    calc |∑ j : Fin (n + 1), (f (v j) - q.eval (v j)) * (Lagrange.basis Finset.univ v j).eval x|
        ≤ ∑ j : Fin (n + 1),
            |(f (v j) - q.eval (v j)) * (Lagrange.basis Finset.univ v j).eval x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin (n + 1), E * |(Lagrange.basis Finset.univ v j).eval x| := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (hE (v j) (cheb_node_mem_Icc n j)) (abs_nonneg _)
      _ = E * ∑ j : Fin (n + 1), |(Lagrange.basis Finset.univ v j).eval x| :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ E * (2 / π * Real.log (n + 1) + 1) := mul_le_mul_of_nonneg_left hleb hE0
      _ = (2 / π * Real.log (n + 1) + 1) * E := mul_comm _ _
  have htri : |f x - (Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x| ≤
      |f x - q.eval x| +
        |(Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x - q.eval x| := by
    have h1 : f x - (Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x =
        (f x - q.eval x) -
          ((Lagrange.interpolate Finset.univ v (fun j => f (v j))).eval x - q.eval x) := by ring
    rw [h1]
    exact abs_sub _ _
  linarith [hE x hx]

/-! ## Part 2: Bernstein ellipse geometry and analytic bounds (ATAP Theorems 8.1 and 8.2) -/

/-- The open Bernstein ellipse `E_ρ` is an open subset of `ℂ`. -/
private lemma isOpen_bernsteinEllipse (ρ : ℝ) : IsOpen (bernsteinEllipse ρ) := by
  have hcont : Continuous (fun z : ℂ => ‖z - 1‖ + ‖z + 1‖) := by fun_prop
  exact isOpen_lt hcont continuous_const

/-- For `ρ > 1`, `[-1, 1]` embeds inside the open Bernstein ellipse `E_ρ`. -/
private lemma ofReal_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) : (x : ℂ) ∈ bernsteinEllipse ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hsum : ‖(x : ℂ) - 1‖ + ‖(x : ℂ) + 1‖ = 2 := by
    rw [show (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) by push_cast; ring,
      show (x : ℂ) + 1 = ((x + 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonpos (by linarith [hx.2]), abs_of_nonneg (by linarith [hx.1])]
    ring
  change ‖(x : ℂ) - 1‖ + ‖(x : ℂ) + 1‖ < ρ + ρ⁻¹
  rw [hsum]
  have hpos : 0 < (ρ - 1) ^ 2 / ρ := div_pos (sq_pos_of_pos (by linarith)) hρ0
  have heq : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
  linarith

/-- For any complex `u` with `|Im u| < log ρ` (`ρ > 1`), `cos u ∈ bernsteinEllipse ρ`. -/
private lemma cos_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {u : ℂ}
    (hu : |u.im| < Real.log ρ) : Complex.cos u ∈ bernsteinEllipse ρ := by
  have hρ0 : 0 < ρ := by linarith
  let w : ℂ := Complex.exp (u * Complex.I)
  have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
  have hw_norm : ‖w‖ = Real.exp (-u.im) := by
    simp [w, Complex.norm_exp, Complex.mul_re]
  have hcos : Complex.cos u = (w + w⁻¹) / 2 := by
    rw [Complex.cos]
    simp only [w, neg_mul, Complex.exp_neg]
  have hsub : Complex.cos u - 1 = (w - 1) ^ 2 / (2 * w) := by
    rw [hcos]; field_simp; ring
  have hadd : Complex.cos u + 1 = (w + 1) ^ 2 / (2 * w) := by
    rw [hcos]; field_simp; ring
  have hpar : ‖w - 1‖ ^ 2 + ‖w + 1‖ ^ 2 = 2 * ‖w‖ ^ 2 + 2 := by
    have h1 := parallelogram_law_with_norm (𝕜 := ℝ) w 1
    simp only [norm_one] at h1
    linarith
  have hdist : ‖Complex.cos u - 1‖ + ‖Complex.cos u + 1‖ = ‖w‖ + ‖w‖⁻¹ := by
    rw [hsub, hadd, norm_div, norm_div, norm_pow, norm_pow, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, ← add_div, hpar]
    have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw_ne
    field_simp
  change ‖Complex.cos u - 1‖ + ‖Complex.cos u + 1‖ < ρ + ρ⁻¹
  rw [hdist, hw_norm, ← Real.exp_neg, neg_neg]
  have he_abs : Real.exp (-u.im) + Real.exp u.im = Real.exp |u.im| + (Real.exp |u.im|)⁻¹ := by
    rw [← Real.exp_neg]
    rcases le_or_gt 0 u.im with h | h
    · rw [abs_of_nonneg h, add_comm]
    · rw [abs_of_neg h, neg_neg]
  rw [he_abs]
  set t : ℝ := Real.exp |u.im|
  have ht1 : 1 ≤ t := Real.one_le_exp (abs_nonneg _)
  have ht_lt : t < ρ := by
    have h1 := Real.exp_lt_exp.2 hu
    rwa [Real.exp_log hρ0] at h1
  have ht0 : 0 < t := by linarith
  have hdiff : ρ + ρ⁻¹ - (t + t⁻¹) = (ρ - t) * (ρ * t - 1) / (ρ * t) := by
    field_simp; ring
  have hprod : 1 < ρ * t := by nlinarith
  have hpos : 0 < (ρ - t) * (ρ * t - 1) / (ρ * t) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos hρ0 ht0)
  linarith

/-- Symmetry of the Chebyshev integral:
`∫_0^{2π} f(cos t) e^{ikt} dt = 2 ∫_0^π f(cos t) cos(kt) dt`. -/
private lemma integral_cos_exp_eq_two_mul_cos {f : ℂ → ℂ}
    (hf : ContinuousOn f (Set.image Complex.ofReal (Set.Icc (-1 : ℝ) 1))) (k : ℕ) :
    ∫ t in (0 : ℝ)..(2 * π), f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I) =
      2 * ∫ t in (0 : ℝ)..π, f (Real.cos t) * (Real.cos (k * t) : ℂ) := by
  have hcont_fcos : Continuous (fun t : ℝ => f (Real.cos t)) := by
    have hcomp : (fun t : ℝ => f (Real.cos t)) = f ∘ (fun t : ℝ => ((Real.cos t : ℝ) : ℂ)) := rfl
    rw [hcomp]
    refine hf.comp_continuous (by fun_prop) fun t => ?_
    exact ⟨Real.cos t, ⟨Real.neg_one_le_cos t, Real.cos_le_one t⟩, rfl⟩
  let g : ℝ → ℂ := fun t => f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I)
  let g₂ : ℝ → ℂ := fun t => f (Real.cos t) * Complex.exp (-((k : ℂ) * t * Complex.I))
  have hg_cont : Continuous g := hcont_fcos.mul (by fun_prop)
  have hg₂_cont : Continuous g₂ := hcont_fcos.mul (by fun_prop)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hg_cont.intervalIntegrable 0 π) (hg_cont.intervalIntegrable π (2 * π))]
  have hsecond : ∫ t in π..(2 * π), g t = ∫ t in (0 : ℝ)..π, g₂ t := by
    have hshift := intervalIntegral.integral_comp_sub_left g (2 * π) (a := 0) (b := π)
    have hsub1 : 2 * π - π = π := by ring
    have hsub2 : 2 * π - 0 = 2 * π := by ring
    rw [hsub1, hsub2] at hshift
    rw [← hshift]
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [g, g₂]
    have hcos_eq : Real.cos (2 * π - t) = Real.cos t := by
      rw [Real.cos_two_pi_sub]
    have hexp_eq : Complex.exp ((k : ℂ) * ((2 * π - t : ℝ) : ℂ) * Complex.I) =
        Complex.exp (-((k : ℂ) * t * Complex.I)) := by
      have harg : (k : ℂ) * ((2 * π - t : ℝ) : ℂ) * Complex.I =
          (k : ℂ) * (2 * ↑π * Complex.I) + -((k : ℂ) * t * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]
    rw [hcos_eq, hexp_eq]
  rw [hsecond, ← intervalIntegral.integral_add (hg_cont.intervalIntegrable 0 π)
    (hg₂_cont.intervalIntegrable 0 π)]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [g, g₂, Complex.ofReal_cos, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.cos]
  have hneg : -((k : ℂ) * ↑t * Complex.I) = -((k : ℂ) * ↑t) * Complex.I := by ring
  rw [hneg]
  ring

/-- **Chebyshev coefficients of analytic functions** (ATAP Theorem 8.1): if `f` is analytic in the
open Bernstein ellipse `E_ρ` (`ρ > 1`) with `‖f z‖ ≤ M` there, then `‖a_0‖ ≤ M` and
`‖a_k‖ ≤ 2 M ρ^{-k}` for all `k ≥ 1`. -/
theorem norm_chebCoeff_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) :
    ‖chebCoeff (fun x => f x) 0‖ ≤ M ∧
      ∀ k : ℕ, 1 ≤ k → ‖chebCoeff (fun x => f x) k‖ ≤ 2 * M * (ρ ^ k)⁻¹ := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans
    (hM 0 (by
      simpa using ofReal_mem_bernsteinEllipse hρ (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)))
  have hf_cont_Icc : ContinuousOn f (Set.image Complex.ofReal (Set.Icc (-1 : ℝ) 1)) := by
    refine hf.continuousOn.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ofReal_mem_bernsteinEllipse hρ hx
  have hpi_pos : (0 : ℝ) < π := Real.pi_pos
  have hbound_r : ∀ (k : ℕ) (r : ℝ), 1 < r → r < ρ →
      ‖∫ t in (0 : ℝ)..(2 * π), f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I)‖ ≤
        2 * π * M * (r ^ k)⁻¹ := by
    intro k r hr1 hrρ
    have hr0 : 0 < r := by linarith
    let y₀ : ℝ := Real.log r
    have hy₀_pos : 0 < y₀ := Real.log_pos hr1
    have hy₀_lt : y₀ < Real.log ρ := Real.log_lt_log hr0 hrρ
    let H : ℂ → ℂ := fun u => f (Complex.cos u) * Complex.exp ((k : ℂ) * u * Complex.I)
    have hH_diff : DifferentiableOn ℂ H (Set.uIcc (0 : ℝ) (2 * π) ×ℂ Set.uIcc 0 y₀) := by
      intro u hu
      have hu_im : |u.im| < Real.log ρ := by
        have hmem : u.im ∈ Set.Icc 0 y₀ := by
          simpa [Set.uIcc_of_le hy₀_pos.le] using hu.2
        rw [abs_of_nonneg hmem.1]
        exact lt_of_le_of_lt hmem.2 hy₀_lt
      have hcos_mem : Complex.cos u ∈ bernsteinEllipse ρ := cos_mem_bernsteinEllipse hρ hu_im
      have hfd : DifferentiableAt ℂ f (Complex.cos u) :=
        hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds hcos_mem)
      exact ((hfd.comp u (Complex.differentiable_cos u)).mul
        (by fun_prop)).differentiableWithinAt
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn H
      ⟨0, 0⟩ ⟨2 * π, y₀⟩ hH_diff
    simp only [smul_eq_mul, Complex.ofReal_zero, zero_mul, add_zero, zero_add] at hrect
    have hvert : (∫ y in (0 : ℝ)..y₀, H (↑(2 * π) + ↑y * Complex.I)) =
        ∫ y in (0 : ℝ)..y₀, H (↑y * Complex.I) := by
      refine intervalIntegral.integral_congr fun y _ => ?_
      simp only [H]
      have hcos_per : Complex.cos (↑(2 * π) + ↑y * Complex.I) = Complex.cos (↑y * Complex.I) := by
        rw [add_comm, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.cos_add_two_pi]
      have hexp_per : Complex.exp ((k : ℂ) * (↑(2 * π) + ↑y * Complex.I) * Complex.I) =
          Complex.exp ((k : ℂ) * (↑y * Complex.I) * Complex.I) := by
        rw [show (k : ℂ) * (↑(2 * π) + ↑y * Complex.I) * Complex.I =
            (k : ℂ) * (2 * ↑π * Complex.I) + (k : ℂ) * (↑y * Complex.I) * Complex.I by
            push_cast; ring,
          Complex.exp_add, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]
      rw [hcos_per, hexp_per]
    rw [hvert, add_sub_cancel_right, sub_eq_zero] at hrect
    have hbot : (∫ t in (0 : ℝ)..(2 * π), f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I)) =
        ∫ t in (0 : ℝ)..(2 * π), H (t : ℂ) := by
      refine intervalIntegral.integral_congr fun t _ => by simp [H, Complex.ofReal_cos]
    rw [hbot, hrect]
    have hnorm_top : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * π),
        ‖H (↑t + ↑y₀ * Complex.I)‖ ≤ M * (r ^ k)⁻¹ := by
      intro t _
      have hu_mem : Complex.cos (↑t + ↑y₀ * Complex.I) ∈ bernsteinEllipse ρ := by
        refine cos_mem_bernsteinEllipse hρ ?_
        have him : (↑t + ↑y₀ * Complex.I).im = y₀ := by simp
        rw [him, abs_of_pos hy₀_pos]
        exact hy₀_lt
      have hexp_norm :
          ‖Complex.exp ((k : ℂ) * (↑t + ↑y₀ * Complex.I) * Complex.I)‖ = (r ^ k)⁻¹ := by
        rw [Complex.norm_exp]
        have hre : ((k : ℂ) * (↑t + ↑y₀ * Complex.I) * Complex.I).re = -((k : ℝ) * y₀) := by
          simp [mul_add, add_mul, Complex.mul_re, Complex.mul_im]
        rw [hre, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hr0]
      simp only [H, norm_mul, hexp_norm]
      exact mul_le_mul_of_nonneg_right (hM _ hu_mem) (by positivity)
    calc ‖∫ t in (0 : ℝ)..(2 * π), H (↑t + ↑y₀ * Complex.I)‖
        ≤ (M * (r ^ k)⁻¹) * |2 * π - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hnorm_top
      _ = 2 * π * M * (r ^ k)⁻¹ := by
          rw [sub_zero, abs_of_pos (by positivity)]; ring
  constructor
  · -- `k = 0`: `‖a_0‖ ≤ M`.
    have hcheb0 : chebCoeff (fun x => f x) 0 =
        ((1 / (2 * π) : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(2 * π),
            f (Real.cos t) * Complex.exp (((0 : ℕ) : ℂ) * t * Complex.I) := by
      rw [chebCoeff, integral_cos_exp_eq_two_mul_cos hf_cont_Icc 0]
      simp only [↓reduceIte, Nat.cast_zero, zero_mul]
      push_cast; field_simp [pi_ne_zero]
      congr 1; ext θ; ring
    rw [hcheb0, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hr := hbound_r 0 ((1 + ρ) / 2) (by linarith) (by linarith)
    simp only [pow_zero, inv_one, mul_one] at hr
    calc 1 / (2 * π) * ‖∫ t in (0 : ℝ)..(2 * π),
            f (Real.cos t) * Complex.exp (((0 : ℕ) : ℂ) * t * Complex.I)‖
        ≤ 1 / (2 * π) * (2 * π * M) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = M := by field_simp [pi_ne_zero]
  · -- `k ≥ 1`: `‖a_k‖ ≤ 2 M ρ^{-k}`.
    intro k hk
    have hchebk : chebCoeff (fun x => f x) k =
        ((1 / π : ℝ) : ℂ) *
          ∫ t in (0 : ℝ)..(2 * π), f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I) := by
      rw [chebCoeff, integral_cos_exp_eq_two_mul_cos hf_cont_Icc k,
        ite_eq_right (by omega : k ≠ 0)]
      push_cast; field_simp [pi_ne_zero]
    have hle_r : ∀ r : ℝ, 1 < r → r < ρ → ‖chebCoeff (fun x => f x) k‖ ≤ 2 * M * (r ^ k)⁻¹ := by
      intro r hr1 hrρ
      rw [hchebk, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc 1 / π * ‖∫ t in (0 : ℝ)..(2 * π),
              f (Real.cos t) * Complex.exp ((k : ℂ) * t * Complex.I)‖
          ≤ 1 / π * (2 * π * M * (r ^ k)⁻¹) :=
            mul_le_mul_of_nonneg_left (hbound_r k r hr1 hrρ) (by positivity)
        _ = 2 * M * (r ^ k)⁻¹ := by field_simp [pi_ne_zero]
    -- Let `r → ρ⁻` via `r_m = ρ - (ρ - 1) / (m + 2)`.
    have htend : Tendsto (fun m : ℕ => 2 * M * ((ρ - (ρ - 1) / ((m : ℝ) + 2)) ^ k)⁻¹)
        atTop (𝓝 (2 * M * (ρ ^ k)⁻¹)) := by
      have hr_tend : Tendsto (fun m : ℕ => ρ - (ρ - 1) / ((m : ℝ) + 2)) atTop (𝓝 ρ) := by
        have h0 : Tendsto (fun m : ℕ => (ρ - 1) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          simpa [Function.comp_def, Nat.cast_add, Nat.cast_ofNat] using
            (tendsto_const_div_atTop_nhds_zero_nat (ρ - 1)).comp (tendsto_add_atTop_nat 2)
        simpa using tendsto_const_nhds.sub h0
      exact tendsto_const_nhds.mul ((hr_tend.pow k).inv₀ (pow_pos (by linarith) k).ne')
    refine ge_of_tendsto htend (Eventually.of_forall fun m => ?_)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hdiv_lt : (ρ - 1) / ((m : ℝ) + 2) < ρ - 1 := by
      rw [div_lt_iff₀ hm_pos]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hdiv_pos : 0 < (ρ - 1) / ((m : ℝ) + 2) := div_pos (by linarith) hm_pos
    exact hle_r (ρ - (ρ - 1) / ((m : ℝ) + 2)) (by linarith) (by linarith)

/-- A function analytic in `E_ρ` (`ρ > 1`) is Lipschitz on `[-1, 1]`. -/
private lemma lipschitzOnWith_of_analytic_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ)) :
    ∃ K : NNReal, LipschitzOnWith K (fun x : ℝ => f x) (Set.Icc (-1) 1) := by
  have hderiv_cont : ContinuousOn (fun x : ℝ => ‖deriv f (x : ℂ)‖) (Set.Icc (-1) 1) := by
    have hd : DifferentiableOn ℂ (deriv f) (bernsteinEllipse ρ) :=
      hf.deriv (isOpen_bernsteinEllipse ρ)
    have hcomp : ContinuousOn (fun x : ℝ => deriv f (x : ℂ)) (Set.Icc (-1) 1) :=
      hd.continuousOn.comp Complex.continuous_ofReal.continuousOn fun x hx =>
        ofReal_mem_bernsteinEllipse hρ hx
    exact hcomp.norm
  obtain ⟨x₀, _, hx₀⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.2 (by norm_num : (-1 : ℝ) ≤ 1)) hderiv_cont
  let K : NNReal := ⟨‖deriv f (x₀ : ℂ)‖, norm_nonneg _⟩
  refine ⟨K, ?_⟩
  refine (convex_Icc (-1 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x : ℝ => deriv f (x : ℂ)) (fun x hx => ?_) (fun x hx => ?_)
  · have hfd : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
      (hf.differentiableAt ((isOpen_bernsteinEllipse ρ).mem_nhds
        (ofReal_mem_bernsteinEllipse hρ hx))).hasDerivAt
    exact hfd.comp_ofReal.hasDerivWithinAt
  · exact hx₀ hx

/-- On `[-1, 1]`, `|(Chebyshev.T ℝ k).eval x| ≤ 1`. -/
private lemma abs_chebT_le_one (k : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(Chebyshev.T ℝ k).eval x| ≤ 1 := by
  obtain ⟨θ, _, rfl⟩ := Real.surjOn_cos hx
  rw [Chebyshev.T_real_cos]
  exact Real.abs_cos_le_one _

/-- **Convergence of Chebyshev projections for analytic functions** (ATAP Theorem 8.2, first
bound): `‖f x - f_n x‖ ≤ 2 M ρ^{-n} / (ρ - 1)` on `[-1, 1]`. -/
theorem norm_sub_chebProj_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) (n : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1) 1) :
    ‖f x - chebProj (fun y => f y) n x‖ ≤ 2 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans
    (hM 0 (by
      simpa using ofReal_mem_bernsteinEllipse hρ (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)))
  obtain ⟨_, hcoeff⟩ := norm_chebCoeff_le_of_analytic hρ hf hM
  obtain ⟨K, hLip⟩ := lipschitzOnWith_of_analytic_bernsteinEllipse hρ hf
  obtain ⟨_, hsum_f⟩ := hasSum_chebCoeff_of_lipschitz hLip
  have hfx := hsum_f x hx
  have htail : HasSum (fun m : ℕ => chebCoeff (fun y => f y) (m + (n + 1)) *
      (((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ))
      (f x - chebProj (fun y => f y) n x) := by
    have h1 := (hasSum_nat_add_iff' (n + 1)).2 hfx
    simpa [chebProj] using h1
  have hgeom_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom_nn : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
  have hgeom_sum : HasSum (fun m : ℕ => 2 * M * (ρ ^ (m + (n + 1)))⁻¹)
      (2 * M * (ρ ^ n)⁻¹ / (ρ - 1)) := by
    have hbase := (hasSum_geometric_of_lt_one hgeom_nn hgeom_lt).mul_left (2 * M * (ρ ^ (n + 1))⁻¹)
    have hval : 2 * M * (ρ ^ (n + 1))⁻¹ * (1 - ρ⁻¹)⁻¹ = 2 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
      have hρ0 : ρ ≠ 0 := by linarith
      have hρ1 : ρ - 1 ≠ 0 := by linarith
      rw [pow_succ, mul_inv]
      field_simp [hρ0, hρ1]
    rw [hval] at hbase
    refine hbase.congr_fun fun m => ?_
    rw [pow_add, mul_inv, inv_pow]; ring
  have hterm_le : ∀ m : ℕ,
      ‖chebCoeff (fun y => f y) (m + (n + 1)) *
          (((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ)‖ ≤
        2 * M * (ρ ^ (m + (n + 1)))⁻¹ := by
    intro m
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖chebCoeff (fun y => f y) (m + (n + 1))‖ * |(Chebyshev.T ℝ (m + (n + 1))).eval x|
        ≤ (2 * M * (ρ ^ (m + (n + 1)))⁻¹) * 1 :=
          mul_le_mul (hcoeff (m + (n + 1)) (by omega)) (abs_chebT_le_one _ hx)
            (abs_nonneg _) (by positivity)
      _ = 2 * M * (ρ ^ (m + (n + 1)))⁻¹ := mul_one _
  have hnorm_sum : Summable (fun m : ℕ =>
      ‖chebCoeff (fun y => f y) (m + (n + 1)) *
        (((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum.summable
  calc ‖f x - chebProj (fun y => f y) n x‖
      = ‖∑' m : ℕ, chebCoeff (fun y => f y) (m + (n + 1)) *
          (((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ)‖ := by rw [htail.tsum_eq]
    _ ≤ ∑' m : ℕ, ‖chebCoeff (fun y => f y) (m + (n + 1)) *
          (((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, 2 * M * (ρ ^ (m + (n + 1)))⁻¹ :=
        hnorm_sum.tsum_le_tsum hterm_le hgeom_sum.summable
    _ = 2 * M * (ρ ^ n)⁻¹ / (ρ - 1) := hgeom_sum.tsum_eq

/-- Chebyshev aliasing index: reduces any degree `k` into `{0, …, n}` preserving `T_k` at all
Chebyshev nodes `x_j = cos(j π / n)`. -/
private def chebAlias (n k : ℕ) : ℕ :=
  let q := k % (2 * n)
  if q ≤ n then q else 2 * n - q

private lemma chebAlias_le {n : ℕ} (k : ℕ) : chebAlias n k ≤ n := by
  simp only [chebAlias]
  split_ifs with h
  · exact h
  · omega

private lemma chebAlias_eq_self {n k : ℕ} (hk : k ≤ n) : chebAlias n k = k := by
  simp only [chebAlias]
  rcases eq_or_ne n 0 with rfl | hn0
  · have : k = 0 := by omega
    subst this; simp
  · have hmod : k % (2 * n) = k := Nat.mod_eq_of_lt (by omega)
    simp [hmod, hk]

private lemma chebT_eval_node_alias {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (j : Fin (n + 1)) :
    (Chebyshev.T ℝ k).eval (Chebyshev.node n j) =
      (Chebyshev.T ℝ (chebAlias n k)).eval (Chebyshev.node n j) := by
  rw [Chebyshev.node, Chebyshev.T_real_cos, Chebyshev.T_real_cos]
  simp only [Int.cast_natCast]
  set q := k % (2 * n)
  set m := k / (2 * n)
  have hdiv : k = 2 * n * m + q := by
    have h := (Nat.div_add_mod k (2 * n)).symm
    omega
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [chebAlias]
  split_ifs with hq
  · have harg : (k : ℝ) * ((j.1 : ℝ) * π / n) =
        (q : ℝ) * ((j.1 : ℝ) * π / n) + ((m * j.1 : ℕ) : ℝ) * (2 * π) := by
      have hk_cast : (k : ℝ) = 2 * (n : ℝ) * (m : ℝ) + (q : ℝ) := by exact_mod_cast hdiv
      rw [hk_cast, Nat.cast_mul]; field_simp [hn0]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi]
  · have harg : (k : ℝ) * ((j.1 : ℝ) * π / n) =
        -(((2 * n - q : ℕ) : ℝ) * ((j.1 : ℝ) * π / n)) +
          (((m + 1) * j.1 : ℕ) : ℝ) * (2 * π) := by
      have hq_le : q ≤ 2 * n := (Nat.mod_lt k (by omega : 0 < 2 * n)).le
      have hk_cast : (k : ℝ) = 2 * (n : ℝ) * (m : ℝ) + (q : ℝ) := by exact_mod_cast hdiv
      have hsub_cast : ((2 * n - q : ℕ) : ℝ) = 2 * (n : ℝ) - (q : ℝ) := by
        rw [Nat.cast_sub hq_le]; push_cast; ring
      rw [hk_cast, hsub_cast, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp [hn0]; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

/-- **Convergence of Chebyshev interpolants for analytic functions** (ATAP Theorem 8.2, second
bound): `‖f x - p_n x‖ ≤ 4 M ρ^{-n} / (ρ - 1)` on `[-1, 1]` for `n ≥ 1`. -/
theorem norm_sub_chebInterp_le_of_analytic {ρ M : ℝ} (hρ : 1 < ρ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (bernsteinEllipse ρ))
    (hM : ∀ z ∈ bernsteinEllipse ρ, ‖f z‖ ≤ M) {n : ℕ} (hn : 1 ≤ n) {x : ℝ}
    (hx : x ∈ Set.Icc (-1) 1) :
    ‖f x - (chebInterp (fun y => f y) n).eval (x : ℂ)‖ ≤ 4 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
  have hM0 : 0 ≤ M := (norm_nonneg (f 0)).trans
    (hM 0 (by
      simpa using ofReal_mem_bernsteinEllipse hρ (show (0 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)))
  obtain ⟨_, hcoeff⟩ := norm_chebCoeff_le_of_analytic hρ hf hM
  obtain ⟨K, hLip⟩ := lipschitzOnWith_of_analytic_bernsteinEllipse hρ hf
  obtain ⟨ha_sum, hsum_f⟩ := hasSum_chebCoeff_of_lipschitz hLip
  let a : ℕ → ℂ := fun k => chebCoeff (fun y => f y) k
  have ha_summable : Summable a := ha_sum.of_norm
  -- Form the aliased polynomial `P = ∑_{r ≤ n} (∑'_{k: alias k = r} a_k) T_r` of degree `≤ n`.
  let bucket : ℕ → ℕ → ℂ := fun r k => if chebAlias n k = r then a k else 0
  have hbucket_sum : ∀ r, Summable (bucket r) := fun r => by
    refine Summable.of_norm_bounded (g := fun k => ‖a k‖) ha_sum fun k => ?_
    simp only [bucket]
    split_ifs
    · exact le_rfl
    · simp [norm_nonneg]
  let P : ℂ[X] := ∑ r ∈ Finset.range (n + 1),
    C (∑' k : ℕ, bucket r k) * (Chebyshev.T ℝ r).map (algebraMap ℝ ℂ)
  have hP_eval : ∀ y ∈ Set.Icc (-1 : ℝ) 1,
      P.eval (y : ℂ) = ∑' k : ℕ, a k * (((Chebyshev.T ℝ (chebAlias n k)).eval y : ℝ) : ℂ) := by
    intro y hy
    have hterm_sum : ∀ r ∈ Finset.range (n + 1),
        Summable (fun k : ℕ => bucket r k * (((Chebyshev.T ℝ r).eval y : ℝ) : ℂ)) := fun r _ =>
      (hbucket_sum r).mul_right _
    have hP_rhs : P.eval (y : ℂ) =
        ∑ r ∈ Finset.range (n + 1),
          ∑' k : ℕ, bucket r k * (((Chebyshev.T ℝ r).eval y : ℝ) : ℂ) := by
      simp only [P, eval_finsetSum, eval_mul, eval_C]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [tsum_mul_right]
      congr 1
      change ((Chebyshev.T ℝ r).map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ y) =
        algebraMap ℝ ℂ ((Chebyshev.T ℝ r).eval y)
      exact Polynomial.eval_map_apply (algebraMap ℝ ℂ) y
    rw [hP_rhs, ← Summable.tsum_finsetSum hterm_sum]
    refine tsum_congr fun k => ?_
    have hal : chebAlias n k ∈ Finset.range (n + 1) :=
      Finset.mem_range.2 (Nat.lt_succ_of_le (chebAlias_le k))
    rw [Finset.sum_eq_single (chebAlias n k)]
    · simp [bucket]
    · intro r _ hr
      simp [bucket, Ne.symm hr]
    · intro hnot; exact absurd hal hnot
  -- Show `P = chebInterp (fun y => f y) n` by degree `≤ n` and agreement at all `n + 1` nodes.
  have hP_deg : P.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    have hnat : P.natDegree ≤ n := by
      refine (natDegree_sum_le _ _).trans (Finset.sup_le fun r hr => ?_)
      have hrn : r ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)
      calc (C (∑' k : ℕ, bucket r k) * (Chebyshev.T ℝ r).map (algebraMap ℝ ℂ)).natDegree
          ≤ ((Chebyshev.T ℝ r).map (algebraMap ℝ ℂ)).natDegree := natDegree_C_mul_le _ _
        _ ≤ (Chebyshev.T ℝ r).natDegree := natDegree_map_le
        _ ≤ r := by
            simpa only [Chebyshev.natDegree_T, Int.natAbs_natCast] using le_rfl
        _ ≤ n := hrn
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree
      (by exact_mod_cast (by omega : P.natDegree < n + 1))
  have hv_inj : Set.InjOn (fun j : Fin (n + 1) => ((Chebyshev.node n j : ℝ) : ℂ))
      (Finset.univ : Finset (Fin (n + 1))) :=
    Set.injOn_of_injective (Complex.ofReal_injective.comp (cheb_node_injective' n))
  have hP_eq : P = chebInterp (fun y => f y) n := by
    rw [chebInterp]
    have h1 := Lagrange.eq_interpolate hv_inj hP_deg
    rw [h1]
    simp only [Lagrange.interpolate_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [hP_eval (Chebyshev.node n j) (cheb_node_mem_Icc n j)]
    have hfnode := (hsum_f (Chebyshev.node n j) (cheb_node_mem_Icc n j)).tsum_eq
    rw [← hfnode]
    refine tsum_congr fun k => ?_
    rw [chebT_eval_node_alias hn k j]
  -- Subtract `f x` and `P.eval x`: terms `k ≤ n` cancel, leaving `k ≥ n + 1`.
  have hsum_alias : Summable (fun k : ℕ =>
      a k * (((Chebyshev.T ℝ (chebAlias n k)).eval x : ℝ) : ℂ)) := by
    refine Summable.of_norm_bounded (g := fun k => ‖a k‖) ha_sum fun k => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc ‖a k‖ * |(Chebyshev.T ℝ (chebAlias n k)).eval x|
        ≤ ‖a k‖ * 1 := mul_le_mul_of_nonneg_left (abs_chebT_le_one _ hx) (norm_nonneg _)
      _ = ‖a k‖ := mul_one _
  have hdiff_eq : f x - (chebInterp (fun y => f y) n).eval (x : ℂ) =
      ∑' m : ℕ, a (m + (n + 1)) *
        ((((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
          (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ)) := by
    rw [← hP_eq, hP_eval x hx, ← (hsum_f x hx).tsum_eq,
      ← (hsum_f x hx).summable.tsum_sub hsum_alias]
    have hsub_sum : Summable (fun k : ℕ =>
        a k * (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ) -
          a k * (((Chebyshev.T ℝ (chebAlias n k)).eval x : ℝ) : ℂ)) :=
      (hsum_f x hx).summable.sub hsum_alias
    rw [← hsub_sum.sum_add_tsum_nat_add (n + 1)]
    have hhead : ∑ k ∈ Finset.range (n + 1),
        (a k * (((Chebyshev.T ℝ k).eval x : ℝ) : ℂ) -
          a k * (((Chebyshev.T ℝ (chebAlias n k)).eval x : ℝ) : ℂ)) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [chebAlias_eq_self (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)), sub_self]
    rw [hhead, zero_add]
    refine tsum_congr fun m => (mul_sub _ _ _).symm
  have hgeom_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom_nn : 0 ≤ ρ⁻¹ := inv_nonneg.2 (by linarith)
  have hgeom_sum : HasSum (fun m : ℕ => 4 * M * (ρ ^ (m + (n + 1)))⁻¹)
      (4 * M * (ρ ^ n)⁻¹ / (ρ - 1)) := by
    have hbase := (hasSum_geometric_of_lt_one hgeom_nn hgeom_lt).mul_left (4 * M * (ρ ^ (n + 1))⁻¹)
    have hval : 4 * M * (ρ ^ (n + 1))⁻¹ * (1 - ρ⁻¹)⁻¹ = 4 * M * (ρ ^ n)⁻¹ / (ρ - 1) := by
      have hρ0 : ρ ≠ 0 := by linarith
      have hρ1 : ρ - 1 ≠ 0 := by linarith
      rw [pow_succ, mul_inv]
      field_simp [hρ0, hρ1]
    rw [hval] at hbase
    refine hbase.congr_fun fun m => ?_
    rw [pow_add, mul_inv, inv_pow]; ring
  have hterm_le : ∀ m : ℕ,
      ‖a (m + (n + 1)) *
        ((((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
          (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ))‖ ≤
        4 * M * (ρ ^ (m + (n + 1)))⁻¹ := by
    intro m
    rw [norm_mul]
    have hdiffT : ‖(((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
        (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ)‖ ≤ 2 := by
      calc _ ≤ ‖(((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ)‖ +
            ‖(((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by
            simp only [Complex.norm_real, Real.norm_eq_abs]
            exact add_le_add (abs_chebT_le_one _ hx) (abs_chebT_le_one _ hx)
        _ = 2 := by norm_num
    calc ‖a (m + (n + 1))‖ * ‖(((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
            (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ)‖
        ≤ (2 * M * (ρ ^ (m + (n + 1)))⁻¹) * 2 :=
          mul_le_mul (hcoeff (m + (n + 1)) (by omega)) hdiffT (norm_nonneg _) (by positivity)
      _ = 4 * M * (ρ ^ (m + (n + 1)))⁻¹ := by ring
  have hnorm_sum : Summable (fun m : ℕ =>
      ‖a (m + (n + 1)) *
        ((((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
          (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom_sum.summable
  rw [hdiff_eq]
  calc _ ≤ ∑' m : ℕ, ‖a (m + (n + 1)) *
          ((((Chebyshev.T ℝ (m + (n + 1))).eval x : ℝ) : ℂ) -
            (((Chebyshev.T ℝ (chebAlias n (m + (n + 1)))).eval x : ℝ) : ℂ))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, 4 * M * (ρ ^ (m + (n + 1)))⁻¹ :=
        hnorm_sum.tsum_le_tsum hterm_le hgeom_sum.summable
    _ = 4 * M * (ρ ^ n)⁻¹ / (ρ - 1) := hgeom_sum.tsum_eq

/-! ## Part 3: Chebyshev equioscillation theorem — existence & necessity (ATAP Theorem 10.1) -/

section EquioscillationExistence

/-- The polynomial `∑ i : Fin (n + 1), c i * X ^ i` represented by a coefficient vector. -/
private noncomputable def polyOfVec {n : ℕ} (c : Fin (n + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (n + 1), C (c i) * X ^ i.1

private lemma natDegree_polyOfVec_le {n : ℕ} (c : Fin (n + 1) → ℝ) :
    (polyOfVec c).natDegree ≤ n := by
  refine (natDegree_sum_le _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (natDegree_C_mul_X_pow_le (c i) i.1).trans (Nat.le_of_lt_succ i.2)

private lemma polyOfVec_eq_self {n : ℕ} {q : ℝ[X]} (hq : q.natDegree ≤ n) :
    polyOfVec (fun i : Fin (n + 1) => q.coeff i.1) = q := by
  ext k
  simp only [polyOfVec, finsetSum_coeff, coeff_C_mul_X_pow]
  by_cases hk : k < n + 1
  · rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro i _ hik
      have hne : i.1 ≠ k := fun h => hik (Fin.ext h)
      simp [hne.symm]
    · intro hnot; exact absurd (mem_univ _) hnot
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : k ≠ i.1 := by omega
    simp [hne]

private lemma polyOfVec_eval_add {n : ℕ} (c d : Fin (n + 1) → ℝ) (y : ℝ) :
    (polyOfVec (c + d)).eval y = (polyOfVec c).eval y + (polyOfVec d).eval y := by
  simp only [polyOfVec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]

private lemma polyOfVec_eval_smul {n : ℕ} (t : ℝ) (c : Fin (n + 1) → ℝ) (y : ℝ) :
    (polyOfVec (t • c)).eval y = t * (polyOfVec c).eval y := by
  simp only [polyOfVec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]

/-- Uniform sup norm on `[a, b]`. -/
private noncomputable def supNormIcc (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  sSup ((fun y => |g y|) '' Set.Icc a b)

private lemma supNormIcc_nonneg {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) : 0 ≤ supNormIcc a b g := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab) hg.abs
  have hbdd : BddAbove ((fun y => |g y|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  exact (abs_nonneg (g y)).trans (le_csSup hbdd ⟨y, hy, rfl⟩)

private lemma abs_le_supNormIcc {a b : ℝ} {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b))
    {y : ℝ} (hy : y ∈ Set.Icc a b) : |g y| ≤ supNormIcc a b g := by
  have hbdd : BddAbove ((fun y => |g y|) '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hg.abs).bddAbove
  exact le_csSup hbdd ⟨y, hy, rfl⟩

private lemma supNormIcc_le {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} {M : ℝ}
    (hM : ∀ y ∈ Set.Icc a b, |g y| ≤ M) : supNormIcc a b g ≤ M := by
  refine csSup_le ((Set.nonempty_Icc.2 hab).image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hM y hy

private lemma exists_abs_eq_supNormIcc {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ y ∈ Set.Icc a b, |g y| = supNormIcc a b g := by
  obtain ⟨y, hy, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 hab) hg.abs
  refine ⟨y, hy, le_antisymm (abs_le_supNormIcc hg hy) (supNormIcc_le hab fun z hz => hmax hz)⟩

private lemma supNormIcc_sub_le {a b : ℝ} (hab : a ≤ b) {g h : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) (hh : ContinuousOn h (Set.Icc a b)) :
    |supNormIcc a b g - supNormIcc a b h| ≤ supNormIcc a b (fun y => g y - h y) := by
  have hgh : ContinuousOn (fun y => g y - h y) (Set.Icc a b) := hg.sub hh
  have h1 : supNormIcc a b g ≤ supNormIcc a b h + supNormIcc a b (fun y => g y - h y) := by
    refine supNormIcc_le hab fun y hy => ?_
    have htri : |g y| ≤ |h y| + |g y - h y| := by
      have := abs_add_le (h y) (g y - h y)
      rwa [add_sub_cancel] at this
    linarith [abs_le_supNormIcc hh hy, abs_le_supNormIcc hgh hy]
  have h2 : supNormIcc a b h ≤ supNormIcc a b g + supNormIcc a b (fun y => g y - h y) := by
    refine supNormIcc_le hab fun y hy => ?_
    have htri : |h y| ≤ |g y| + |g y - h y| := by
      have := abs_add_le (g y) (h y - g y)
      rw [add_sub_cancel, abs_sub_comm] at this
      exact this
    linarith [abs_le_supNormIcc hg hy, abs_le_supNormIcc hgh hy]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Existence of a best uniform polynomial approximation of degree `≤ n` on `[a, b]`. -/
private lemma exists_best_poly_approx {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧
      ∀ q : ℝ[X], q.natDegree ≤ n →
        supNormIcc a b (fun y => f y - p.eval y) ≤ supNormIcc a b (fun y => f y - q.eval y) := by
  let M_ab : ℝ := max |a| |b| + 1
  have hM_ab_pos : 1 ≤ M_ab := by simp only [M_ab]; linarith [abs_nonneg a, le_max_left |a| |b|]
  have hpoly_bound : ∀ c : Fin (n + 1) → ℝ, ∀ y ∈ Set.Icc a b,
      |(polyOfVec c).eval y| ≤ ((n + 1 : ℝ) * M_ab ^ n) * ‖c‖ := by
    intro c y hy
    have hy_le : |y| ≤ M_ab := by
      have : |y| ≤ max |a| |b| := abs_le.2
        ⟨by linarith [hy.1, neg_abs_le a, le_max_left |a| |b|],
         by linarith [hy.2, le_abs_self b, le_max_right |a| |b|]⟩
      linarith
    simp only [polyOfVec, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
    calc |∑ i : Fin (n + 1), c i * y ^ i.1|
        ≤ ∑ i : Fin (n + 1), |c i * y ^ i.1| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (n + 1), ‖c‖ * M_ab ^ n := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_pow]
          have hci : |c i| ≤ ‖c‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm c i
          have hyi : |y| ^ i.1 ≤ M_ab ^ n :=
            (pow_le_pow_left₀ (abs_nonneg y) hy_le i.1).trans
              (pow_le_pow_right₀ hM_ab_pos (Nat.le_of_lt_succ i.2))
          exact mul_le_mul hci hyi (by positivity) (norm_nonneg c)
      _ = ((n + 1 : ℝ) * M_ab ^ n) * ‖c‖ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  let N : (Fin (n + 1) → ℝ) → ℝ := fun c => supNormIcc a b (fun y => (polyOfVec c).eval y)
  have hN_cont : Continuous N := by
    rw [Metric.continuous_iff]
    intro c ε hε
    let L : ℝ := (n + 1 : ℝ) * M_ab ^ n + 1
    have hL : 0 < L := by positivity
    refine ⟨ε / L, div_pos hε hL, fun d hd => ?_⟩
    rw [Real.dist_eq]
    have hsub := supNormIcc_sub_le hab.le (polyOfVec d).continuous.continuousOn
      (polyOfVec c).continuous.continuousOn
    have hdiff : ∀ y ∈ Set.Icc a b,
        |(polyOfVec d).eval y - (polyOfVec c).eval y| ≤ ((n + 1 : ℝ) * M_ab ^ n) * ‖d - c‖ := by
      intro y hy
      have heq : (polyOfVec d).eval y - (polyOfVec c).eval y = (polyOfVec (d - c)).eval y := by
        have h1 := polyOfVec_eval_add (d - c) c y
        rw [sub_add_cancel] at h1
        linarith
      rw [heq]
      exact hpoly_bound (d - c) y hy
    rw [dist_eq_norm] at hd
    have h1 : |N d - N c| ≤ ((n + 1 : ℝ) * M_ab ^ n) * ‖d - c‖ :=
      hsub.trans (supNormIcc_le hab.le hdiff)
    calc |N d - N c| ≤ ((n + 1 : ℝ) * M_ab ^ n) * ‖d - c‖ := h1
      _ < L * (ε / L) := by
          have hnn : 0 ≤ (n + 1 : ℝ) * M_ab ^ n := by positivity
          nlinarith [norm_nonneg (d - c)]
      _ = ε := mul_div_cancel₀ ε hL.ne'
  -- On the compact unit sphere `{c | ‖c‖ = 1}`, `N c > 0`, hence `N c ≥ μ > 0`.
  have hN_pos_sphere : ∀ c ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1, 0 < N c := by
    intro c hc
    have hc1 : ‖c‖ = 1 := by simpa using hc
    have hc0 : c ≠ 0 := by intro h; rw [h, norm_zero] at hc1; norm_num at hc1
    by_contra hle
    have hN0 : N c = 0 := le_antisymm (not_lt.1 hle)
      (supNormIcc_nonneg hab.le (polyOfVec c).continuous.continuousOn)
    have hvan : ∀ y ∈ Set.Icc a b, (polyOfVec c).eval y = 0 := fun y hy => by
      have h1 := abs_le_supNormIcc (polyOfVec c).continuous.continuousOn hy
      rw [show supNormIcc a b (fun y => (polyOfVec c).eval y) = 0 from hN0] at h1
      exact abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _))
    have hpoly0 : polyOfVec c = 0 := by
      by_contra hne
      let pts : Fin (n + 1) → ℝ := fun i => a + (i.1 : ℝ) / ((n + 1 : ℝ)) * (b - a)
      have hpts_inj : Function.Injective pts := fun i j hij => by
        have hba : (0 : ℝ) < b - a := by linarith
        have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
        have h1 : (i.1 : ℝ) = (j.1 : ℝ) := by
          simp only [pts] at hij
          have h2 : (i.1 : ℝ) / (n + 1 : ℝ) = (j.1 : ℝ) / (n + 1 : ℝ) :=
            mul_right_cancel₀ hba.ne' (add_left_cancel hij)
          exact (div_left_inj₀ hn1.ne').1 h2
        exact Fin.ext (Nat.cast_injective h1)
      have hroots : Finset.univ.image pts ⊆ (polyOfVec c).roots.toFinset := by
        intro y hy
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hy
        have hmem : pts i ∈ Set.Icc a b := by
          have hnn : (0 : ℝ) ≤ (i.1 : ℝ) / (n + 1 : ℝ) := by positivity
          have hle1 : (i.1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
            rw [div_le_one (by positivity)]
            exact_mod_cast (Nat.le_of_lt_succ i.2).trans (Nat.le_succ n)
          exact ⟨by simp only [pts]; nlinarith, by simp only [pts]; nlinarith⟩
        rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, hvan (pts i) hmem]
      have hcard1 : (Finset.univ.image pts).card = n + 1 := by
        rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
      have hcard2 : (polyOfVec c).roots.toFinset.card ≤ (polyOfVec c).natDegree :=
        (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
      have hdeg := natDegree_polyOfVec_le c
      have hle' := Finset.card_le_card hroots
      omega
    apply hc0
    funext i
    have hci := congrArg (fun p : ℝ[X] => p.coeff i.1) hpoly0
    simp only [polyOfVec, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hci
    rw [Finset.sum_eq_single i] at hci
    · simpa using hci
    · intro j _ hji
      simp [Fin.val_ne_of_ne hji.symm]
    · intro hnot; exact absurd (mem_univ i) hnot
  have hsphere_ne : (Metric.sphere (0 : Fin (n + 1) → ℝ) 1).Nonempty := by
    refine ⟨fun _ => 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_def]
    simp [Finset.sup_const Finset.univ_nonempty]
  obtain ⟨c_min, hc_min_mem, hc_min⟩ :=
    (isCompact_sphere (0 : Fin (n + 1) → ℝ) 1).exists_isMinOn hsphere_ne hN_cont.continuousOn
  let μ : ℝ := N c_min
  have hμ_pos : 0 < μ := hN_pos_sphere c_min hc_min_mem
  have hN_coerc : ∀ c : Fin (n + 1) → ℝ, μ * ‖c‖ ≤ N c := by
    intro c
    by_cases hc0 : c = 0
    · simp [hc0, N, polyOfVec, supNormIcc_nonneg hab.le continuousOn_const]
    · have hcn : 0 < ‖c‖ := norm_pos_iff.2 hc0
      have hmem : (‖c‖⁻¹ • c) ∈ Metric.sphere (0 : Fin (n + 1) → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.2 hcn), inv_mul_cancel₀ hcn.ne']
      have hle : μ ≤ N (‖c‖⁻¹ • c) := hc_min hmem
      have hscale : N (‖c‖⁻¹ • c) = ‖c‖⁻¹ * N c := by
        have h1 : N (‖c‖⁻¹ • c) ≤ ‖c‖⁻¹ * N c := by
          refine supNormIcc_le hab.le fun z hz => ?_
          rw [polyOfVec_eval_smul, abs_mul, abs_of_pos (inv_pos.2 hcn)]
          exact mul_le_mul_of_nonneg_left
            (abs_le_supNormIcc (polyOfVec c).continuous.continuousOn hz) (inv_pos.2 hcn).le
        have h2 : ‖c‖⁻¹ * N c ≤ N (‖c‖⁻¹ • c) := by
          obtain ⟨z, hz, hz_eq⟩ := exists_abs_eq_supNormIcc hab.le
            (polyOfVec c).continuous.continuousOn
          simp only [N]
          rw [← hz_eq]
          have h3 := abs_le_supNormIcc (polyOfVec (‖c‖⁻¹ • c)).continuous.continuousOn hz
          rw [polyOfVec_eval_smul, abs_mul, abs_of_pos (inv_pos.2 hcn)] at h3
          exact h3
        exact le_antisymm h1 h2
      rw [hscale] at hle
      have hmul := mul_le_mul_of_nonneg_right hle hcn.le
      rwa [mul_right_comm, inv_mul_cancel₀ hcn.ne', one_mul] at hmul
  -- Minimize `err c = supNormIcc a b (f - polyOfVec c)` on a sufficiently large closed ball.
  let err : (Fin (n + 1) → ℝ) → ℝ := fun c => supNormIcc a b (fun y => f y - (polyOfVec c).eval y)
  have herr_cont : Continuous err := by
    rw [Metric.continuous_iff]
    intro c ε hε
    obtain ⟨δ, hδ, hN_lt⟩ := Metric.continuous_iff.1 hN_cont 0 ε hε
    refine ⟨δ, hδ, fun d hd => ?_⟩
    rw [Real.dist_eq]
    have hfd : ContinuousOn (fun y => f y - (polyOfVec d).eval y) (Set.Icc a b) :=
      hf.sub (polyOfVec d).continuous.continuousOn
    have hfc : ContinuousOn (fun y => f y - (polyOfVec c).eval y) (Set.Icc a b) :=
      hf.sub (polyOfVec c).continuous.continuousOn
    have hsub := supNormIcc_sub_le hab.le hfd hfc
    have hdiff : (fun y => (f y - (polyOfVec d).eval y) - (f y - (polyOfVec c).eval y)) =
        (fun y => -((polyOfVec (d - c)).eval y)) := by
      funext y
      have h1 := polyOfVec_eval_add (d - c) c y
      rw [sub_add_cancel] at h1
      linarith
    have hNdc : supNormIcc a b (fun y => -((polyOfVec (d - c)).eval y)) = N (d - c) := by
      simp only [supNormIcc, N, abs_neg]
    rw [hdiff, hNdc] at hsub
    have hN0 : N 0 = 0 := by
      refine le_antisymm (supNormIcc_le hab.le fun y _ => by simp [polyOfVec])
        (supNormIcc_nonneg hab.le (polyOfVec 0).continuous.continuousOn)
    have hlt := hN_lt (d - c) (by simpa [dist_eq_norm] using hd)
    rw [Real.dist_eq, hN0, sub_zero,
      abs_of_nonneg (supNormIcc_nonneg hab.le (polyOfVec (d - c)).continuous.continuousOn)] at hlt
    exact lt_of_le_of_lt hsub hlt
  let R : ℝ := 2 * err 0 / μ + 1
  have hR_pos : 0 < R := by
    have h0 : 0 ≤ err 0 := supNormIcc_nonneg hab.le (hf.sub (polyOfVec 0).continuous.continuousOn)
    positivity
  have hball_ne : (Metric.closedBall (0 : Fin (n + 1) → ℝ) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  obtain ⟨c_opt, hc_opt_mem, hc_opt⟩ :=
    (isCompact_closedBall (0 : Fin (n + 1) → ℝ) R).exists_isMinOn hball_ne herr_cont.continuousOn
  refine ⟨polyOfVec c_opt, natDegree_polyOfVec_le c_opt, fun q hq => ?_⟩
  let cq : Fin (n + 1) → ℝ := fun i => q.coeff i.1
  have hcq_eq : polyOfVec cq = q := polyOfVec_eq_self hq
  rw [← hcq_eq]
  change err c_opt ≤ err cq
  by_cases hmem : cq ∈ Metric.closedBall (0 : Fin (n + 1) → ℝ) R
  · exact hc_opt hmem
  · have hnorm_gt : R < ‖cq‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmem
    have herr0_ge : err c_opt ≤ err 0 := hc_opt (Metric.mem_closedBall_self hR_pos.le)
    have htri : N cq ≤ err cq + err 0 := by
      have hfcq : ContinuousOn (fun y => f y - (polyOfVec cq).eval y) (Set.Icc a b) :=
        hf.sub (polyOfVec cq).continuous.continuousOn
      have hf0 : ContinuousOn (fun y => f y - (polyOfVec (0 : Fin (n + 1) → ℝ)).eval y)
          (Set.Icc a b) := hf.sub (polyOfVec (0 : Fin (n + 1) → ℝ)).continuous.continuousOn
      refine supNormIcc_le hab.le fun y hy => ?_
      have h1 : |(polyOfVec cq).eval y| ≤
          |f y - (polyOfVec cq).eval y| + |f y - (polyOfVec (0 : Fin (n + 1) → ℝ)).eval y| := by
        have h0 : (polyOfVec (0 : Fin (n + 1) → ℝ)).eval y = 0 := by simp [polyOfVec]
        rw [h0, sub_zero]
        have := abs_add_le (f y) ((polyOfVec cq).eval y - f y)
        rw [add_sub_cancel, abs_sub_comm] at this
        linarith
      linarith [abs_le_supNormIcc hfcq hy, abs_le_supNormIcc hf0 hy]
    have hco := hN_coerc cq
    have hμR : 2 * err 0 < μ * R := by
      simp only [R]
      rw [mul_add, mul_div_cancel₀ _ hμ_pos.ne']
      linarith
    have hμc : μ * R < μ * ‖cq‖ := mul_lt_mul_of_pos_left hnorm_gt hμ_pos
    linarith

open Classical in
/-- Greedy construction of leftmost alternating extreme points of `e` on `[a, b]`. -/
private noncomputable def greedyAlt (e : ℝ → ℝ) (a b E : ℝ) : ℕ → Option (ℝ × ℝ)
  | 0 =>
      let t₀ := sInf {y ∈ Set.Icc a b | |e y| = E}
      some (t₀, if e t₀ = E then 1 else -1)
  | j + 1 =>
      match greedyAlt e a b E j with
      | none => none
      | some (t, s) =>
          let A := {y ∈ Set.Icc a b | t < y ∧ e y = -s * E}
          if A.Nonempty then some (sInf A, -s) else none

open Classical in
/-- **Existence and equioscillation of the best approximation** (ATAP Theorem 10.1): a continuous
function `f` on `[a, b]` (`a < b`) has a polynomial `p` of degree `≤ n` that equioscillates with
`f` at `n + 2` points of `[a, b]`. -/
theorem exists_equioscillates_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (n : ℕ) :
    ∃ (p : ℝ[X]) (E σ : ℝ) (x : ℕ → ℝ),
      MathlibExt.Analysis.Approximation.Equioscillation.Equioscillates f a b n p E σ x := by
  obtain ⟨p, hp_deg, hp_opt⟩ := exists_best_poly_approx hab hf n
  let e : ℝ → ℝ := fun y => f y - p.eval y
  have he_cont : ContinuousOn e (Set.Icc a b) := hf.sub p.continuous.continuousOn
  let E : ℝ := supNormIcc a b e
  have hE_nn : 0 ≤ E := supNormIcc_nonneg hab.le he_cont
  have he_le : ∀ y ∈ Set.Icc a b, |e y| ≤ E := fun y hy => abs_le_supNormIcc he_cont hy
  -- Case `E = 0`: any `n + 2` strictly increasing points in `[a, b]` witness equioscillation.
  rcases eq_or_lt_of_le hE_nn with hE0 | hE_pos
  · have hE0' : E = 0 := hE0.symm
    let x : ℕ → ℝ := fun i => a + (i : ℝ) / ((n + 1 : ℝ)) * (b - a)
    refine ⟨p, 0, 1, x, Or.inl rfl, hp_deg, ?_, ?_, ?_, ?_⟩
    · intro i hi j hj hij
      have hba : (0 : ℝ) < b - a := by linarith
      have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      simp only [x]
      have hlt : (i : ℝ) / (n + 1 : ℝ) < (j : ℝ) / (n + 1 : ℝ) :=
        div_lt_div_of_pos_right (Nat.cast_lt.2 hij) hn1
      nlinarith
    · intro i hi
      have hle : i ≤ n + 1 := (Set.mem_Icc.1 hi).2
      have hdiv_nn : (0 : ℝ) ≤ (i : ℝ) / (n + 1 : ℝ) := by positivity
      have hdiv_le : (i : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast hle
      exact ⟨by simp only [x]; nlinarith, by simp only [x]; nlinarith⟩
    · intro i hi
      have hmem : x i ∈ Set.Icc a b := by
        have hle : i ≤ n + 1 := (Set.mem_Icc.1 hi).2
        have hdiv_nn : (0 : ℝ) ≤ (i : ℝ) / (n + 1 : ℝ) := by positivity
        have hdiv_le : (i : ℝ) / (n + 1 : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hle
        exact ⟨by simp only [x]; nlinarith, by simp only [x]; nlinarith⟩
      have habs : |e (x i)| ≤ 0 := hE0' ▸ he_le (x i) hmem
      have hze : e (x i) = 0 := abs_eq_zero.1 (le_antisymm habs (abs_nonneg _))
      simpa [e] using hze
    · intro y hy; exact hE0' ▸ he_le y hy
  -- Case `E > 0`: run `greedyAlt e a b E` and show it cannot stop before index `n + 1`.
  have huc : UniformContinuousOn e (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous he_cont
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ_pos, hδ⟩ := huc E hE_pos
  have hK_closed : IsClosed {y ∈ Set.Icc a b | |e y| = E} := by
    have h1 : {y ∈ Set.Icc a b | |e y| = E} =
        Set.Icc a b ∩ (fun y => |e y|) ⁻¹' {E} := rfl
    rw [h1]
    exact he_cont.abs.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hK_ne : {y ∈ Set.Icc a b | |e y| = E}.Nonempty := by
    obtain ⟨y, hy, hye⟩ := exists_abs_eq_supNormIcc hab.le he_cont
    exact ⟨y, hy, hye⟩
  have hK_bdd : BddBelow {y ∈ Set.Icc a b | |e y| = E} := ⟨a, fun _ hy => hy.1.1⟩
  let s₀ : ℝ := if e (sInf {y ∈ Set.Icc a b | |e y| = E}) = E then 1 else -1
  have hs₀_sign : s₀ = 1 ∨ s₀ = -1 := by
    simp only [s₀]; split_ifs <;> simp
  -- Core invariant of `greedyAlt e a b E`.
  have hinv : ∀ j : ℕ, ∀ t s : ℝ, greedyAlt e a b E j = some (t, s) →
      t ∈ Set.Icc a b ∧ s = s₀ * (-1 : ℝ) ^ j ∧ e t = s * E := by
    intro j
    induction j with
    | zero =>
        intro t s h
        simp only [greedyAlt, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have hmem := hK_closed.csInf_mem hK_ne hK_bdd
        refine ⟨hmem.1, by simp [s₀], ?_⟩
        rcases eq_or_eq_neg_of_abs_eq hmem.2 with hpos | hneg
        · simp only [hpos, ↓reduceIte, one_mul]
        · have hne : (-E : ℝ) ≠ E := by linarith
          simp only [hneg, hne, ↓reduceIte, neg_one_mul]
    | succ j ih =>
        intro t s h
        simp only [greedyAlt] at h
        cases hprev : greedyAlt e a b E j with
        | none => simp [hprev] at h
        | some pair =>
            rcases pair with ⟨t', s'⟩
            simp only [hprev] at h
            obtain ⟨ht'_mem, hs'_eq, het'⟩ := ih t' s' hprev
            by_cases hAne : {y ∈ Set.Icc a b | t' < y ∧ e y = -s' * E}.Nonempty
            · simp only [hAne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              let A := {y ∈ Set.Icc a b | t' < y ∧ e y = -s' * E}
              have hA_eq : A = {y ∈ Set.Icc a b | t' + δ ≤ y ∧ e y = -s' * E} := by
                ext y
                simp only [A, Set.mem_ofPred_eq]
                constructor
                · rintro ⟨hy, hlt, hey⟩
                  refine ⟨hy, ?_, hey⟩
                  by_contra hltδ
                  have hdist : dist y t' < δ := by
                    rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
                  have hde := hδ y hy t' ht'_mem hdist
                  rw [Real.dist_eq, hey, het'] at hde
                  have hs'1 : |s'| = 1 := by
                    rw [hs'_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
                    rcases hs₀_sign with h1 | h1 <;> simp [h1]
                  have h2E : |-s' * E - s' * E| = 2 * E := by
                    rw [show -s' * E - s' * E = -(2 * s' * E) by ring, abs_neg, abs_mul, abs_mul,
                      abs_of_pos (by norm_num : (0 : ℝ) < 2), hs'1, mul_one, abs_of_pos hE_pos]
                  linarith
                · rintro ⟨hy, hle, hey⟩
                  exact ⟨hy, by linarith, hey⟩
              have hA_closed : IsClosed A := by
                rw [hA_eq]
                have hsub : {y ∈ Set.Icc a b | t' + δ ≤ y ∧ e y = -s' * E} =
                    (Set.Icc a b ∩ Set.Ici (t' + δ)) ∩ e ⁻¹' {-s' * E} := by
                  ext y; simp [and_assoc]
                rw [hsub]
                exact (he_cont.mono Set.inter_subset_left).preimage_isClosed_of_isClosed
                  (isClosed_Icc.inter isClosed_Ici) isClosed_singleton
              have hA_bdd : BddBelow A := ⟨a, fun _ hy => hy.1.1⟩
              have hmem := hA_closed.csInf_mem hAne hA_bdd
              refine ⟨hmem.1, ?_, hmem.2.2⟩
              rw [hs'_eq, pow_succ]; ring
            · simp only [hAne, ↓reduceIte, reduceCtorEq] at h
  have hstep_lt : ∀ j : ℕ, ∀ t₁ s₁ t₂ s₂ : ℝ,
      greedyAlt e a b E j = some (t₁, s₁) → greedyAlt e a b E (j + 1) = some (t₂, s₂) →
      t₁ < t₂ ∧ (∀ y ∈ Set.Icc a b, t₁ < y → y < t₂ → e y ≠ -s₁ * E) := by
    intro j t₁ s₁ t₂ s₂ h1 h2
    simp only [greedyAlt, h1] at h2
    by_cases hAne : {y ∈ Set.Icc a b | t₁ < y ∧ e y = -s₁ * E}.Nonempty
    · simp only [hAne, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h2
      rcases h2 with ⟨rfl, rfl⟩
      obtain ⟨ht₁_mem, hs₁_eq, het₁⟩ := hinv j t₁ s₁ h1
      let A := {y ∈ Set.Icc a b | t₁ < y ∧ e y = -s₁ * E}
      have hA_eq : A = {y ∈ Set.Icc a b | t₁ + δ ≤ y ∧ e y = -s₁ * E} := by
        ext y
        simp only [A, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hy, hlt, hey⟩
          refine ⟨hy, ?_, hey⟩
          by_contra hltδ
          have hdist : dist y t₁ < δ := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith
          have hde := hδ y hy t₁ ht₁_mem hdist
          rw [Real.dist_eq, hey, het₁] at hde
          have hs₁1 : |s₁| = 1 := by
            rw [hs₁_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
            rcases hs₀_sign with h' | h' <;> simp [h']
          have h2E : |-s₁ * E - s₁ * E| = 2 * E := by
            rw [show -s₁ * E - s₁ * E = -(2 * s₁ * E) by ring, abs_neg, abs_mul, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 2), hs₁1, mul_one, abs_of_pos hE_pos]
          linarith
        · rintro ⟨hy, hle, hey⟩; exact ⟨hy, by linarith, hey⟩
      have hA_closed : IsClosed A := by
        rw [hA_eq]
        have hsub : {y ∈ Set.Icc a b | t₁ + δ ≤ y ∧ e y = -s₁ * E} =
            (Set.Icc a b ∩ Set.Ici (t₁ + δ)) ∩ e ⁻¹' {-s₁ * E} := by
          ext y; simp [and_assoc]
        rw [hsub]
        exact (he_cont.mono Set.inter_subset_left).preimage_isClosed_of_isClosed
          (isClosed_Icc.inter isClosed_Ici) isClosed_singleton
      have hA_bdd : BddBelow A := ⟨a, fun _ hy => hy.1.1⟩
      have hmem := hA_closed.csInf_mem hAne hA_bdd
      refine ⟨hmem.2.1, fun y hy hlt1 hlt2 hey => ?_⟩
      exact not_le_of_gt hlt2 (csInf_le hA_bdd ⟨hy, hlt1, hey⟩)
    · simp only [hAne, ↓reduceIte, reduceCtorEq] at h2
  -- Either `greedyAlt` reaches `n + 1` (giving `n + 2` equioscillating points), or stops earlier.
  by_cases hreach : (greedyAlt e a b E (n + 1)).isSome
  · have hall : ∀ j ≤ n + 1, ∃ pair, greedyAlt e a b E j = some pair := by
      intro j hj
      by_contra hnone
      have hnone' : greedyAlt e a b E j = none := Option.eq_none_iff_forall_ne_some.2
        fun pair hp => hnone ⟨pair, hp⟩
      have hprop : ∀ m, greedyAlt e a b E (j + m) = none := by
        intro m
        induction m with
        | zero => simpa using hnone'
        | succ m ih => simp [greedyAlt, ih]
      have hnp := hprop (n + 1 - j)
      rw [Nat.add_sub_of_le hj] at hnp
      simp [hnp] at hreach
    let x : ℕ → ℝ := fun j => match greedyAlt e a b E j with
      | some (t, _) => t
      | none => a
    have hx_val : ∀ j ≤ n + 1, greedyAlt e a b E j = some (x j, s₀ * (-1 : ℝ) ^ j) := by
      intro j hj
      obtain ⟨⟨t, s⟩, hts⟩ := hall j hj
      obtain ⟨_, hs_eq, _⟩ := hinv j t s hts
      simp only [x, hts, hs_eq]
    refine ⟨p, E, s₀, x, hs₀_sign, hp_deg, ?_, ?_, ?_, he_le⟩
    · intro i hi j hj hij
      have hstep : ∀ k < n + 1, x k < x (k + 1) := fun k hk =>
        (hstep_lt k _ _ _ _ (hx_val k (by omega)) (hx_val (k + 1) (by omega))).1
      have hj_le : j ≤ n + 1 := (Set.mem_Icc.1 hj).2
      have hmono : ∀ d : ℕ, i + d + 1 ≤ n + 1 → x i < x (i + d + 1) := by
        intro d
        induction d with
        | zero => intro h; exact hstep i (by omega)
        | succ d ih =>
            intro h
            exact (ih (by omega)).trans (hstep (i + d + 1) (by omega))
      have hdj : i + (j - i - 1) + 1 = j := by omega
      rw [← hdj]
      exact hmono (j - i - 1) (by omega)
    · intro i hi
      exact (hinv i _ _ (hx_val i (Set.mem_Icc.1 hi).2)).1
    · intro i hi
      exact (hinv i _ _ (hx_val i (Set.mem_Icc.1 hi).2)).2.2
  · -- Contradiction: `greedyAlt` stops at some `k - 1 ≤ n`, yielding a strictly better polynomial!
    exfalso
    have hnone_n1 : greedyAlt e a b E (n + 1) = none := by
      cases h : greedyAlt e a b E (n + 1) with
      | none => rfl
      | some _ => simp [h] at hreach
    -- Find the largest `m ≤ n` where `greedyAlt e a b E m` is `some`.
    have hex_stop : ∃ m ≤ n, (greedyAlt e a b E m).isSome ∧ greedyAlt e a b E (m + 1) = none := by
      have h0 : (greedyAlt e a b E 0).isSome := by simp [greedyAlt]
      have haux : ∀ d r : ℕ, n + 1 - r = d → r ≤ n → (greedyAlt e a b E r).isSome →
          ∃ m ≤ n, (greedyAlt e a b E m).isSome ∧ greedyAlt e a b E (m + 1) = none := by
        intro d
        induction d with
        | zero => intro r hrem hr; omega
        | succ d ih =>
            intro r hrem hr_le hr_some
            cases hnext : greedyAlt e a b E (r + 1) with
            | none => exact ⟨r, hr_le, hr_some, hnext⟩
            | some _ =>
                have hr1_le : r + 1 ≤ n := by
                  by_contra hgt
                  have : r + 1 = n + 1 := by omega
                  rw [this, hnone_n1] at hnext
                  simp at hnext
                exact ih (r + 1) (by omega) hr1_le (by simp [hnext])
      exact haux (n + 1) 0 (by omega) (Nat.zero_le n) h0
    obtain ⟨m, hm_le, hm_some, hm_stop⟩ := hex_stop
    have hall_m : ∀ j ≤ m, ∃ pair, greedyAlt e a b E j = some pair := by
      intro j hj
      by_contra hnone
      have hnone' : greedyAlt e a b E j = none := Option.eq_none_iff_forall_ne_some.2
        fun pair hp => hnone ⟨pair, hp⟩
      have hprop : ∀ r, greedyAlt e a b E (j + r) = none := by
        intro r
        induction r with
        | zero => simpa using hnone'
        | succ r ih => simp [greedyAlt, ih]
      have hmp := hprop (m - j)
      rw [Nat.add_sub_of_le hj] at hmp
      simp [hmp] at hm_some
    let t : ℕ → ℝ := fun j => match greedyAlt e a b E j with
      | some (x, _) => x
      | none => a
    let sg : ℕ → ℝ := fun j => s₀ * (-1 : ℝ) ^ j
    have ht_val : ∀ j ≤ m, greedyAlt e a b E j = some (t j, sg j) := by
      intro j hj
      obtain ⟨⟨x, s⟩, hxs⟩ := hall_m j hj
      obtain ⟨_, hs_eq, _⟩ := hinv j x s hxs
      simp only [t, sg, hxs, hs_eq]
    have ht_mem : ∀ j ≤ m, t j ∈ Set.Icc a b := fun j hj => (hinv j _ _ (ht_val j hj)).1
    have het : ∀ j ≤ m, e (t j) = sg j * E := fun j hj => (hinv j _ _ (ht_val j hj)).2.2
    have hsg_sq : ∀ j, sg j * sg j = 1 := fun j => by
      simp only [sg]
      have hs2 : s₀ * s₀ = 1 := by rcases hs₀_sign with h | h <;> rw [h] <;> norm_num
      calc s₀ * (-1 : ℝ) ^ j * (s₀ * (-1 : ℝ) ^ j)
          = (s₀ * s₀) * ((-1 : ℝ) * (-1 : ℝ)) ^ j := by rw [mul_pow]; ring
        _ = 1 := by rw [hs2]; norm_num
    have hsg_abs : ∀ j, |sg j| = 1 := fun j => by
      simp only [sg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      rcases hs₀_sign with h | h <;> simp [h]
    have ht_strict : ∀ j < m, t j < t (j + 1) := fun j hj =>
      (hstep_lt j _ _ _ _ (ht_val j (by omega)) (ht_val (j + 1) (by omega))).1
    have hgap_no_opp : ∀ j < m, ∀ y ∈ Set.Icc a b, t j < y → y < t (j + 1) →
        e y ≠ -sg j * E := fun j hj =>
      (hstep_lt j _ _ _ _ (ht_val j (by omega)) (ht_val (j + 1) (by omega))).2
    have htail_no_opp : ∀ y ∈ Set.Icc a b, t m < y → e y ≠ -sg m * E := by
      intro y hy hlt hey
      have h := hm_stop
      rw [greedyAlt, ht_val m le_rfl] at h
      simp only at h
      have hne : {y ∈ Set.Icc a b | t m < y ∧ e y = -sg m * E}.Nonempty := ⟨y, hy, hlt, hey⟩
      simp only [hne, ↓reduceIte, reduceCtorEq] at h
    -- Build separating points `z 0 < z 1 < … < z (m - 1)` in `(u j, t (j + 1))`.
    let B : ℕ → Set ℝ := fun j => {y ∈ Set.Icc a b | y ≤ t (j + 1) ∧ e y = sg j * E}
    have hB_closed : ∀ j < m, IsClosed (B j) := fun j _ => by
      have hsub : B j = (Set.Icc a b ∩ Set.Iic (t (j + 1))) ∩ e ⁻¹' {sg j * E} := by
        ext y; simp [B, and_assoc]
      rw [hsub]
      exact (he_cont.mono Set.inter_subset_left).preimage_isClosed_of_isClosed
        (isClosed_Icc.inter isClosed_Iic) isClosed_singleton
    have hB_ne : ∀ j < m, (B j).Nonempty := fun j hj =>
      ⟨t j, ht_mem j (by omega), (ht_strict j hj).le, het j (by omega)⟩
    have hB_bdd : ∀ j < m, BddAbove (B j) := fun j _ => ⟨t (j + 1), fun _ hy => hy.2.1⟩
    let u : ℕ → ℝ := fun j => sSup (B j)
    have hu_mem : ∀ j < m, u j ∈ B j := fun j hj =>
      (hB_closed j hj).csSup_mem (hB_ne j hj) (hB_bdd j hj)
    have hu_ge_t : ∀ j < m, t j ≤ u j := fun j hj =>
      le_csSup (hB_bdd j hj) ⟨ht_mem j (by omega), (ht_strict j hj).le, het j (by omega)⟩
    have hu_lt_t : ∀ j < m, u j < t (j + 1) := fun j hj => by
      have hle : u j ≤ t (j + 1) := (hu_mem j hj).2.1
      refine lt_of_le_of_ne hle fun heq => ?_
      have h1 : e (u j) = sg j * E := (hu_mem j hj).2.2
      have h2 : e (t (j + 1)) = -sg j * E := by
        rw [het (j + 1) (by omega)]; simp only [sg, pow_succ]; ring
      rw [heq] at h1
      have : 2 * sg j * E = 0 := by linarith
      have hsg0 : sg j = 0 := by nlinarith
      have := hsg_abs j
      rw [hsg0, abs_zero] at this
      norm_num at this
    let z : ℕ → ℝ := fun j => (u j + t (j + 1)) / 2
    have hz_gt_u : ∀ j < m, u j < z j := fun j hj => by simp only [z]; linarith [hu_lt_t j hj]
    have hz_lt_t : ∀ j < m, z j < t (j + 1) := fun j hj => by simp only [z]; linarith [hu_lt_t j hj]
    have hz_strict : ∀ j, j + 1 < m → z j < z (j + 1) := fun j hj =>
      (hz_lt_t j (by omega)).trans_le (hu_ge_t (j + 1) hj) |>.trans (hz_gt_u (j + 1) hj)
    -- Define the `m + 1` subintervals `[L j, R j]` covering `[a, b]` with `L 0 = a`, `R m = b`.
    let L : ℕ → ℝ := fun j => if j = 0 then a else z (j - 1)
    let R : ℕ → ℝ := fun j => if j = m then b else z j
    have hL_le_R : ∀ j ≤ m, L j ≤ R j := by
      intro j hj
      simp only [L, R]
      split_ifs with h0 hm1 hm2
      · exact hab.le
      · subst h0
        have h1 := (ht_mem 0 (Nat.zero_le m)).1
        have h2 := hu_ge_t 0 (by omega)
        have h3 := hz_gt_u 0 (by omega)
        linarith
      · rw [hm2]
        have h1 := hz_lt_t (m - 1) (by omega)
        have h2 : m - 1 + 1 = m := by omega
        rw [h2] at h1
        have h3 := (ht_mem m le_rfl).2
        linarith
      · have h1 := hz_strict (j - 1) (by omega)
        have h2 : j - 1 + 1 = j := by omega
        rw [h2] at h1
        exact h1.le
    have hLR_sub : ∀ j ≤ m, Set.Icc (L j) (R j) ⊆ Set.Icc a b := by
      intro j hj y hy
      have hLa : a ≤ L j := by
        simp only [L]
        split_ifs with h0
        · exact le_rfl
        · have h1 := (ht_mem (j - 1) (by omega)).1
          have h2 := hu_ge_t (j - 1) (by omega)
          have h3 := hz_gt_u (j - 1) (by omega)
          linarith
      have hRb : R j ≤ b := by
        simp only [R]
        split_ifs with hm'
        · exact le_rfl
        · have h1 := hz_lt_t j (by omega)
          have h2 := (ht_mem (j + 1) (by omega)).2
          linarith
      exact ⟨hLa.trans hy.1, hy.2.trans hRb⟩
    -- Key separation: on `[L j, R j]`, `e y ≠ -sg j * E`, and at each `z j`, `|e (z j)| < E`.
    have hno_opp : ∀ j ≤ m, ∀ y ∈ Set.Icc (L j) (R j), e y ≠ -sg j * E := by
      intro j hj y hy hey
      have hyab : y ∈ Set.Icc a b := hLR_sub j hj hy
      rcases lt_or_ge y (t j) with hlt | hge
      · rcases eq_or_ne j 0 with rfl | hj0
        · -- `y < t 0 = sInf K_ext`, contradicting `|e y| = E`.
          have habs : |e y| = E := by
            rw [hey, abs_mul, abs_neg, hsg_abs 0, one_mul, abs_of_pos hE_pos]
          have hle : t 0 ≤ y := csInf_le hK_bdd ⟨hyab, habs⟩
          linarith
        · -- `z (j - 1) ≤ y < t j`, contradicting `u (j - 1) = sSup B (j - 1)`.
          have hy_gt_u : u (j - 1) < y := by
            have hL_eq : L j = z (j - 1) := by simp [L, hj0]
            linarith [hy.1, hz_gt_u (j - 1) (by omega)]
          have hmemB : y ∈ B (j - 1) := by
            refine ⟨hyab, ?_, ?_⟩
            · have h1 : j - 1 + 1 = j := by omega
              rw [h1]; exact hlt.le
            · have h1 : sg (j - 1) = -sg j := by
                have hj1 : j = (j - 1) + 1 := by omega
                conv_rhs => rw [hj1]
                simp only [sg, pow_succ]; ring
              rw [h1]; linarith
          exact not_le_of_gt hy_gt_u (le_csSup (hB_bdd (j - 1) (by omega)) hmemB)
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · have h1 := het j hj
          have : 2 * sg j * E = 0 := by linarith
          have hsg0 : sg j = 0 := by nlinarith
          have := hsg_abs j; rw [hsg0, abs_zero] at this; norm_num at this
        · rcases eq_or_ne j m with rfl | hjm
          · exact htail_no_opp y hyab hgt hey
          · have hR_eq : R j = z j := by simp [R, hjm]
            have hlt_next : y < t (j + 1) := by linarith [hy.2, hz_lt_t j (by omega)]
            exact hgap_no_opp j (by omega) y hyab hgt hlt_next hey
    have hz_strict_lt : ∀ j < m, |e (z j)| < E := fun j hj => by
      have hRj : R j = z j := by simp only [R, show j ≠ m by omega, ↓reduceIte]
      have hLj1 : L (j + 1) = z j := by simp [L]
      have hz_mem_j : z j ∈ Set.Icc (L j) (R j) :=
        ⟨hRj ▸ hL_le_R j (by omega), hRj ▸ le_rfl⟩
      have hz_mem_j1 : z j ∈ Set.Icc (L (j + 1)) (R (j + 1)) :=
        ⟨hLj1 ▸ le_rfl, hLj1 ▸ hL_le_R (j + 1) (by omega)⟩
      have hz_mem : z j ∈ Set.Icc a b := hLR_sub j (by omega) hz_mem_j
      have hle := he_le (z j) hz_mem
      refine lt_of_le_of_ne hle fun heq => ?_
      have hne1 := hno_opp j (by omega) (z j) hz_mem_j
      have hne2 := hno_opp (j + 1) (by omega) (z j) hz_mem_j1
      have hsg_next : -sg (j + 1) = sg j := by simp only [sg, pow_succ]; ring
      rw [hsg_next] at hne2
      rcases eq_or_eq_neg_of_abs_eq heq with hpos | hneg
      · rcases hs₀_sign with hs | hs
        · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have : sg j = 1 := by simp [sg, hs, hr, ← two_mul, pow_mul]
            exact hne2 (by rw [this, one_mul]; exact hpos)
          · have : sg j = -1 := by simp [sg, hs, hr, pow_add, pow_mul]
            exact hne1 (by rw [this]; linarith)
        · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have : sg j = -1 := by simp [sg, hs, hr, ← two_mul, pow_mul]
            exact hne1 (by rw [this]; linarith)
          · have : sg j = 1 := by simp [sg, hs, hr, pow_add, pow_mul]
            exact hne2 (by rw [this, one_mul]; exact hpos)
      · rcases hs₀_sign with hs | hs
        · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have : sg j = 1 := by simp [sg, hs, hr, ← two_mul, pow_mul]
            exact hne1 (by rw [this]; linarith)
          · have : sg j = -1 := by simp [sg, hs, hr, pow_add, pow_mul]
            exact hne2 (by rw [this]; linarith)
        · rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have : sg j = -1 := by simp [sg, hs, hr, ← two_mul, pow_mul]
            exact hne2 (by rw [this]; linarith)
          · have : sg j = 1 := by simp [sg, hs, hr, pow_add, pow_mul]
            exact hne1 (by rw [this]; linarith)
    -- Construct the improving perturbation polynomial `q(x) = s₀ * (-1)^m * ∏_{j < m} (x - z j)`.
    let q : ℝ[X] := C (s₀ * (-1 : ℝ) ^ m) * ∏ j ∈ Finset.range m, (X - C (z j))
    have hq_deg : q.natDegree ≤ n := by
      have h1 : (∏ j ∈ Finset.range m, (X - C (z j))).natDegree ≤ m := by
        refine (natDegree_prod_le _ _).trans ?_
        simp
      exact (natDegree_C_mul_le _ _).trans (h1.trans hm_le)
    have hq_eval : ∀ y : ℝ, q.eval y = s₀ * (-1 : ℝ) ^ m * ∏ j ∈ Finset.range m, (y - z j) := by
      intro y; simp [q, eval_prod]
    have hz_mono : ∀ p₁ p₂, p₁ ≤ p₂ → p₂ < m → z p₁ ≤ z p₂ := by
      intro p₁ p₂ hp hp2
      have haux : ∀ d p₁ p₂, p₂ - p₁ = d → p₁ ≤ p₂ → p₂ < m → z p₁ ≤ z p₂ := by
        intro d
        induction d with
        | zero =>
            intro p₁ p₂ hd hle _
            obtain rfl : p₁ = p₂ := by omega
            exact le_rfl
        | succ d ih =>
            intro p₁ p₂ hd hle hlt
            exact (hz_strict p₁ (by omega)).le.trans (ih (p₁ + 1) p₂ (by omega) (by omega) hlt)
      exact haux (p₂ - p₁) p₁ p₂ rfl hp hp2
    have hq_sign : ∀ j ≤ m, ∀ y ∈ Set.Icc (L j) (R j),
        (∀ r < m, y ≠ z r) → 0 < sg j * q.eval y := by
      intro j hj y hy hne_z
      have hz_lt_y : ∀ r < j, z r < y := fun r hr => by
        have h1 : z r ≤ z (j - 1) := hz_mono r (j - 1) (by omega) (by omega)
        have hL_eq : L j = z (j - 1) := by simp only [L, show j ≠ 0 by omega, ↓reduceIte]
        have hle : z r ≤ y := h1.trans (hL_eq ▸ hy.1)
        exact lt_of_le_of_ne hle (hne_z r (by omega)).symm
      have hy_lt_z : ∀ r, j ≤ r → r < m → y < z r := fun r hjr hrm => by
        have h1 : z j ≤ z r := hz_mono j r hjr hrm
        have hR_eq : R j = z j := by simp only [R, show j ≠ m by omega, ↓reduceIte]
        have hle : y ≤ z r := (hR_eq ▸ hy.2).trans h1
        exact lt_of_le_of_ne hle (hne_z r hrm)
      rw [hq_eval]
      have hprod_sign : ∏ r ∈ Finset.range m, (y - z r) =
          (-1 : ℝ) ^ (m - j) * ∏ r ∈ Finset.range m, |y - z r| := by
        have hterm : ∀ r ∈ Finset.range m, y - z r =
            (if r < j then (1 : ℝ) else -1) * |y - z r| := fun r hr => by
          have hrm : r < m := Finset.mem_range.1 hr
          split_ifs with hlt
          · rw [one_mul, abs_of_pos (sub_pos.2 (hz_lt_y r hlt))]
          · rw [abs_of_neg (sub_neg.2 (hy_lt_z r (by omega) hrm))]; ring
        rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_ite,
          Finset.prod_const_one, one_mul, Finset.prod_const]
        congr 2
        have hcard : ((Finset.range m).filter (fun r => ¬ r < j)).card = m - j := by
          rw [← Finset.card_range (m - j)]
          refine Finset.card_bij (fun r _ => r - j) ?_ ?_ ?_
          · intro r hr
            simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢
            omega
          · intro r₁ hr₁ r₂ hr₂ h
            simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            exact ⟨j + k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), by omega⟩, by omega⟩
        exact hcard
      rw [hprod_sign]
      have hcoef : sg j * (s₀ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j)) = 1 := by
        simp only [sg]
        have hs02 : s₀ * s₀ = 1 := by rcases hs₀_sign with h | h <;> rw [h] <;> norm_num
        have hneg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j) = 1 := by
          rw [← pow_add, ← pow_add, show j + m + (m - j) = 2 * m by omega, pow_mul]
          norm_num
        calc s₀ * (-1 : ℝ) ^ j * (s₀ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j))
            = (s₀ * s₀) * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j)) := by ring
          _ = 1 := by rw [hs02, hneg, mul_one]
      have hpos_prod : 0 < ∏ r ∈ Finset.range m, |y - z r| :=
        Finset.prod_pos fun r hr => abs_pos.2 (sub_ne_zero.2 (hne_z r (Finset.mem_range.1 hr)))
      calc sg j * (s₀ * (-1 : ℝ) ^ m * ((-1 : ℝ) ^ (m - j) * ∏ r ∈ Finset.range m, |y - z r|))
          = (sg j * (s₀ * (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m - j))) *
              ∏ r ∈ Finset.range m, |y - z r| := by ring
        _ = ∏ r ∈ Finset.range m, |y - z r| := by rw [hcoef, one_mul]
        _ > 0 := hpos_prod
    -- Obtain a uniform margin `η > 0` such that `e` stays away from `-sg j * E` on `[L j, R j]`
    -- and `|e (z j)| ≤ E - 2η` for all `j < m`.
    have hη_each : ∀ j : Fin (m + 1), ∃ η > 0, ∀ y ∈ Set.Icc (L j.1) (R j.1),
        -sg j.1 * e y ≤ E - 2 * η := by
      intro j
      have hcont_j : ContinuousOn (fun y => -sg j.1 * e y) (Set.Icc (L j.1) (R j.1)) :=
        continuousOn_const.mul (he_cont.mono (hLR_sub j.1 (Nat.le_of_lt_succ j.2)))
      obtain ⟨y₀, hy₀, hmax⟩ := isCompact_Icc.exists_isMaxOn
        (Set.nonempty_Icc.2 (hL_le_R j.1 (Nat.le_of_lt_succ j.2))) hcont_j
      have hlt : -sg j.1 * e y₀ < E := by
        have hle : -sg j.1 * e y₀ ≤ E := by
          have habs := he_le y₀ (hLR_sub j.1 (Nat.le_of_lt_succ j.2) hy₀)
          have h1 : |-sg j.1 * e y₀| = |e y₀| := by
            rw [abs_mul, abs_neg, hsg_abs, one_mul]
          linarith [le_abs_self (-sg j.1 * e y₀)]
        refine lt_of_le_of_ne hle fun heq => hno_opp j.1 (Nat.le_of_lt_succ j.2) y₀ hy₀ ?_
        have hmul := congrArg (fun x => -sg j.1 * x) heq
        have h1 : -sg j.1 * (-sg j.1 * e y₀) = (sg j.1 * sg j.1) * e y₀ := by ring
        rw [h1, hsg_sq, one_mul] at hmul
        exact hmul
      refine ⟨(E - (-sg j.1 * e y₀)) / 2, by linarith, fun y hy => ?_⟩
      have hmy : -sg j.1 * e y ≤ -sg j.1 * e y₀ := hmax hy
      linarith
    choose η_fun hη_pos hη_le using hη_each
    let S_margins : Finset ℝ :=
      insert (E / 2)
        ((Finset.univ.image η_fun) ∪
          ((Finset.range m).image (fun j => (E - |e (z j)|) / 2)))
    have hS_pos : ∀ x ∈ S_margins, 0 < x := by
      intro x hx
      simp only [S_margins, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_range] at hx
      rcases hx with rfl | ⟨j, rfl⟩ | ⟨j, hj, rfl⟩
      · linarith
      · exact hη_pos j
      · linarith [hz_strict_lt j hj]
    let η : ℝ := S_margins.min' (Finset.insert_nonempty _ _)
    have hη_gt0 : 0 < η := hS_pos η (Finset.min'_mem _ _)
    have hη_le_E2 : η ≤ E / 2 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hη_opp : ∀ j ≤ m, ∀ y ∈ Set.Icc (L j) (R j), -sg j * e y ≤ E - 2 * η := by
      intro j hj y hy
      have hle : η ≤ η_fun ⟨j, Nat.lt_succ_of_le hj⟩ := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (mem_univ _))))
      linarith [hη_le ⟨j, Nat.lt_succ_of_le hj⟩ y hy]
    have hη_z : ∀ j < m, |e (z j)| ≤ E - 2 * η := by
      intro j hj
      have hle : η ≤ (E - |e (z j)|) / 2 := Finset.min'_le _ _
        (Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_range.2 hj))))
      linarith
    -- Every `y ∈ [a, b]` lies in some `[L j, R j]`.
    have hcover : ∀ y ∈ Set.Icc a b, ∃ j ≤ m, y ∈ Set.Icc (L j) (R j) := by
      intro y hy
      by_cases hlt : ∀ j < m, z j < y
      · refine ⟨m, le_rfl, ?_, by simp [R, hy.2]⟩
        simp only [L]
        split_ifs with hm0
        · exact hy.1
        · exact (hlt (m - 1) (by omega)).le
      · push Not at hlt
        let S_ge : Finset ℕ := (Finset.range m).filter (fun j => y ≤ z j)
        have hS_ne : S_ge.Nonempty := by
          obtain ⟨j, hj, hyz⟩ := hlt
          exact ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hyz⟩⟩
        let j₀ := S_ge.min' hS_ne
        have hj₀_mem := Finset.mem_filter.1 (Finset.min'_mem S_ge hS_ne)
        have hj₀_lt : j₀ < m := Finset.mem_range.1 hj₀_mem.1
        have hRj₀ : R j₀ = z j₀ := by simp only [R, show j₀ ≠ m by omega, ↓reduceIte]
        refine ⟨j₀, by omega, ?_, hRj₀ ▸ hj₀_mem.2⟩
        simp only [L]
        split_ifs with h0
        · exact hy.1
        · by_contra hgt
          have hle' : y ≤ z (j₀ - 1) := by linarith
          have hmin := Finset.min'_le S_ge (j₀ - 1)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hle'⟩)
          omega
    -- On `K_hi = {y ∈ [a, b] | E - η ≤ |e y|}`, `q` is nonzero and aligned with `e`.
    let K_hi : Set ℝ := {y ∈ Set.Icc a b | E - η ≤ |e y|}
    have hq_aligned : ∀ y ∈ K_hi, 0 < e y * q.eval y := by
      intro y ⟨hyab, hyhi⟩
      obtain ⟨j, hj, hyI⟩ := hcover y hyab
      have hne_z : ∀ r < m, y ≠ z r := by
        intro r hr heq
        rw [heq] at hyhi
        linarith [hη_z r hr]
      have hqs : 0 < sg j * q.eval y := hq_sign j hj y hyI hne_z
      have hes : 0 < sg j * e y := by
        have hopp := hη_opp j hj y hyI
        have h1 : |sg j * e y| = |e y| := by rw [abs_mul, hsg_abs, one_mul]
        rcases le_or_gt (sg j * e y) 0 with hle | hgt
        · rw [abs_of_nonpos hle] at h1
          linarith
        · exact hgt
      have hprod : 0 < (sg j * e y) * (sg j * q.eval y) := mul_pos hes hqs
      have hrew : (sg j * e y) * (sg j * q.eval y) = (sg j * sg j) * (e y * q.eval y) := by ring
      rw [hrew, hsg_sq, one_mul] at hprod
      exact hprod
    -- Bound `|q y| ≤ Q` on `[a, b]` and pick `ε > 0` small enough that `supNorm (e - ε q) < E`.
    let Q : ℝ := supNormIcc a b (fun y => q.eval y) + 1
    have hQ_pos : 0 < Q := by
      have := supNormIcc_nonneg hab.le q.continuous.continuousOn
      linarith
    have hq_le_Q : ∀ y ∈ Set.Icc a b, |q.eval y| ≤ Q := fun y hy => by
      linarith [abs_le_supNormIcc q.continuous.continuousOn hy]
    let ε : ℝ := η / (2 * Q)
    have hε_pos : 0 < ε := div_pos hη_gt0 (by positivity)
    have hεQ : ε * Q = η / 2 := by
      simp only [ε]; field_simp [hQ_pos.ne']
    have hstrict : ∀ y ∈ Set.Icc a b, |e y - ε * q.eval y| < E := by
      intro y hy
      by_cases hhi : E - η ≤ |e y|
      · have hal := hq_aligned y ⟨hy, hhi⟩
        have hq_ne : q.eval y ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hal; exact lt_irrefl 0 hal
        have hq_abs_pos : 0 < |q.eval y| := abs_pos.2 hq_ne
        have hεq_le : |ε * q.eval y| ≤ η / 2 := by
          rw [abs_mul, abs_of_pos hε_pos]
          calc ε * |q.eval y| ≤ ε * Q := mul_le_mul_of_nonneg_left (hq_le_Q y hy) hε_pos.le
            _ = η / 2 := hεQ
        have hεq_lt_e : |ε * q.eval y| < |e y| := by linarith
        have he_ne : e y ≠ 0 := by intro h0; rw [h0, zero_mul] at hal; exact lt_irrefl 0 hal
        have hsame : |e y - ε * q.eval y| = |e y| - |ε * q.eval y| := by
          rcases lt_or_gt_of_ne he_ne with hneg | hpos
          · have hqn : q.eval y < 0 := by nlinarith
            have hεqn : ε * q.eval y < 0 := mul_neg_of_pos_of_neg hε_pos hqn
            rw [abs_of_neg hneg, abs_of_neg hεqn] at hεq_lt_e ⊢
            rw [abs_of_neg (by linarith)]
            ring
          · have hqp : 0 < q.eval y := by nlinarith
            have hεqp : 0 < ε * q.eval y := mul_pos hε_pos hqp
            rw [abs_of_pos hpos, abs_of_pos hεqp] at hεq_lt_e ⊢
            rw [abs_of_pos (by linarith)]
        have hεq_pos : 0 < |ε * q.eval y| := by
          rw [abs_mul, abs_of_pos hε_pos]; exact mul_pos hε_pos hq_abs_pos
        linarith [he_le y hy]
      · have hlt : |e y| < E - η := not_le.1 hhi
        calc |e y - ε * q.eval y| ≤ |e y| + |ε * q.eval y| := abs_sub _ _
          _ ≤ |e y| + ε * Q := by
              rw [abs_mul, abs_of_pos hε_pos]
              linarith [mul_le_mul_of_nonneg_left (hq_le_Q y hy) hε_pos.le]
          _ < E := by linarith
    -- Contradict optimality of `p` using `p + C ε * q`.
    let p' : ℝ[X] := p + C ε * q
    have hp'_deg : p'.natDegree ≤ n :=
      (natDegree_add_le _ _).trans (max_le hp_deg ((natDegree_C_mul_le _ _).trans hq_deg))
    have hp'_cont : ContinuousOn (fun y => f y - p'.eval y) (Set.Icc a b) :=
      hf.sub p'.continuous.continuousOn
    obtain ⟨y_opt, hy_opt, hy_opt_eq⟩ := exists_abs_eq_supNormIcc hab.le hp'_cont
    have hlt_E : supNormIcc a b (fun y => f y - p'.eval y) < E := by
      rw [← hy_opt_eq]
      have heq : f y_opt - p'.eval y_opt = e y_opt - ε * q.eval y_opt := by
        simp only [p', e, eval_add, eval_mul, eval_C]; ring
      rw [heq]
      exact hstrict y_opt hy_opt
    exact not_lt_of_ge (hp_opt p' hp'_deg) hlt_E

end EquioscillationExistence

end MathlibExt.Analysis.Approximation.ChebyshevInterpolationWanted
