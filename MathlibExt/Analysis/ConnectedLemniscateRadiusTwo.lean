/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Connected Lemniscates Lie in a Disc of Radius Two (Pommerenke 1959; Erdős Problem #1046)

We prove Pommerenke's theorem (Ch. Pommerenke, *On some problems by Erdős, Herzog and Piranian*,
Michigan Math. J. 6 (1959), 221–225), resolving Erdős Problem #1046: if `f ∈ ℂ[x]` is monic and its
open unit lemniscate `E = {z : ℂ | ‖f.eval z‖ < 1}` is connected, then `E` is contained in the open
disc of radius `2` centered at the mean `c` of the zeros of `f`.

## Proof outline
1. Since `E` is nonempty and `f` is monic, `n = f.natDegree ≥ 1`, and `f` splits over `ℂ` into
   `∏ i : Fin n, (X - C (ζ i))`. Take the centroid `c = (∑ i, ζ i) / n`.
2. Suppose for contradiction that some `z₀ ∈ E` satisfies `2 ≤ ‖z₀ - c‖`. Since `E` is open, a small
   radial step yields `z₁ ∈ E` with `R = ‖z₁ - c‖ > 2`. Translating by `c` and rotating by
   `ω = (z₁ - c) / R` gives a connected set `E'` containing all shifted/rotated roots `w_i` (with
   `∑ w_i = 0`) and the real point `R > 2`.
3. Projecting onto the real axis gives a bounded interval `S = re '' E'` with endpoints
   `a = sInf S < b = sSup S`, `b ≥ R > 2`, containing all `x_i = (w_i).re` (with `∑ x_i = 0`).
   Because `|x - x_i| ≤ ‖z - w_i‖`, the real monic polynomial `g(x) = ∏ (x - x_i)` satisfies
   `|g(x)| ≤ 1` for all `x ∈ [a, b]`.
4. Setting `L = (b - a) / 2 > 0`, `m = (a + b) / 2`, `t_i = (x_i - m) / L ∈ [-1, 1]`, and
   `α_i = arccos(t_i)`, the polynomial
   `F(u) = (L / 2)^n ∏_i (1 - e^{i α_i} u)(1 - e^{-i α_i} u)` satisfies
   `‖F(u)‖ = |g(m + L u.re)| ≤ 1` on the unit circle `‖u‖ = 1`, hence `‖F(u)‖ ≤ 1` on the unit
   disc by the Maximum Modulus Principle (`Complex.norm_le_of_forall_mem_frontier_norm_le`).
5. Since `Re(1 - e^{± i α_i} u) > 0` for `‖u‖ < 1`, the explicit holomorphic `n`-th root
   `G(u) = (L / 2) exp(n⁻¹ ∑_i (Log(1 - e^{i α_i} u) + Log(1 - e^{-i α_i} u)))` satisfies
   `G(u)^n = F(u)`, `‖G(u)‖ ≤ 1` on `Metric.ball 0 1`, `G(0) = L / 2`, and `G'(0) = m`.
6. In particular `L ≤ 2`. If `L = 2` then `m = b - 2 > 0`, contradicting `Re(G(t)) ≤ 1` for small
   `t > 0`. If `L < 2`, the Schwarz Lemma (`Complex.norm_deriv_le_one_of_mapsTo_ball`) applied to
   the Möbius transform `H(u) = (G(u) - L/2) / (1 - (L/2) G(u))` gives `|m| ≤ 1 - L²/4`, whence
   `b = m + L ≤ 2 - (L - 2)²/4 ≤ 2`, contradicting `b > 2`.
-/

namespace MathlibExt.Analysis.ConnectedLemniscateRadiusTwo

open Complex Polynomial Set Filter Topology

/-- If `a ∈ (0, 1)` and `‖w‖ ≤ 1`, then the Möbius image `(w - a) / (1 - a w)` has norm `≤ 1`. -/
private lemma norm_mobius_le_one {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(w - (a : ℂ)) / (1 - (a : ℂ) * w)‖ ≤ 1 := by
  have hden_ne : (1 : ℂ) - (a : ℂ) * w ≠ 0 := by
    intro h0
    have hmul : (a : ℂ) * w = 1 := sub_eq_zero.mp h0 |>.symm
    have hnorm : ‖(a : ℂ) * w‖ = 1 := by rw [hmul, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha0] at hnorm
    nlinarith
  rw [norm_div, div_le_one (norm_pos_iff.mpr hden_ne)]
  have hsq : Complex.normSq (w - (a : ℂ)) ≤ Complex.normSq (1 - (a : ℂ) * w) := by
    have hdiff : Complex.normSq (1 - (a : ℂ) * w) - Complex.normSq (w - (a : ℂ)) =
        (1 - a ^ 2) * (1 - Complex.normSq w) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
        Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hnw : Complex.normSq w ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w]
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    nlinarith
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  exact hsq

/-- For `‖u‖ = 1` and `α : ℝ`, `(1 - e^{iα} u)(1 - e^{-iα} u) = 2 u (u.re - cos α)`. -/
private lemma unit_factor_eq (α : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    (1 - Complex.exp (Complex.I * (α : ℂ)) * u) *
      (1 - Complex.exp (-(Complex.I * (α : ℂ))) * u) =
      2 * u * ((u.re - Real.cos α : ℝ) : ℂ) := by
  have hmul_exp : Complex.exp (Complex.I * (α : ℂ)) *
      Complex.exp (-(Complex.I * (α : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hsum_exp : Complex.exp (Complex.I * (α : ℂ)) +
      Complex.exp (-(Complex.I * (α : ℂ))) = 2 * ((Real.cos α : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, neg_mul, mul_comm (α : ℂ) Complex.I]
    ring
  have hu_conj : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    simp
  have hu_add : u + starRingEnd ℂ u = 2 * (u.re : ℂ) := by
    simpa using Complex.add_conj u
  calc
    (1 - Complex.exp (Complex.I * (α : ℂ)) * u) *
        (1 - Complex.exp (-(Complex.I * (α : ℂ))) * u)
      = 1 - (Complex.exp (Complex.I * (α : ℂ)) +
          Complex.exp (-(Complex.I * (α : ℂ)))) * u +
          (Complex.exp (Complex.I * (α : ℂ)) *
            Complex.exp (-(Complex.I * (α : ℂ)))) * u ^ 2 := by ring
    _ = 1 - 2 * (Real.cos α : ℂ) * u + u ^ 2 := by rw [hsum_exp, hmul_exp, one_mul]
    _ = u * (u + starRingEnd ℂ u) - 2 * (Real.cos α : ℂ) * u := by
          rw [mul_add, hu_conj]; ring
    _ = u * (2 * (u.re : ℂ)) - 2 * (Real.cos α : ℂ) * u := by rw [hu_add]
    _ = 2 * u * ((u.re - Real.cos α : ℝ) : ℂ) := by push_cast; ring

/-- Core real-projection bound (Pommerenke 1959): if `x : Fin n → ℝ` (`n ≥ 1`) has sum `0`,
all `x i ∈ [a, b]`, and `|∏ i, (t - x i)| ≤ 1` for all `t ∈ [a, b]`, then `b ≤ 2`. -/
private lemma real_projection_upper_le_two {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hsum : ∑ i : Fin n, x i = 0) {a b : ℝ} (hab : a < b)
    (hx_mem : ∀ i : Fin n, x i ∈ Set.Icc a b)
    (hg_le : ∀ t ∈ Set.Icc a b, |∏ i : Fin n, (t - x i)| ≤ 1) : b ≤ 2 := by
  let L : ℝ := (b - a) / 2
  let m : ℝ := (a + b) / 2
  have hL_pos : 0 < L := by dsimp only [L]; linarith
  have hb_eq : b = m + L := by dsimp only [m, L]; ring
  let t : Fin n → ℝ := fun i => (x i - m) / L
  have ht_Icc : ∀ i : Fin n, t i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
    have h1 := (hx_mem i).1
    have h2 := (hx_mem i).2
    dsimp only [t, m, L]
    constructor
    · rw [le_div_iff₀ (by linarith : (0 : ℝ) < (b - a) / 2)]; linarith
    · rw [div_le_iff₀ (by linarith : (0 : ℝ) < (b - a) / 2)]; linarith
  let α : Fin n → ℝ := fun i => Real.arccos (t i)
  have hcos : ∀ i : Fin n, Real.cos (α i) = t i := fun i =>
    Real.cos_arccos (ht_Icc i).1 (ht_Icc i).2
  let c₁ : Fin n → ℂ := fun i => Complex.exp (Complex.I * (α i : ℂ))
  let c₂ : Fin n → ℂ := fun i => Complex.exp (-(Complex.I * (α i : ℂ)))
  have hc₁_norm : ∀ i : Fin n, ‖c₁ i‖ = 1 := fun i => by
    dsimp only [c₁]
    rw [mul_comm]
    exact Complex.norm_exp_ofReal_mul_I (α i)
  have hc₂_norm : ∀ i : Fin n, ‖c₂ i‖ = 1 := fun i => by
    dsimp only [c₂]
    have heq : -(Complex.I * (α i : ℂ)) = ((-α i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I (-α i)
  let F : ℂ → ℂ := fun u =>
    ((L / 2 : ℝ) : ℂ) ^ n * ∏ i : Fin n, (1 - c₁ i * u) * (1 - c₂ i * u)
  have hF_diff : Differentiable ℂ F := by
    refine Differentiable.const_mul ?_ _
    have hprod_d : ∀ s : Finset (Fin n),
        Differentiable ℂ (fun u => ∏ i ∈ s, (1 - c₁ i * u) * (1 - c₂ i * u)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        have hfun : (fun u => ∏ i ∈ insert a s, (1 - c₁ i * u) * (1 - c₂ i * u)) =
            fun u => ((1 - c₁ a * u) * (1 - c₂ a * u)) *
              ∏ i ∈ s, (1 - c₁ i * u) * (1 - c₂ i * u) := by
          funext u; exact Finset.prod_insert ha
        rw [hfun]
        have hfac : Differentiable ℂ (fun u => (1 - c₁ a * u) * (1 - c₂ a * u)) :=
          ((differentiable_const 1).sub ((differentiable_const (c₁ a)).mul differentiable_id)).mul
            ((differentiable_const 1).sub ((differentiable_const (c₂ a)).mul differentiable_id))
        exact hfac.mul ih
    exact hprod_d Finset.univ
  have hF_sphere : ∀ u ∈ Metric.sphere (0 : ℂ) 1, ‖F u‖ ≤ 1 := by
    intro u hu
    have hu1 : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using hu
    have hure : m + L * u.re ∈ Set.Icc a b := by
      have habs : |u.re| ≤ 1 := by
        calc
          |u.re| ≤ ‖u‖ := Complex.abs_re_le_norm u
          _ = 1 := hu1
      have h1 := (abs_le.mp habs).1
      have h2 := (abs_le.mp habs).2
      dsimp only [m, L]
      constructor <;> nlinarith
    have hnorm_fac : ∀ i : Fin n,
        ‖(1 - c₁ i * u) * (1 - c₂ i * u)‖ = 2 * |u.re - t i| := fun i => by
      rw [unit_factor_eq (α i) hu1, hcos i, norm_mul, norm_mul, norm_ofNat, hu1, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    have hnormF : ‖F u‖ = |∏ i : Fin n, ((m + L * u.re) - x i)| := by
      dsimp only [F]
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (half_pos hL_pos), norm_prod]
      simp_rw [hnorm_fac]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ← mul_assoc, ← mul_pow, show L / 2 * 2 = L by ring]
      have hLn : L ^ n = ∏ _i : Fin n, L := by simp
      rw [hLn, ← Finset.prod_mul_distrib, Finset.abs_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← abs_of_pos hL_pos, ← abs_mul, abs_of_pos hL_pos]
      congr 1
      dsimp only [t]
      field_simp [hL_pos.ne']
      ring
    rw [hnormF]
    exact hg_le (m + L * u.re) hure
  have hF_ball : ∀ u ∈ Metric.closedBall (0 : ℂ) 1, ‖F u‖ ≤ 1 := by
    intro u hu
    rw [← closure_ball (0 : ℂ) one_ne_zero] at hu
    have hfront : frontier (Metric.ball (0 : ℂ) 1) = Metric.sphere (0 : ℂ) 1 :=
      frontier_ball (0 : ℂ) one_ne_zero
    exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      hF_diff.diffContOnCl (by rwa [hfront]) hu
  have hslit₁ : ∀ i : Fin n, ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - c₁ i * u ∈ Complex.slitPlane := by
    intro i u hu
    have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    refine Or.inl ?_
    have hre : (c₁ i * u).re ≤ ‖c₁ i * u‖ := Complex.re_le_norm _
    rw [norm_mul, hc₁_norm i, one_mul] at hre
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  have hslit₂ : ∀ i : Fin n, ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - c₂ i * u ∈ Complex.slitPlane := by
    intro i u hu
    have hu1 : ‖u‖ < 1 := by simpa [Metric.mem_ball] using hu
    refine Or.inl ?_
    have hre : (c₂ i * u).re ≤ ‖c₂ i * u‖ := Complex.re_le_norm _
    rw [norm_mul, hc₂_norm i, one_mul] at hre
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  let E_sum : ℂ → ℂ := fun u =>
    ∑ i : Fin n, (Complex.log (1 - c₁ i * u) + Complex.log (1 - c₂ i * u))
  let G : ℂ → ℂ := fun u => ((L / 2 : ℝ) : ℂ) * Complex.exp (((n : ℂ)⁻¹) * E_sum u)
  have hG_pow : ∀ u ∈ Metric.ball (0 : ℂ) 1, G u ^ n = F u := by
    intro u hu
    dsimp only [G, F, E_sum]
    rw [mul_pow, ← Complex.exp_nat_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hn_ne, one_mul, Complex.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit₁ i u hu)),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit₂ i u hu))]
  have hG_norm : ∀ u ∈ Metric.ball (0 : ℂ) 1, ‖G u‖ ≤ 1 := by
    intro u hu
    have hpow : ‖G u‖ ^ n ≤ 1 := by
      rw [← norm_pow, hG_pow u hu]
      exact hF_ball u (Metric.ball_subset_closedBall hu)
    by_contra hgt
    push Not at hgt
    have hgt1 : 1 < ‖G u‖ ^ n := one_lt_pow₀ hgt hn.ne'
    linarith
  have hG0 : G 0 = ((L / 2 : ℝ) : ℂ) := by
    simp [G, E_sum]
  have hG_diff : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) := by
    intro u hu
    refine DifferentiableAt.differentiableWithinAt ?_
    refine DifferentiableAt.const_mul ?_ _
    refine DifferentiableAt.cexp ?_
    refine DifferentiableAt.const_mul ?_ _
    have hsum_d : DifferentiableAt ℂ E_sum u := by
      dsimp only [E_sum]
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
          DifferentiableAt ℂ
            (fun w => Complex.log (1 - c₁ i * w) + Complex.log (1 - c₂ i * w)) u := by
        intro i _
        have h1 : DifferentiableAt ℂ (fun w => 1 - c₁ i * w) u :=
          (differentiableAt_const 1).sub ((differentiableAt_const (c₁ i)).mul differentiableAt_id)
        have h2 : DifferentiableAt ℂ (fun w => 1 - c₂ i * w) u :=
          (differentiableAt_const 1).sub ((differentiableAt_const (c₂ i)).mul differentiableAt_id)
        exact ((Complex.hasDerivAt_log (hslit₁ i u hu)).differentiableAt.comp u h1).add
          ((Complex.hasDerivAt_log (hslit₂ i u hu)).differentiableAt.comp u h2)
      exact DifferentiableAt.fun_sum hterm
    exact hsum_d
  have hG_deriv0 : HasDerivAt G (m : ℂ) 0 := by
    have hterm0 : ∀ i : Fin n, HasDerivAt
        (fun w => Complex.log (1 - c₁ i * w) + Complex.log (1 - c₂ i * w))
        (-(c₁ i + c₂ i)) 0 := fun i => by
      have hl1 : HasDerivAt (fun w => 1 - c₁ i * w) (-c₁ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (c₁ i)).const_sub 1
      have hl2 : HasDerivAt (fun w => 1 - c₂ i * w) (-c₂ i) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (c₂ i)).const_sub 1
      have h10 : (1 : ℂ) - c₁ i * 0 ∈ Complex.slitPlane := by simp
      have h20 : (1 : ℂ) - c₂ i * 0 ∈ Complex.slitPlane := by simp
      have hd1 := (Complex.hasDerivAt_log h10).comp 0 hl1
      have hd2 := (Complex.hasDerivAt_log h20).comp 0 hl2
      have hsum_d := hd1.add hd2
      have hderiv_eq : (1 - c₁ i * 0)⁻¹ * -c₁ i + (1 - c₂ i * 0)⁻¹ * -c₂ i = -(c₁ i + c₂ i) := by
        simp; ring
      rwa [hderiv_eq] at hsum_d
    have hE0 : HasDerivAt E_sum (∑ i : Fin n, -(c₁ i + c₂ i)) 0 :=
      HasDerivAt.fun_sum fun i _ => hterm0 i
    have hE0_val : E_sum 0 = 0 := by simp [E_sum]
    have hcexp := (hE0.const_mul ((n : ℂ)⁻¹)).cexp.const_mul ((L / 2 : ℝ) : ℂ)
    have hval_sum : ∑ i : Fin n, -(c₁ i + c₂ i) = ((2 * (n : ℝ) * m / L : ℝ) : ℂ) := by
      have hterm_eq : ∀ i : Fin n, -(c₁ i + c₂ i) = ((-2 * t i : ℝ) : ℂ) := fun i => by
        dsimp only [c₁, c₂]
        have hsum_exp : Complex.exp (Complex.I * (α i : ℂ)) +
            Complex.exp (-(Complex.I * (α i : ℂ))) = 2 * ((Real.cos (α i) : ℝ) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos, neg_mul, mul_comm (α i : ℂ) Complex.I]
          ring
        rw [hsum_exp, hcos i]
        push_cast
        ring
      simp_rw [hterm_eq, ← Complex.ofReal_sum]
      congr 1
      have htsum : ∑ i : Fin n, -2 * t i = 2 * (n : ℝ) * m / L := by
        dsimp only [t]
        calc
          ∑ i : Fin n, -2 * ((x i - m) / L)
            = (-2 / L) * ∑ i : Fin n, (x i - m) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
          _ = (-2 / L) * (∑ i : Fin n, x i - (n : ℝ) * m) := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul]
          _ = 2 * (n : ℝ) * m / L := by rw [hsum]; ring
      exact htsum
    have hderiv_eq : ((L / 2 : ℝ) : ℂ) *
        (Complex.exp (((n : ℂ)⁻¹) * E_sum 0) * (((n : ℂ)⁻¹) * ∑ i : Fin n, -(c₁ i + c₂ i))) =
        (m : ℂ) := by
      rw [hE0_val, mul_zero, Complex.exp_zero, one_mul, hval_sum]
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hL_ne : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL_pos.ne'
      push_cast
      field_simp [hn_ne, hL_ne]
    rwa [hderiv_eq] at hcexp
  have hL_le_two : L ≤ 2 := by
    have h0 := hG_norm 0 (Metric.mem_ball_self zero_lt_one)
    rw [hG0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hL_pos)] at h0
    linarith
  by_contra hb_gt
  push Not at hb_gt
  rcases eq_or_lt_of_le hL_le_two with hL_eq | hL_lt
  · have hm_pos : 0 < m := by linarith
    have hG0_one : G 0 = 1 := by rw [hG0, hL_eq]; norm_num
    have htend : Tendsto (fun z : ℂ => (z - 0)⁻¹ • (G z - G 0)) (𝓝[≠] 0) (𝓝 (m : ℂ)) :=
      hasDerivAt_iff_tendsto_slope.mp hG_deriv0
    have hball_nhds : Metric.ball (m : ℂ) (m / 2) ∈ 𝓝 (m : ℂ) :=
      Metric.ball_mem_nhds _ (half_pos hm_pos)
    have hev := htend.eventually hball_nhds
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ_pos, hδ_spec⟩ := hev
    let r : ℝ := min (δ / 2) (1 / 2)
    have hr_pos : 0 < r := lt_min (half_pos hδ_pos) (by norm_num)
    have hr_lt_δ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hr_lt_one : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    have hmem_ball : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      simp [Metric.mem_ball, abs_of_pos hr_pos, hr_lt_one]
    have hdist_r : dist (r : ℂ) 0 < δ := by
      simpa [Real.norm_eq_abs, abs_of_pos hr_pos] using hr_lt_δ
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
    have hclose := hδ_spec hdist_r hr_ne
    rw [dist_eq_norm, sub_zero, smul_eq_mul, hG0_one] at hclose
    have hre_close : |(r⁻¹ * ((G r).re - 1)) - m| < m / 2 := by
      have hre_eq : ((r : ℂ)⁻¹ * (G r - 1) - (m : ℂ)).re = r⁻¹ * ((G r).re - 1) - m := by
        simp
      calc
        |r⁻¹ * ((G r).re - 1) - m| = |((r : ℂ)⁻¹ * (G r - 1) - (m : ℂ)).re| := by rw [hre_eq]
        _ ≤ ‖(r : ℂ)⁻¹ * (G r - 1) - (m : ℂ)‖ := Complex.abs_re_le_norm _
        _ < m / 2 := hclose
    have hre_gt : 1 < (G r).re := by
      have hlow : m / 2 < r⁻¹ * ((G r).re - 1) := by linarith [(abs_lt.mp hre_close).1]
      have hmul := mul_lt_mul_of_pos_left hlow hr_pos
      have hcancel : r * (r⁻¹ * ((G r).re - 1)) = (G r).re - 1 := by
        rw [← mul_assoc, mul_inv_cancel₀ hr_pos.ne', one_mul]
      linarith [mul_pos hr_pos (half_pos hm_pos)]
    have hle1 : (G r).re ≤ 1 := le_trans (Complex.re_le_norm (G r)) (hG_norm (r : ℂ) hmem_ball)
    linarith
  · let a₀ : ℝ := L / 2
    have ha₀_pos : 0 < a₀ := half_pos hL_pos
    have ha₀_lt : a₀ < 1 := by dsimp only [a₀]; linarith
    let H : ℂ → ℂ := fun u => (G u - (a₀ : ℂ)) / (1 - (a₀ : ℂ) * G u)
    have hden_ne : ∀ u ∈ Metric.ball (0 : ℂ) 1, 1 - (a₀ : ℂ) * G u ≠ 0 := fun u hu h0 => by
      have hmul : (a₀ : ℂ) * G u = 1 := (sub_eq_zero.mp h0).symm
      have hnorm : ‖(a₀ : ℂ) * G u‖ = 1 := by rw [hmul, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha₀_pos] at hnorm
      have hgu := hG_norm u hu
      nlinarith
    have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) := by
      intro u hu
      exact ((hG_diff u hu).sub (differentiableWithinAt_const _)).div
        ((differentiableWithinAt_const 1).sub ((differentiableWithinAt_const _).mul (hG_diff u hu)))
        (hden_ne u hu)
    have hH0 : H 0 = 0 := by simp [H, hG0, a₀]
    have hH_maps : Set.MapsTo H (Metric.ball (0 : ℂ) 1) (Metric.closedBall (H 0) 1) := by
      intro u hu
      rw [hH0, Metric.mem_closedBall, dist_zero_right]
      exact norm_mobius_le_one ha₀_pos.le ha₀_lt (hG_norm u hu)
    have hH_deriv0 : HasDerivAt H ((m / (1 - a₀ ^ 2) : ℝ) : ℂ) 0 := by
      have hnum : HasDerivAt (fun u => G u - (a₀ : ℂ)) (m : ℂ) 0 := hG_deriv0.sub_const _
      have hden : HasDerivAt (fun u => 1 - (a₀ : ℂ) * G u) (-(a₀ : ℂ) * (m : ℂ)) 0 := by
        simpa using (hG_deriv0.const_mul (a₀ : ℂ)).const_sub 1
      have hq := hnum.div hden (hden_ne 0 (Metric.mem_ball_self zero_lt_one))
      have hval : ((m : ℂ) * (1 - (a₀ : ℂ) * G 0) - (G 0 - (a₀ : ℂ)) * (-(a₀ : ℂ) * (m : ℂ))) /
          (1 - (a₀ : ℂ) * G 0) ^ 2 = ((m / (1 - a₀ ^ 2) : ℝ) : ℂ) := by
        rw [hG0]
        have h1 : (1 : ℂ) - (a₀ : ℂ) ^ 2 ≠ 0 := by
          have hr : (1 : ℝ) - a₀ ^ 2 ≠ 0 := by nlinarith
          exact_mod_cast hr
        change ((m : ℂ) * (1 - (a₀ : ℂ) * (a₀ : ℂ)) -
            ((a₀ : ℂ) - (a₀ : ℂ)) * (-(a₀ : ℂ) * (m : ℂ))) /
            (1 - (a₀ : ℂ) * (a₀ : ℂ)) ^ 2 = ((m / (1 - a₀ ^ 2) : ℝ) : ℂ)
        push_cast
        have hnum_eq : (m : ℂ) * (1 - (a₀ : ℂ) * (a₀ : ℂ)) -
            ((a₀ : ℂ) - (a₀ : ℂ)) * (-(a₀ : ℂ) * (m : ℂ)) = (m : ℂ) * (1 - (a₀ : ℂ) ^ 2) := by
          ring
        have hden_eq : (1 - (a₀ : ℂ) * (a₀ : ℂ)) ^ 2 = (1 - (a₀ : ℂ) ^ 2) * (1 - (a₀ : ℂ) ^ 2) := by
          ring
        rw [hnum_eq, hden_eq, mul_div_mul_right _ _ h1]
      rwa [hval] at hq
    have hschwarz : ‖deriv H 0‖ ≤ 1 :=
      Complex.norm_deriv_le_one_of_mapsTo_ball hH_diff hH_maps zero_lt_one
    rw [hH_deriv0.deriv, Complex.norm_real, Real.norm_eq_abs] at hschwarz
    have hdenom_pos : 0 < 1 - a₀ ^ 2 := by nlinarith
    have hm_le : m ≤ 1 - a₀ ^ 2 := by
      have h1 : m / (1 - a₀ ^ 2) ≤ 1 := le_trans (le_abs_self _) hschwarz
      exact (div_le_one hdenom_pos).mp h1
    have hquad : m + L ≤ 2 := by
      dsimp only [a₀] at hm_le
      nlinarith [sq_nonneg (L - 2)]
    linarith

@[expose] public section

/-- **Pommerenke's Theorem (1959; Erdős Problem #1046).** If `f ∈ ℂ[x]` is monic and its open unit
lemniscate `{z : ℂ | ‖f.eval z‖ < 1}` is connected, then it lies in the open disc of radius `2`
centered at the mean of the zeros of `f`. -/
public theorem connected_lemniscate_subset_ball_two (f : Polynomial ℂ) (hmonic : f.Monic)
    (hconn : IsConnected {z : ℂ | ‖f.eval z‖ < 1}) :
    ∃ c : ℂ, {z : ℂ | ‖f.eval z‖ < 1} ⊆ Metric.ball c 2 := by
  let E : Set ℂ := {z : ℂ | ‖f.eval z‖ < 1}
  have hsplits : f.Splits := IsAlgClosed.splits f
  let n : ℕ := f.natDegree
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : f.natDegree = 0 := by omega
    have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonic hn0
    obtain ⟨z, hz⟩ := hconn.nonempty
    simp [hf1] at hz
  have hcard : f.roots.card = n := hsplits.natDegree_eq_card_roots.symm
  let rList : List ℂ := f.roots.toList
  have hlen : rList.length = n := by simp [rList, hcard]
  let ζ : Fin n → ℂ := fun i => rList.get ⟨i.1, by omega⟩
  have hfeval : ∀ z : ℂ, f.eval z = ∏ i : Fin n, (z - ζ i) := fun z => by
    rw [hsplits.eval_eq_prod_roots_of_monic hmonic z]
    have h1 : (f.roots.map fun a => z - a).prod = (rList.map fun a => z - a).prod := by
      simp [rList]
    rw [h1, ← List.prod_ofFn]
    have hofFn : List.ofFn (fun i : Fin n => z - ζ i) = rList.map fun a => z - a := by
      refine List.ext_get (by simp [hlen]) fun k hk1 hk2 => ?_
      simp [ζ]
    rw [hofFn]
  let c : ℂ := (∑ i : Fin n, ζ i) / (n : ℂ)
  refine ⟨c, fun z₀ hz₀ => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra hge
  push Not at hge
  have hE_open : IsOpen E := isOpen_lt (f.continuous.norm) continuous_const
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hE_open z₀ hz₀
  have hz0c_pos : 0 < ‖z₀ - c‖ := by linarith
  let step : ℝ := δ / (2 * ‖z₀ - c‖)
  have hstep_pos : 0 < step := by positivity
  let z₁ : ℂ := z₀ + (step : ℂ) * (z₀ - c)
  have hz₁_mem : z₁ ∈ E := by
    apply hδ_ball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z₁ - z₀ = (step : ℂ) * (z₀ - c) := by dsimp only [z₁]; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hstep_pos]
    dsimp only [step]
    have hsimp : δ / (2 * ‖z₀ - c‖) * ‖z₀ - c‖ = δ / 2 := by field_simp [hz0c_pos.ne']
    linarith
  have hz₁_norm : 2 < ‖z₁ - c‖ := by
    have hsub : z₁ - c = ((1 + step : ℝ) : ℂ) * (z₀ - c) := by dsimp only [z₁]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
    have hsimp : (1 + step) * ‖z₀ - c‖ = ‖z₀ - c‖ + δ / 2 := by
      dsimp only [step]; field_simp [hz0c_pos.ne']
    linarith
  let R : ℝ := ‖z₁ - c‖
  have hR_pos : 0 < R := by linarith
  let ω : ℂ := (z₁ - c) / (R : ℂ)
  have hω_norm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR_pos, div_self hR_pos.ne']
  have hω_ne : ω ≠ 0 := norm_ne_zero_iff.mp (by rw [hω_norm]; exact one_ne_zero)
  let w : Fin n → ℂ := fun i => (ζ i - c) / ω
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    dsimp only [w]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn_pos.ne'
    have hnc : (n : ℂ) * c = ∑ i : Fin n, ζ i := mul_div_cancel₀ _ hn_ne
    rw [hnc, sub_self, zero_div]
  let φ : ℂ → ℂ := fun z => (z - c) / ω
  let E' : Set ℂ := φ '' E
  have hφ_cont : Continuous φ := (continuous_id.sub continuous_const).div_const ω
  have hE'_conn : IsConnected E' := hconn.image φ hφ_cont.continuousOn
  have hE'_eval : ∀ u : ℂ, ‖f.eval (c + ω * u)‖ = ∏ i : Fin n, ‖u - w i‖ := fun u => by
    rw [hfeval, norm_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hsub : c + ω * u - ζ i = ω * (u - w i) := by
      dsimp only [w]; field_simp [hω_ne]; ring
    rw [hsub, norm_mul, hω_norm, one_mul]
  have hE'_mem : ∀ u : ℂ, u ∈ E' ↔ ∏ i : Fin n, ‖u - w i‖ < 1 := fun u => by
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hcw : c + ω * φ z = z := by dsimp only [φ]; field_simp [hω_ne]; ring
      rw [← hE'_eval, hcw]
      exact hz
    · intro hu
      refine ⟨c + ω * u, ?_, ?_⟩
      · change ‖f.eval (c + ω * u)‖ < 1
        rwa [hE'_eval]
      · dsimp only [φ]; field_simp [hω_ne]; ring
  have hw_in_E' : ∀ i : Fin n, w i ∈ E' := fun i => by
    rw [hE'_mem]
    have hprod0 : ∏ j : Fin n, ‖w i - w j‖ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    linarith
  have hR_in_E' : (R : ℂ) ∈ E' := by
    refine ⟨z₁, hz₁_mem, ?_⟩
    dsimp only [φ, ω]
    have hne : z₁ - c ≠ 0 := norm_ne_zero_iff.mp hR_pos.ne'
    field_simp [hne, Complex.ofReal_ne_zero.mpr hR_pos.ne']
  have hE'_bdd : ∃ M : ℝ, ∀ u ∈ E', ‖u‖ ≤ M := by
    refine ⟨1 + ∑ i : Fin n, ‖w i‖, fun u hu => ?_⟩
    by_contra hgt
    push Not at hgt
    have hge1 : ∀ i : Fin n, 1 ≤ ‖u - w i‖ := fun i => by
      have hwi : ‖w i‖ ≤ ∑ j : Fin n, ‖w j‖ :=
        Finset.single_le_sum (fun j _ => norm_nonneg (w j)) (Finset.mem_univ i)
      have htri : ‖u‖ - ‖w i‖ ≤ ‖u - w i‖ := norm_sub_norm_le u (w i)
      linarith
    have hprod1 : 1 ≤ ∏ i : Fin n, ‖u - w i‖ := by
      have hind : ∀ s : Finset (Fin n), 1 ≤ ∏ i ∈ s, ‖u - w i‖ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (hge1 a) ih
      exact hind Finset.univ
    have hlt1 : ∏ i : Fin n, ‖u - w i‖ < 1 := (hE'_mem u).mp hu
    linarith
  let S : Set ℝ := Complex.re '' E'
  have hS_conn : IsConnected S := hE'_conn.image Complex.re Complex.continuous_re.continuousOn
  obtain ⟨M, hM⟩ := hE'_bdd
  have hS_bddAbove : BddAbove S := ⟨M, by
    rintro _ ⟨u, hu, rfl⟩
    exact le_trans (Complex.re_le_norm u) (hM u hu)⟩
  have hS_bddBelow : BddBelow S := ⟨-M, by
    rintro _ ⟨u, hu, rfl⟩
    have habs : |u.re| ≤ M := le_trans (Complex.abs_re_le_norm u) (hM u hu)
    linarith [(abs_le.mp habs).1]⟩
  let a : ℝ := sInf S
  let b : ℝ := sSup S
  let x : Fin n → ℝ := fun i => (w i).re
  have hx_sum : ∑ i : Fin n, x i = 0 := by
    have h := congrArg Complex.re hw_sum
    simpa [x] using h
  have hx_Icc : ∀ i : Fin n, x i ∈ Set.Icc a b := fun i =>
    ⟨csInf_le hS_bddBelow ⟨w i, hw_in_E' i, rfl⟩, le_csSup hS_bddAbove ⟨w i, hw_in_E' i, rfl⟩⟩
  have hb_gt_two : 2 < b := lt_of_lt_of_le hz₁_norm (le_csSup hS_bddAbove ⟨(R : ℂ), hR_in_E', rfl⟩)
  have hab : a < b := by
    by_contra hle
    push Not at hle
    have hx_ge : ∀ i : Fin n, b ≤ x i := fun i => le_trans hle (hx_Icc i).1
    have hsum_ge : (n : ℝ) * b ≤ ∑ i : Fin n, x i := by
      calc
        (n : ℝ) * b = ∑ _i : Fin n, b := by simp
        _ ≤ ∑ i : Fin n, x i := Finset.sum_le_sum fun i _ => hx_ge i
    have hnb_pos : 0 < (n : ℝ) * b := mul_pos (Nat.cast_pos.mpr hn_pos) (by linarith)
    linarith
  have hg_on_S : ∀ t ∈ S, |∏ i : Fin n, (t - x i)| ≤ 1 := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Finset.abs_prod]
    have hle_u : ∏ i : Fin n, |u.re - x i| ≤ ∏ i : Fin n, ‖u - w i‖ := by
      have hind : ∀ s : Finset (Fin n), ∏ i ∈ s, |u.re - x i| ≤ ∏ i ∈ s, ‖u - w i‖ := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha]
          have hterm : |u.re - x a| ≤ ‖u - w a‖ := Complex.abs_re_le_norm (u - w a)
          have hnn : 0 ≤ ∏ i ∈ s, |u.re - x i| := Finset.prod_nonneg fun i _ => abs_nonneg _
          exact mul_le_mul hterm ih hnn (norm_nonneg _)
      exact hind Finset.univ
    exact le_trans hle_u ((hE'_mem u).mp hu).le
  have hIoo_sub_S : Set.Ioo a b ⊆ S := by
    intro t ⟨hat, htb⟩
    obtain ⟨s₁, hs₁, hs₁_lt⟩ := exists_lt_of_csInf_lt hS_conn.nonempty hat
    obtain ⟨s₂, hs₂, ht_lt_s₂⟩ := exists_lt_of_lt_csSup hS_conn.nonempty htb
    exact hS_conn.isPreconnected.ordConnected.out hs₁ hs₂ ⟨hs₁_lt.le, ht_lt_s₂.le⟩
  have hg_cont : Continuous (fun t : ℝ => |∏ i : Fin n, (t - x i)|) := by
    have hind : ∀ s : Finset (Fin n), Continuous (fun t : ℝ => ∏ i ∈ s, (t - x i)) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
      | @insert a s ha ih =>
        have hfun : (fun t : ℝ => ∏ i ∈ insert a s, (t - x i)) =
            fun t : ℝ => (t - x a) * ∏ i ∈ s, (t - x i) := by
          funext t; exact Finset.prod_insert ha
        rw [hfun]
        exact (continuous_id.sub continuous_const).mul ih
    exact (hind Finset.univ).abs
  have hg_Icc : ∀ t ∈ Set.Icc a b, |∏ i : Fin n, (t - x i)| ≤ 1 := by
    intro t ht
    have hcl : t ∈ closure (Set.Ioo a b) := by
      rw [closure_Ioo hab.ne]
      exact ht
    have hclosed : IsClosed {s : ℝ | |∏ i : Fin n, (s - x i)| ≤ 1} :=
      isClosed_le hg_cont continuous_const
    exact hclosed.closure_subset_iff.mpr (fun s hs => hg_on_S s (hIoo_sub_S hs)) hcl
  have hb_le_two : b ≤ 2 := real_projection_upper_le_two hn_pos x hx_sum hab hx_Icc hg_Icc
  linarith

end

end MathlibExt.Analysis.ConnectedLemniscateRadiusTwo
