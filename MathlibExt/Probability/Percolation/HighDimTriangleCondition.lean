/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.TriangleBoxRusso
public import Mathlib.Analysis.PSeries

/-!
# The triangle condition in high dimensions from an `x`-space bound on `τ_{p_c}`

The triangle condition `∇(p_c) < ∞` (`tri_TriangleCondition`) is the input of every
mean-field theorem in this directory (`γ = 1`, `β = 1`, `δ = 2`, `θ(p_c) = 0`, `Δ = 2`). In the
literature it is proved by the lace expansion: Hara–Slade (1990) for the spread-out model in
`d > 6` and for nearest-neighbour bonds in high `d`. This file proves the last, model-free step
of that argument, from the `x`-space form of the lace-expansion output (Hara–van der
Hofstad–Slade 2003; Hara 2008), and leaves the lace expansion itself as a named input.

## i. Overview

* **Section A (no hypotheses, every `d`, `p`).** `htc_triangle_le`: `∇(p) ≤ (∑_x τ_p(0,x)^{3/2})²`,
  the `ℓ^{3/2}` case of Young's inequality. It is proved by translation invariance and
  three-term AM–GM: write `τ(0,a)τ(a,b)τ(b,0) = uvw` with `u = √τ(a)√τ(b-a)`,
  `v = √τ(b-a)√τ(b)`, `w = √τ(a)√τ(b)`; then `3uvw ≤ u³ + v³ + w³` and each sum is
  `(∑ τ^{3/2})²` (`htc_triangle_le_sq`, for any `g ≥ 0`).
* **Section B (no hypotheses beyond decay).** If `τ_p(0,x) ≤ K (1 + ‖x‖_∞)^{-α}` with
  `3α > 2d`, then `∑_x τ_p(0,x)^{3/2} < ∞` and `∇(p) < ∞` (`htc_triangle_lt_top_of_decay`).
  The lattice sum is bounded by a product over coordinates (`htc_tsum_pi_prod`) and
  `∑_{z ∈ ℤ} (1 + |z|)^{-q} < ∞` for `q > 1`. With `α = d - 2`, `3α > 2d` is exactly `d > 6`:
  `htc_triangleCondition_of_xSpaceIR` derives `tri_TriangleCondition d` for `d > 6` from the
  named Prop `htc_XSpaceIRBound d` (`τ_{p_c}(0,x) ≤ K (1 + ‖x‖_∞)^{2-d}`).
* **Section C (the spread-out model).** `htc_soGraph d L` joins `x ≠ y` with
  `‖x - y‖_∞ ≤ L`; `htc_soConn`, `htc_soPc` (the repo's `criticalProb` of that graph) and
  `htc_soTriangle` are its connection probability, critical point and triangle. Translation
  invariance (`htc_soConn_sub`) and symmetry are proved. `htc_soTriangleCondition_of_xSpaceIR`:
  for `d > 6`, the named Prop `htc_SpreadOutXSpaceIR d` (Hara–van der Hofstad–Slade 2003,
  Thm 1.1: for `L ≥ L₀`, `τ^{(L)}_{p_c}(0,x) ≤ K (1 + ‖x‖_∞)^{2-d}`) gives `∇^{(L)}(p_c) < ∞`
  for every `L ≥ L₀`.

## ii. Scope

* **Model.** The `d > 6` theorem of Hara–Slade is for the spread-out model with `L` large. It
  does not give the nearest-neighbour `tri_TriangleCondition d` for `7 ≤ d`; for nearest-neighbour
  bonds the triangle condition is known only in high dimension (Hara–Slade 1990 for `d ≥ 19`;
  Fitzner–van der Hofstad 2017 for `d ≥ 11`, computer-assisted). Section C is therefore a
  separate model; the exponent theorems of this directory are stated for nearest-neighbour
  bonds and are not transferred to it here.
* **Not proved here.** `htc_XSpaceIRBound` and `htc_SpreadOutXSpaceIR`. Each is the conclusion of
  a lace expansion: the expansion identity for `τ_p`, diagrammatic (BK) bounds on the lace
  coefficients `Π_p^{(N)}`, and a bootstrap in `p ↑ p_c`. None of these is formalized in this
  file.
* The reduction itself uses only `ℓ^{3/2}`-summability, so any `x`-space bound with exponent
  `α > 2d/3` suffices (`htc_triangle_lt_top_of_decay`).

## iii. References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990), 333–391.
* T. Hara, R. van der Hofstad, G. Slade, *Critical two-point functions and the lace expansion
  for spread-out high-dimensional percolation and related models*, Ann. Probab. 31 (2003),
  349–408.
* T. Hara, *Decay of correlations in nearest-neighbor self-avoiding walk, percolation, lattice
  trees and animals*, Ann. Probab. 36 (2008), 530–593.
* R. Fitzner, R. van der Hofstad, *Mean-field behavior for nearest-neighbor percolation in
  d > 10*, Electron. J. Probab. 22 (2017), paper 43.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace StatMech.Percolation

open StatMech.Lattice StatMech.ConfigSpace

variable {d : ℕ}

/-! ## A. The triangle is bounded by the cube of an `ℓ^{3/2}` norm -/

/-- **Three-term AM–GM** in `ℝ≥0∞`: `3uvw ≤ u³ + v³ + w³`. -/
theorem htc_amgm3 (u v w : ℝ≥0∞) : 3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
  rcases eq_or_ne u ⊤ with rfl | hu
  · simp [ENNReal.top_pow]
  rcases eq_or_ne v ⊤ with rfl | hv
  · simp [ENNReal.top_pow]
  rcases eq_or_ne w ⊤ with rfl | hw
  · simp [ENNReal.top_pow]
  lift u to ℝ≥0 using hu
  lift v to ℝ≥0 using hv
  lift w to ℝ≥0 using hw
  have key : (3 : ℝ≥0) * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have hid : (u : ℝ) ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
        (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by ring
    have hnn : 0 ≤ ((u : ℝ) + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) / 2 := by
      have := u.2; have := v.2; have := w.2; positivity
    linarith
  exact_mod_cast key

/-- **Translation invariance of a lattice sum.** -/
theorem htc_tsum_sub_right (h : Site d → ℝ≥0∞) (a : Site d) :
    ∑' b : Site d, h (b - a) = ∑' x : Site d, h x :=
  (Equiv.subRight a).tsum_eq h

/-- `∑_a h(b - a) = ∑ h`. -/
theorem htc_tsum_sub_left (h : Site d → ℝ≥0∞) (b : Site d) :
    ∑' a : Site d, h (b - a) = ∑' x : Site d, h x :=
  (Equiv.subLeft b).tsum_eq h

/-- **Young's inequality for the triangle, `ℓ^{3/2}` form.** For every `g : ℤ^d → [0, ∞]`,
`∑_{a,b} g(a)² g(b - a)² g(b)² ≤ (∑_x g(x)³)²`. With `g = √τ` this is
`∇ ≤ ‖τ‖_{3/2}³`. Proof: write the summand as `uvw` with `u = g(a)g(b-a)`, `v = g(b-a)g(b)`,
`w = g(a)g(b)`, use `3uvw ≤ u³ + v³ + w³`, and each of the three sums is `(∑ g³)²`. -/
theorem htc_triangle_le_sq (g : Site d → ℝ≥0∞) :
    ∑' a : Site d, ∑' b : Site d, g a ^ 2 * g (b - a) ^ 2 * g b ^ 2 ≤
      (∑' x : Site d, g x ^ 3) ^ 2 := by
  set S := ∑' x : Site d, g x ^ 3
  have hpt : ∀ a b : Site d, 3 * (g a ^ 2 * g (b - a) ^ 2 * g b ^ 2) ≤
      g a ^ 3 * g (b - a) ^ 3 + g (b - a) ^ 3 * g b ^ 3 + g a ^ 3 * g b ^ 3 := by
    intro a b
    have h := htc_amgm3 (g a * g (b - a)) (g (b - a) * g b) (g a * g b)
    calc 3 * (g a ^ 2 * g (b - a) ^ 2 * g b ^ 2)
        = 3 * (g a * g (b - a) * (g (b - a) * g b) * (g a * g b)) := by ring
      _ ≤ _ := h
      _ = _ := by ring
  have h1 : ∑' a : Site d, ∑' b : Site d, g a ^ 3 * g (b - a) ^ 3 = S ^ 2 := by
    simp_rw [ENNReal.tsum_mul_left, htc_tsum_sub_right (fun x => g x ^ 3), ENNReal.tsum_mul_right]
    ring
  have h2 : ∑' a : Site d, ∑' b : Site d, g (b - a) ^ 3 * g b ^ 3 = S ^ 2 := by
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_right, htc_tsum_sub_left (fun x => g x ^ 3), ENNReal.tsum_mul_left]
    ring
  have h3 : ∑' a : Site d, ∑' b : Site d, g a ^ 3 * g b ^ 3 = S ^ 2 := by
    simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    ring
  have hsum : 3 * ∑' a : Site d, ∑' b : Site d, g a ^ 2 * g (b - a) ^ 2 * g b ^ 2 ≤ 3 * S ^ 2 := by
    rw [← ENNReal.tsum_mul_left]
    calc ∑' a : Site d, 3 * ∑' b : Site d, g a ^ 2 * g (b - a) ^ 2 * g b ^ 2
        = ∑' a : Site d, ∑' b : Site d, 3 * (g a ^ 2 * g (b - a) ^ 2 * g b ^ 2) := by
          simp_rw [ENNReal.tsum_mul_left]
      _ ≤ ∑' a : Site d, ∑' b : Site d, (g a ^ 3 * g (b - a) ^ 3 + g (b - a) ^ 3 * g b ^ 3 +
            g a ^ 3 * g b ^ 3) := tsum_le_tsum fun a => tsum_le_tsum fun b => hpt a b
      _ = S ^ 2 + S ^ 2 + S ^ 2 := by
          simp_rw [tsum_add]
          rw [h1, h2, h3]
      _ = 3 * S ^ 2 := by ring
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp hsum

/-- `τ` is symmetric. -/
theorem htc_conn_comm (p : ℝ) (x y : Site d) : tri_conn d p x y = tri_conn d p y x := by
  unfold tri_conn
  split_ifs
  · congr 1; ext ω; exact connected_comm
  · rfl

/-- The square root `√f(x)` of a real function, in `ℝ≥0∞`. -/
def htc_sqrtOf (f : Site d → ℝ) (x : Site d) : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt (f x))

theorem htc_sqrtOf_sq (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Site d) :
    htc_sqrtOf f x ^ 2 = ENNReal.ofReal (f x) := by
  rw [htc_sqrtOf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hf x)]

/-- The square-root two-point function `g(x) = √τ_p(0, x)`, in `ℝ≥0∞`. -/
def htc_sqrtConn (d : ℕ) (p : ℝ) : Site d → ℝ≥0∞ := htc_sqrtOf (tri_conn d p (origin d))

theorem htc_sqrtConn_sq (p : ℝ) (x : Site d) :
    htc_sqrtConn d p x ^ 2 = ENNReal.ofReal (tri_conn d p (origin d) x) :=
  htc_sqrtOf_sq _ (tri_conn_nonneg d p _) x

/-- **The triangle as a convolution of the two-point function of `0`.**
`∇(p) = ∑_{a,b} τ(0,a) τ(0,b-a) τ(0,b)`, by translation invariance and symmetry. -/
theorem htc_triangle_eq (p : ℝ) :
    tri_triangle d p = ∑' a : Site d, ∑' b : Site d, htc_sqrtConn d p a ^ 2 *
      htc_sqrtConn d p (b - a) ^ 2 * htc_sqrtConn d p b ^ 2 := by
  unfold tri_triangle
  refine tsum_congr fun a => tsum_congr fun b => ?_
  simp only [htc_sqrtConn_sq]
  rw [tbr_conn_sub p b a, htc_conn_comm p b (origin d)]

/-- **`∇(p) ≤ ‖τ_p‖_{3/2}³`**, with no hypotheses: the triangle is at most the square of
`∑_x τ_p(0,x)^{3/2}`. -/
theorem htc_triangle_le (p : ℝ) :
    tri_triangle d p ≤ (∑' x : Site d, htc_sqrtConn d p x ^ 3) ^ 2 := by
  rw [htc_triangle_eq]
  exact htc_triangle_le_sq _

/-! ## B. Power-law decay of `τ` with exponent `> 2d/3` gives `∇ < ∞` -/

/-- The sup norm `‖x‖_∞ = max_i |x_i|` of a site, as a natural number. -/
def htc_supNorm (x : Site d) : ℕ := Finset.univ.sup fun i => (x i).natAbs

theorem htc_natAbs_le_supNorm (x : Site d) (i : Fin d) : (x i).natAbs ≤ htc_supNorm x :=
  Finset.le_sup (f := fun i => (x i).natAbs) (Finset.mem_univ i)

/-- **A product sum over `ℤ^n`.** `∑_{x ∈ ℤ^n} ∏_i h(x_i) = (∑_z h(z))^n` in `ℝ≥0∞`. -/
theorem htc_tsum_pi_prod (h : ℤ → ℝ≥0∞) :
    ∀ n : ℕ, ∑' x : Fin n → ℤ, ∏ i, h (x i) = (∑' z : ℤ, h z) ^ n
  | 0 => by simp
  | n + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => ℤ).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [tsum_prod', pow_succ']
    simp_rw [ENNReal.tsum_mul_left, htc_tsum_pi_prod h n, ENNReal.tsum_mul_right]

/-- `∑_{z ∈ ℤ} (1 + |z|)^{-q} < ∞` for `q > 1`. -/
theorem htc_summable_int (q : ℝ) (hq : 1 < q) :
    Summable fun z : ℤ => (1 + |(z : ℝ)|) ^ (-q) := by
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    ((Real.summable_abs_int_rpow hq).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  by_cases hz : z = 0
  · subst hz
    simp [Real.zero_rpow (neg_ne_zero.mpr (by linarith : q ≠ 0))]
  · have h1 : (0 : ℝ) < |(z : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hz)
    simp only [hz, ite_false, add_zero]
    exact Real.rpow_le_rpow_of_nonpos h1 (by linarith) (by linarith)

/-- `∑_{z ∈ ℤ} (1 + |z|)^{-q}` is finite in `ℝ≥0∞` for `q > 1`. -/
theorem htc_tsum_int_lt_top (q : ℝ) (hq : 1 < q) :
    ∑' z : ℤ, ENNReal.ofReal ((1 + |(z : ℝ)|) ^ (-q)) < ⊤ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun z => by positivity) (htc_summable_int q hq)]
  exact ENNReal.ofReal_lt_top

/-- **Pointwise bound.** If `τ(0,x) ≤ K (1 + ‖x‖_∞)^{-α}` then
`√τ(0,x)³ ≤ √K³ ∏_i (1 + |x_i|)^{-3α/(2d)}`. -/
theorem htc_sqrt_cube_le (hd : 0 < d) {K α t : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (x : Site d)
    (_ht : 0 ≤ t) (hτ : t ≤ K * (1 + (htc_supNorm x : ℝ)) ^ (-α)) :
    Real.sqrt t ^ 3 ≤
      Real.sqrt K ^ 3 * ∏ i, (1 + |((x i : ℤ) : ℝ)|) ^ (-(3 * α / (2 * d))) := by
  set T : ℝ := 1 + (htc_supNorm x : ℝ) with hT
  have hT1 : 1 ≤ T := by simp [hT]
  have hT0 : 0 < T := by linarith
  have h1 : Real.sqrt t ≤ Real.sqrt K * T ^ (-α / 2) := by
    calc Real.sqrt t ≤ Real.sqrt (K * T ^ (-α)) := Real.sqrt_le_sqrt hτ
      _ = Real.sqrt K * T ^ (-α / 2) := by
        rw [Real.sqrt_mul hK, Real.sqrt_eq_rpow (T ^ (-α)), ← Real.rpow_mul hT0.le]
        ring_nf
  have h2 : Real.sqrt t ^ 3 ≤ Real.sqrt K ^ 3 * T ^ (-(3 * α / 2)) := by
    calc Real.sqrt t ^ 3 ≤ (Real.sqrt K * T ^ (-α / 2)) ^ 3 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 3
      _ = Real.sqrt K ^ 3 * T ^ (-(3 * α / 2)) := by
        rw [mul_pow, ← Real.rpow_natCast (T ^ (-α / 2)), ← Real.rpow_mul hT0.le]
        ring_nf
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have h3 : T ^ (-(3 * α / 2)) ≤ ∏ i, (1 + |((x i : ℤ) : ℝ)|) ^ (-(3 * α / (2 * d))) := by
    have hq : -(3 * α / (2 * d)) ≤ 0 := by
      have : 0 ≤ 3 * α / (2 * d) := by positivity
      linarith
    calc T ^ (-(3 * α / 2)) = ∏ _i : Fin d, T ^ (-(3 * α / (2 * d))) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.rpow_natCast,
            ← Real.rpow_mul hT0.le]
          congr 1
          field_simp
      _ ≤ _ := by
          refine Finset.prod_le_prod₀ (fun i _ => by positivity) (fun i _ => ?_)
          refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ hq
          have := htc_natAbs_le_supNorm x i
          have h' : |((x i : ℤ) : ℝ)| = ((x i).natAbs : ℝ) := by
            rw [Nat.cast_natAbs, Int.cast_abs]
          rw [hT, h']
          exact_mod_cast Nat.add_le_add_left this 1
  calc Real.sqrt t ^ 3 ≤ Real.sqrt K ^ 3 * T ^ (-(3 * α / 2)) := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **`‖f‖_{3/2} < ∞` from decay.** If `0 ≤ f(x) ≤ K (1 + ‖x‖_∞)^{-α}` for every `x` with
`3α > 2d`, then `∑_x f(x)^{3/2} < ∞`. -/
theorem htc_tsum_sqrtOf_cube_lt_top (hd : 0 < d) (f : Site d → ℝ) (hf : ∀ x, 0 ≤ f x)
    {K α : ℝ} (hK : 0 ≤ K) (hα : 2 * (d : ℝ) < 3 * α)
    (hτ : ∀ x : Site d, f x ≤ K * (1 + (htc_supNorm x : ℝ)) ^ (-α)) :
    ∑' x : Site d, htc_sqrtOf f x ^ 3 < ⊤ := by
  have hα0 : 0 ≤ α := by have : (0 : ℝ) ≤ d := d.cast_nonneg; linarith
  set q : ℝ := 3 * α / (2 * d) with hqdef
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hq : 1 < q := by rw [hqdef, lt_div_iff₀ (by positivity)]; linarith
  set h : ℤ → ℝ≥0∞ := fun z => ENNReal.ofReal ((1 + |(z : ℝ)|) ^ (-q))
  have hpt : ∀ x : Site d, htc_sqrtOf f x ^ 3 ≤
      ENNReal.ofReal (Real.sqrt K ^ 3) * ∏ i, h (x i) := by
    intro x
    rw [htc_sqrtOf, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (htc_sqrt_cube_le hd hK hα0 x (hf x) (hτ x))
  calc ∑' x : Site d, htc_sqrtOf f x ^ 3
      ≤ ∑' x : Site d, ENNReal.ofReal (Real.sqrt K ^ 3) * ∏ i, h (x i) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal (Real.sqrt K ^ 3) * (∑' z : ℤ, h z) ^ d := by
        rw [ENNReal.tsum_mul_left, htc_tsum_pi_prod h d]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.pow_lt_top (htc_tsum_int_lt_top q hq))

/-- **The triangle condition from decay with exponent `> 2d/3`.** -/
theorem htc_triangle_lt_top_of_decay (hd : 0 < d) {p K α : ℝ} (hK : 0 ≤ K)
    (hα : 2 * (d : ℝ) < 3 * α)
    (hτ : ∀ x : Site d, tri_conn d p (origin d) x ≤ K * (1 + (htc_supNorm x : ℝ)) ^ (-α)) :
    tri_triangle d p < ⊤ :=
  (htc_triangle_le p).trans_lt (ENNReal.pow_lt_top
    (htc_tsum_sqrtOf_cube_lt_top hd _ (tri_conn_nonneg d p _) hK hα hτ))

/-- **The `x`-space infrared bound at `p_c`** for nearest-neighbour bond percolation on `ℤ^d`:
`τ_{p_c}(0, x) ≤ K (1 + ‖x‖_∞)^{2-d}` for some `K`. Not proved here. In the literature it is
Hara (2008, nearest-neighbour, `d` large enough), from the lace expansion; for
`7 ≤ d` below that range it is open. -/
def htc_XSpaceIRBound (d : ℕ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Site d,
    tri_conn d (pc d) (origin d) x ≤ K * (1 + (htc_supNorm x : ℝ)) ^ (-((d : ℝ) - 2))

/-- **Triangle condition from the `x`-space IR bound, `d > 6`.** Since `3(d - 2) > 2d` exactly
when `d > 6`, the decay `|x|^{2-d}` makes `τ_{p_c}` lie in `ℓ^{3/2}`, and `∇ ≤ ‖τ‖_{3/2}³`. -/
theorem htc_triangleCondition_of_xSpaceIR (hd : 6 < d) (h : htc_XSpaceIRBound d) :
    tri_TriangleCondition d := by
  obtain ⟨K, hK, hτ⟩ := h
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  exact htc_triangle_lt_top_of_decay (by omega) hK (by linarith) hτ

/-! ## C. The spread-out model -/

open MathlibExt.Probability.ProductBondPercolation in
/-- **The spread-out graph** on `ℤ^d` with range `L`: `x ~ y` iff `x ≠ y` and
`‖x - y‖_∞ ≤ L`. Bond percolation on it is the spread-out model of Hara–Slade (1990). -/
def htc_soGraph (d L : ℕ) : SimpleGraph (Site d) where
  Adj x y := x ≠ y ∧ ∀ i, (x i - y i).natAbs ≤ L
  symm := ⟨fun x y h => ⟨Ne.symm h.1, fun i => by rw [← Int.natAbs_neg, neg_sub]; exact h.2 i⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem htc_soGraph_adj_smul (L : ℕ) (g : Multiplicative (Site d)) (x y : Site d) :
    (htc_soGraph d L).Adj (g • x) (g • y) ↔ (htc_soGraph d L).Adj x y := by
  have key : ∀ i : Fin d, ((g • x) i - (g • y) i) = x i - y i := by
    intro i; rw [smul_site_apply, smul_site_apply]; ring
  simp only [htc_soGraph, key, ne_eq, smul_left_cancel_iff]

open MathlibExt.Probability.ProductBondPercolation in
/-- Connection probability `τ^{(L)}_p(x, y) = ℙ_p(x ↔ y)` of the spread-out model (`0` for
`p > 1`). -/
noncomputable def htc_soConn (d L : ℕ) (p : ℝ) (x y : Site d) : ℝ :=
  if hp : p.toNNReal ≤ 1 then
    (bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp).real
      {ω | y ∈ gcluster (htc_soGraph d L) ω x}
  else 0

open MathlibExt.Probability.ProductBondPercolation in
/-- Critical point of the spread-out model: the repo's `criticalProb` of the spread-out graph
(the infimum of the `p` at which some open cluster is infinite with positive probability). -/
noncomputable def htc_soPc (d L : ℕ) : ℝ := criticalProb (htc_soGraph d L)

/-- Triangle diagram of the spread-out model. -/
noncomputable def htc_soTriangle (d L : ℕ) (p : ℝ) : ℝ≥0∞ :=
  ∑' x : Site d, ∑' y : Site d, ENNReal.ofReal (htc_soConn d L p (origin d) x) *
    ENNReal.ofReal (htc_soConn d L p x y) * ENNReal.ofReal (htc_soConn d L p y (origin d))

theorem htc_soConn_nonneg (L : ℕ) (p : ℝ) (x y : Site d) : 0 ≤ htc_soConn d L p x y := by
  unfold htc_soConn; split_ifs
  · exact measureReal_nonneg
  · exact le_rfl

open MathlibExt.Probability.ProductBondPercolation in
theorem htc_soConn_comm (L : ℕ) (p : ℝ) (x y : Site d) :
    htc_soConn d L p x y = htc_soConn d L p y x := by
  unfold htc_soConn; split_ifs
  · congr 1; ext ω; exact ⟨fun h => h.symm, fun h => h.symm⟩
  · rfl

/-- The open subgraph of the spread-out graph in the configuration `ω`. -/
abbrev htc_soOpen (L : ℕ) (ω : ConfigSpace (Sym2 (Site d))) : SimpleGraph (Site d) :=
  MathlibExt.Probability.ProductBondPercolation.openSubgraph (htc_soGraph d L) ω

theorem htc_soOpen_adj_shift (L : ℕ) (g : Multiplicative (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    (htc_soOpen L (shift g ω)).Adj (g • x) (g • y) ↔ (htc_soOpen L ω).Adj x y := by
  simp only [htc_soOpen, MathlibExt.Probability.ProductBondPercolation.openSubgraph,
    SimpleGraph.inf_adj, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, htc_soGraph_adj_smul,
    shift_apply_smul, ne_eq, smul_left_cancel_iff]

open MathlibExt.Probability.ProductBondPercolation in
theorem htc_soReach_shift (L : ℕ) (g : Multiplicative (Site d))
    (ω : ConfigSpace (Sym2 (Site d))) (x y : Site d) :
    (g • y) ∈ gcluster (htc_soGraph d L) (shift g ω) (g • x) ↔
      y ∈ gcluster (htc_soGraph d L) ω x := by
  let F : htc_soOpen L ω →g htc_soOpen L (shift g ω) :=
    { toFun := fun a => g • a, map_rel' := fun {a b} h => (htc_soOpen_adj_shift L g ω a b).mpr h }
  let B : htc_soOpen L (shift g ω) →g htc_soOpen L ω :=
    { toFun := fun a => g⁻¹ • a
      map_rel' := fun {a b} h => by
        have h' := (htc_soOpen_adj_shift L g ω (g⁻¹ • a) (g⁻¹ • b)).mp
        simp only [smul_inv_smul] at h'
        exact h' h }
  constructor
  · intro h
    have h2 := SimpleGraph.Reachable.map B h
    change (htc_soOpen L ω).Reachable (g⁻¹ • g • x) (g⁻¹ • g • y) at h2
    simp only [inv_smul_smul] at h2
    exact h2
  · intro h
    exact SimpleGraph.Reachable.map F h

/-- **Translation invariance of spread-out connections.** `τ(x, y) = τ(0, y - x)`. -/
theorem htc_soConn_sub (L : ℕ) (p : ℝ) (x y : Site d) :
    htc_soConn d L p x y = htc_soConn d L p (origin d) (y - x) := by
  unfold htc_soConn
  split_ifs with hp
  · set μ := bernoulliProductMeasure (E := Sym2 (Site d)) p.toNNReal hp
    set g : Multiplicative (Site d) := Multiplicative.ofAdd (-x)
    set e := MeasurableEquiv.piCongrLeft (fun _ : Sym2 (Site d) => Bool)
      (MulAction.toPerm (β := Sym2 (Site d)) g)
    have he : ⇑e = shift g := by
      rw [shift_eq_piCongrLeft]; rfl
    have hmap : μ.map e = μ := by
      rw [he]; exact (bernoulli_translationInvariant (G := Multiplicative (Site d))
        p.toNNReal hp g).map_eq
    have hset : {ω : ConfigSpace (Sym2 (Site d)) |
        y ∈ MathlibExt.Probability.ProductBondPercolation.gcluster (htc_soGraph d L) ω x} =
        e ⁻¹' {ω | (y - x) ∈ MathlibExt.Probability.ProductBondPercolation.gcluster
          (htc_soGraph d L) ω (origin d)} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, he]
      have hgx : g • x = origin d := by funext i; change -x i + x i = (0 : ℤ); ring
      have hgy : g • y = y - x := by funext i; change -x i + y i = y i - x i; ring
      rw [← hgx, ← hgy, htc_soReach_shift]
    rw [hset, Measure.real, Measure.real, ← MeasurableEquiv.map_apply, hmap]
  · rfl

/-- **`x`-space infrared bound for the spread-out model at `p_c`** (Hara–van der Hofstad–Slade
2003, Thm 1.1, via the lace expansion): for `d > 6` there is `L₀` such that for every `L ≥ L₀`,
`τ^{(L)}_{p_c}(0, x) ≤ K (1 + ‖x‖_∞)^{2-d}` for some `K`. **Not proved here**; it is the output of
the lace expansion (algebraic expansion, diagrammatic bounds, bootstrap). -/
def htc_SpreadOutXSpaceIR (d : ℕ) : Prop :=
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Site d,
    htc_soConn d L (htc_soPc d L) (origin d) x ≤
      K * (1 + (htc_supNorm x : ℝ)) ^ (-((d : ℝ) - 2))

/-- **Triangle condition for the spread-out model, `d > 6`, from the `x`-space IR bound.** -/
theorem htc_soTriangleCondition_of_xSpaceIR (hd : 6 < d) (h : htc_SpreadOutXSpaceIR d) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, htc_soTriangle d L (htc_soPc d L) < ⊤ := by
  obtain ⟨L₀, hL⟩ := h
  refine ⟨L₀, fun L hL₀ => ?_⟩
  obtain ⟨K, hK, hτ⟩ := hL L hL₀
  have hd' : (6 : ℝ) < d := by exact_mod_cast hd
  set f : Site d → ℝ := fun x => htc_soConn d L (htc_soPc d L) (origin d) x
  have heq : htc_soTriangle d L (htc_soPc d L) = ∑' a : Site d, ∑' b : Site d,
      htc_sqrtOf f a ^ 2 * htc_sqrtOf f (b - a) ^ 2 * htc_sqrtOf f b ^ 2 := by
    unfold htc_soTriangle
    refine tsum_congr fun a => tsum_congr fun b => ?_
    simp only [htc_sqrtOf_sq f (fun x => htc_soConn_nonneg L _ _ x), f]
    rw [htc_soConn_sub L _ a b, htc_soConn_comm L _ b (origin d)]
  rw [heq]
  exact (htc_triangle_le_sq _).trans_lt (ENNReal.pow_lt_top
    (htc_tsum_sqrtOf_cube_lt_top (by omega) f (fun x => htc_soConn_nonneg L _ _ x) hK
      (by linarith) hτ))

end StatMech.Percolation
