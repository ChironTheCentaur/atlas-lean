/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HighDimTriangleCondition
public import MathlibExt.Probability.Percolation.AizenmanNewmanTriangle
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.MeanInequalities

/-!
# The triangle condition from a Fourier infrared bound, and the lace-expansion bootstrap

For nearest-neighbour bond percolation on `ℤ^d` this file proves, unconditionally,
the two analytic halves of the Hara–Slade route to the triangle condition `∇(p_c) < ∞`.
Only the lace expansion itself (the expansion identity and its diagrammatic bounds) is left
as a named hypothesis.

## Main results

* `htc_triangle_eq_integral`: Parseval for the triangle,
  `∑_{a,b} f(a) f(b-a) f(b) = (2π)^{-d} ∫_{(-π,π]^d} f̂(k)^3 dk`, for even summable `f ≥ 0`.
* `htc_triangle_le_of_fourierIR`: if `τ̂_p(k) (1 - D̂(k)) ≤ C`, then `∇(p)` is bounded by
  `(2π)^{-d} ∫ (Cπ²/2)^3 ∏ |k_i|^{-6/d}`. That integral is finite exactly when `d > 6`.
* `htc_triangleCondition_of_fourierIR`: a uniform infrared bound below `p_c`
  (`htc_FourierIRBound`) gives `tri_TriangleCondition d` for `d > 6`. This passes to `p_c` by
  left-continuity of each `τ_p(0, x)`.
* `htc_bootstrap`: the forbidden-region (continuity) lemma.
* `htc_continuousOn_bootF`: the bootstrap function `F(p) = sup_k τ̂_p(k)(1 - D̂(k))` is
  continuous on `[0, r]` for every `r < p_c`, with `|F(q) - F(p)| ≤ 2(χ(q) - χ(p))`.
* `htc_bootF_zero`: `F(0) ≤ 2`, since `τ_0(0, x) = δ_{0x}` (`htc_conn_zero`).
* `htc_fourierIR_of_laceExpansion`: the lace-expansion bounds (`htc_LaceExpansionBounds`) close
  the bootstrap `F ≤ 8 ⇒ F ≤ 7`, so `htc_FourierIRBound` holds with `C = 7`.
* `htc_triangleCondition_of_laceExpansion`: `htc_LaceExpansionBounds d → ∇(p_c) < ∞`, `d > 6`.

## Scope

`htc_FourierIRBound` and `htc_LaceExpansionBounds` are named `Prop`s and are **not proved here**.
`htc_LaceExpansionBounds` states the expansion identity together with the diagrammatic bounds
`|Π̂| ≤ 1/4` and `|Π̂(0) - Π̂(k)| ≤ (1/4)(1 - D̂(k))` under the bootstrap hypothesis. The
identity alone is empty, since any `τ̂` defines some `Π̂`; all the content is in the bounds.
For nearest-neighbour bonds the literature proves those bounds only in high dimension:
`d ≥ 19` (Hara–Slade 1990) and `d ≥ 11` (Fitzner–van der Hofstad 2017). For the spread-out model
they hold for every `d > 6` and large range. The present file states the bounds for
nearest-neighbour bonds. With `d > 6` assumed, they are therefore a hypothesis about an open
regime when `7 ≤ d ≤ 10`.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 4–5 and 9.
* R. Fitzner, R. van der Hofstad, *Mean-field behavior for nearest-neighbor percolation in
  d > 10*, Electron. J. Probab. 22 (2017) paper 43.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BigOperators

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. The torus `(-π, π]^d` and its characters -/

/-- Lebesgue measure on the box `(-π, π]^d`, as a product measure on `ℝ^d`. -/
def htc_torus (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d => volume.restrict (Ioc (-π) π)

instance (d : ℕ) : IsFiniteMeasure (htc_torus d) := by
  unfold htc_torus; infer_instance

/-- `k · x = ∑_i k_i x_i`. -/
def htc_dot (k : Fin d → ℝ) (x : Site d) : ℝ := ∑ i, k i * (x i : ℝ)

/-- The character `e_x(k) = exp(i k · x)`. -/
def htc_e (k : Fin d → ℝ) (x : Site d) : ℂ := Complex.exp (↑(htc_dot k x) * Complex.I)

theorem htc_norm_e (k : Fin d → ℝ) (x : Site d) : ‖htc_e k x‖ = 1 := by
  rw [htc_e, Complex.norm_exp_ofReal_mul_I]

theorem htc_e_add (k : Fin d → ℝ) (x y : Site d) : htc_e k (x + y) = htc_e k x * htc_e k y := by
  rw [htc_e, htc_e, htc_e, ← Complex.exp_add]
  congr 1
  simp only [htc_dot, Pi.add_apply, Int.cast_add, mul_add, Finset.sum_add_distrib]
  push_cast; ring

theorem htc_continuous_e (x : Site d) : Continuous fun k : Fin d → ℝ => htc_e k x := by
  unfold htc_e htc_dot
  fun_prop

/-- **One-dimensional orthogonality.** `∫_{-π}^{π} e^{imt} dt = 2π [m = 0]`. -/
theorem htc_integral_exp_int (m : ℤ) :
    ∫ t in Ioc (-π) π, Complex.exp (↑(t * m) * Complex.I) =
      if m = 0 then (2 * π : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by linarith [pi_pos])]
  split_ifs with hm
  · subst hm
    simp only [Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const]
    rw [Complex.real_smul]; push_cast; ring
  · have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    have h := integral_exp_mul_complex (a := -π) (b := π) hc
    have hfun : (fun t : ℝ => Complex.exp (↑(t * m) * Complex.I)) =
        fun t : ℝ => Complex.exp ((m : ℂ) * Complex.I * t) := by
      funext t; congr 1; push_cast; ring
    rw [hfun, h]
    have h2 : Complex.exp ((m : ℂ) * Complex.I * ↑π) =
        Complex.exp ((m : ℂ) * Complex.I * ↑(-π)) := by
      have : (m : ℂ) * Complex.I * ↑π = (m : ℂ) * Complex.I * ↑(-π) + m * (2 * π * Complex.I) := by
        push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [h2, sub_self, zero_div]

/-- **Orthogonality of characters on the torus.** `∫ e_x dk = (2π)^d [x = 0]`. -/
theorem htc_integral_e (x : Site d) :
    ∫ k, htc_e k x ∂htc_torus d = if x = 0 then ((2 * π : ℂ)) ^ d else 0 := by
  have hprod : ∀ k : Fin d → ℝ, htc_e k x =
      ∏ i, Complex.exp (↑(k i * (x i : ℝ)) * Complex.I) := by
    intro k
    rw [htc_e, htc_dot, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
  simp_rw [hprod]
  unfold htc_torus
  rw [integral_fintype_prod_eq_prod (f := fun i (t : ℝ) => Complex.exp (↑(t * (x i : ℝ)) *
    Complex.I))]
  simp_rw [htc_integral_exp_int]
  split_ifs with hx
  · subst hx; simp
  · obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h; push Not at h; exact hx (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ## B. The Fourier transform of a summable `f ≥ 0` and its cube -/

/-- `f̂(k) = ∑_x f(x) e^{ik·x}`. -/
def htc_ft (f : Site d → ℝ) (k : Fin d → ℝ) : ℂ := ∑' x, (f x : ℂ) * htc_e k x

section FT

variable (f : Site d → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f)
include hf0 hfs

theorem htc_summable_norm_term (k : Fin d → ℝ) :
    Summable fun x => ‖(f x : ℂ) * htc_e k x‖ := by
  refine hfs.congr fun x => ?_
  rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]

theorem htc_summable_prod2 : Summable fun z : Site d × Site d => f z.1 * f z.2 := by
  have h : Summable fun x => ‖f x‖ := hfs.congr fun x => (Real.norm_of_nonneg (hf0 x)).symm
  exact summable_mul_of_summable_norm h h

theorem htc_summable_prod3 :
    Summable fun z : (Site d × Site d) × Site d => f z.1.1 * f z.1.2 * f z.2 := by
  have h : Summable fun x => ‖f x‖ := hfs.congr fun x => (Real.norm_of_nonneg (hf0 x)).symm
  have h2 : Summable fun z : Site d × Site d => ‖f z.1 * f z.2‖ :=
    (htc_summable_prod2 f hf0 hfs).congr fun z =>
      (Real.norm_of_nonneg (mul_nonneg (hf0 _) (hf0 _))).symm
  exact summable_mul_of_summable_norm h2 h

/-- **The cube as a triple sum.** `f̂(k)³ = ∑_{a,b,c} f(a) f(b) f(c) e^{ik·(a+b+c)}`. -/
theorem htc_ft_cube (k : Fin d → ℝ) :
    htc_ft f k ^ 3 = ∑' z : (Site d × Site d) × Site d,
      ((f z.1.1 * f z.1.2 * f z.2 : ℝ) : ℂ) * htc_e k (z.1.1 + z.1.2 + z.2) := by
  set g : Site d → ℂ := fun x => (f x : ℂ) * htc_e k x
  have hg := htc_summable_norm_term f hf0 hfs k
  have hg2 : Summable fun z : Site d × Site d => ‖g z.1 * g z.2‖ := by
    refine (htc_summable_prod2 f hf0 hfs).congr fun z => ?_
    simp only [g, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hf0 _)]
  rw [pow_three', htc_ft, tsum_mul_tsum_of_summable_norm hg hg,
    tsum_mul_tsum_of_summable_norm hg2 hg]
  refine tsum_congr fun z => ?_
  simp only [g, htc_e_add]
  push_cast; ring

/-- **Integral of the cube.** `∫ f̂³ = (2π)^d ∑_{a+b+c=0} f(a) f(b) f(c)`. -/
theorem htc_integral_ft_cube :
    ∫ k, htc_ft f k ^ 3 ∂htc_torus d = ((2 * π : ℂ)) ^ d * ∑' z : (Site d × Site d) × Site d,
      ((f z.1.1 * f z.1.2 * f z.2 * (if z.1.1 + z.1.2 + z.2 = 0 then 1 else 0) : ℝ) : ℂ) := by
  set F : (Site d × Site d) × Site d → (Fin d → ℝ) → ℂ := fun z k =>
    ((f z.1.1 * f z.1.2 * f z.2 : ℝ) : ℂ) * htc_e k (z.1.1 + z.1.2 + z.2)
  have hFint : ∀ z, Integrable (F z) (htc_torus d) := by
    intro z
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (htc_continuous_e _).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun k => (htc_norm_e k _).le
  have hnorm : ∀ z, ∫ k, ‖F z k‖ ∂htc_torus d =
      f z.1.1 * f z.1.2 * f z.2 * (htc_torus d).real univ := by
    intro z
    have : ∀ k, ‖F z k‖ = f z.1.1 * f z.1.2 * f z.2 := fun k => by
      simp only [F, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hf0 _)]
    simp only [this, integral_const, smul_eq_mul, mul_comm]
  have hFsum : Summable fun z => ∫ k, ‖F z k‖ ∂htc_torus d := by
    simp_rw [hnorm]
    exact (htc_summable_prod3 f hf0 hfs).mul_right _
  have hcube : ∀ k, htc_ft f k ^ 3 = ∑' z, F z k := htc_ft_cube f hf0 hfs
  simp_rw [hcube]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [F, integral_const_mul, htc_integral_e]
  split_ifs <;> push_cast <;> ring

/-- **The triangle of an even `f` as a torus integral.**
`∑_{a,b} f(a) f(b-a) f(b) = (2π)^{-d} ∫ f̂³` (the integral is real). -/
theorem htc_triangle_eq_integral (heven : ∀ x, f (-x) = f x) :
    ∑' a : Site d, ∑' b : Site d, ENNReal.ofReal (f a) * ENNReal.ofReal (f (b - a)) *
        ENNReal.ofReal (f b) =
      ENNReal.ofReal (((2 * π) ^ d)⁻¹ * (∫ k, htc_ft f k ^ 3 ∂htc_torus d).re) := by
  set T : (Site d × Site d) × Site d → ℝ := fun z =>
    f z.1.1 * f z.1.2 * f z.2 * (if z.1.1 + z.1.2 + z.2 = 0 then 1 else 0)
  have hT0 : ∀ z, 0 ≤ T z := fun z => by
    have := hf0 z.1.1; have := hf0 z.1.2; have := hf0 z.2
    simp only [T]; split_ifs <;> positivity
  have hTs : Summable T := by
    refine (htc_summable_prod3 f hf0 hfs).of_nonneg_of_le hT0 fun z => ?_
    have := hf0 z.1.1; have := hf0 z.1.2; have := hf0 z.2
    simp only [T]; split_ifs <;> nlinarith [mul_nonneg (mul_nonneg ‹0 ≤ f z.1.1› ‹0 ≤ f z.1.2›)
      ‹0 ≤ f z.2›]
  have hre : (∫ k, htc_ft f k ^ 3 ∂htc_torus d).re = (2 * π) ^ d * ∑' z, T z := by
    rw [htc_integral_ft_cube f hf0 hfs, ← Complex.ofReal_tsum]
    have : ((2 * π : ℂ)) ^ d = (((2 * π) ^ d : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : (0 : ℝ) < (2 * π) ^ d := by positivity
  rw [hre, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul,
    ENNReal.ofReal_tsum_of_nonneg hT0 hTs, tsum_prod', tsum_prod']
  refine tsum_congr fun a => ?_
  have hin : ∀ b' : Site d, ∑' c : Site d, ENNReal.ofReal (T ((a, b'), c)) =
      ENNReal.ofReal (f a) * ENNReal.ofReal (f b') * ENNReal.ofReal (f (b' + a)) := by
    intro b'
    rw [tsum_eq_single (-(a + b'))]
    · have h0 : a + b' + -(a + b') = 0 := by abel
      simp only [T, h0, ite_true, mul_one]
      rw [ENNReal.ofReal_mul (mul_nonneg (hf0 a) (hf0 b')), ENNReal.ofReal_mul (hf0 a), heven,
        add_comm a b']
    · intro c hc
      have : a + b' + c ≠ 0 := fun h => hc (eq_neg_of_add_eq_zero_right h)
      simp [T, this]
  simp_rw [hin]
  rw [← (Equiv.addRight a).tsum_eq]
  simp only [Equiv.coe_addRight, add_sub_cancel_right]

/-- **An even `f` has a real Fourier transform.** -/
theorem htc_ft_im_eq_zero (heven : ∀ x, f (-x) = f x) (k : Fin d → ℝ) :
    (htc_ft f k).im = 0 := by
  have hs : Summable fun x => (f x : ℂ) * htc_e k x :=
    (htc_summable_norm_term f hf0 hfs k).of_norm
  have him : ∀ x, ((f x : ℂ) * htc_e k x).im = f x * Real.sin (htc_dot k x) := by
    intro x
    rw [htc_e, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hdot : ∀ x, htc_dot k (-x) = -htc_dot k x := by
    intro x; simp [htc_dot, Finset.sum_neg_distrib]
  have h1 : (htc_ft f k).im = ∑' x, f x * Real.sin (htc_dot k x) := by
    rw [htc_ft, Complex.im_tsum hs]; simp_rw [him]
  have h2 : ∑' x, f x * Real.sin (htc_dot k x) = ∑' x, -(f x * Real.sin (htc_dot k x)) := by
    conv_lhs => rw [← (Equiv.neg (Site d)).tsum_eq]
    refine tsum_congr fun x => ?_
    simp [hdot, heven, Real.sin_neg]
  rw [tsum_neg] at h2
  rw [h1]; linarith

/-- For an even `f`, `Re(f̂³) = (Re f̂)³`. -/
theorem htc_ft_cube_re (heven : ∀ x, f (-x) = f x) (k : Fin d → ℝ) :
    (htc_ft f k ^ 3).re = (htc_ft f k).re ^ 3 := by
  have h : htc_ft f k = ((htc_ft f k).re : ℂ) :=
    Complex.ext (by simp) (by simp [htc_ft_im_eq_zero f hf0 hfs heven k])
  rw [h]; norm_cast

theorem htc_continuous_ft : Continuous (htc_ft f) := by
  unfold htc_ft
  refine continuous_tsum (fun x => continuous_const.mul (htc_continuous_e x)) hfs fun x k => ?_
  rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]

end FT

/-! ## C. The infrared majorant is integrable exactly when `d > 6` -/

/-- `1 - cos t ≥ (2/π²) t²` on `[-π, π]`. -/
theorem htc_one_sub_cos_ge {t : ℝ} (ht : |t| ≤ π) : 2 / π ^ 2 * t ^ 2 ≤ 1 - Real.cos t := by
  have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
    have h := Real.cos_two_mul (t / 2)
    have h2 := Real.sin_sq_add_cos_sq (t / 2)
    rw [show 2 * (t / 2) = t by ring] at h
    nlinarith
  have hx0 : 0 ≤ |t / 2| := abs_nonneg _
  have hx1 : |t / 2| ≤ π / 2 := by rw [abs_div, abs_two]; linarith
  have hsin := Real.mul_le_sin hx0 hx1
  have hsq : Real.sin (t / 2) ^ 2 = Real.sin |t / 2| ^ 2 := by
    rcases le_total 0 (t / 2) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
  have hpi := Real.pi_pos
  have h0 : 0 ≤ 2 / π * |t / 2| := by positivity
  have : (2 / π * |t / 2|) ^ 2 ≤ Real.sin |t / 2| ^ 2 := pow_le_pow_left₀ h0 hsin 2
  have ht2 : (2 / π * |t / 2|) ^ 2 = t ^ 2 / π ^ 2 := by
    rw [mul_pow, sq_abs]; field_simp
  rw [hcos, hsq]
  rw [ht2] at this
  have : 2 / π ^ 2 * t ^ 2 = 2 * (t ^ 2 / π ^ 2) := by ring
  linarith

/-- The Fourier transform `D̂(k) = (1/d) ∑_i cos k_i` of the nearest-neighbour step. -/
def htc_Dhat (k : Fin d → ℝ) : ℝ := (1 / (d : ℝ)) * ∑ i, Real.cos (k i)

/-- **Lower bound on `1 - D̂`.** On `[-π, π]^d`, `1 - D̂(k) ≥ (2/π²) ∏_i |k_i|^{2/d}`
(the quadratic bound plus AM–GM). -/
theorem htc_one_sub_Dhat_ge (hd : 0 < d) (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π) :
    2 / π ^ 2 * ∏ i, |k i| ^ (2 / (d : ℝ)) ≤ 1 - htc_Dhat k := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hw : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  have hgm := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (fun _ : Fin d => 1 / (d : ℝ)) (fun i => k i ^ 2) (fun _ _ => by positivity) hw
    (fun i _ => sq_nonneg _)
  have hpow : ∀ i, (k i ^ 2) ^ (1 / (d : ℝ)) = |k i| ^ (2 / (d : ℝ)) := by
    intro i
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; push_cast; ring
  simp only [hpow] at hgm
  have h1 : 1 - htc_Dhat k = (1 / (d : ℝ)) * ∑ i, (1 - Real.cos (k i)) := by
    rw [htc_Dhat, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_sub]; field_simp
  have h2 : (1 / (d : ℝ)) * ∑ i, 2 / π ^ 2 * k i ^ 2 ≤ (1 / (d : ℝ)) * ∑ i, (1 - Real.cos (k i)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => htc_one_sub_cos_ge (hk i))
      (by positivity)
  rw [h1]
  calc 2 / π ^ 2 * ∏ i, |k i| ^ (2 / (d : ℝ))
      ≤ 2 / π ^ 2 * ∑ i, 1 / (d : ℝ) * k i ^ 2 :=
        mul_le_mul_of_nonneg_left hgm (by positivity)
    _ = (1 / (d : ℝ)) * ∑ i, 2 / π ^ 2 * k i ^ 2 := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := h2

/-- `t ↦ |t|^r` is integrable on `(-π, π]` for `r > -1`. -/
theorem htc_integrableOn_abs_rpow {r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun t : ℝ => |t| ^ r) (Ioc (-π) π) := by
  have hpos : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume 0 π := by
    refine (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := π) hr).congr ?_
    intro t ht
    rw [uIoc_of_le Real.pi_pos.le] at ht
    simp only [abs_of_pos ht.1]
  have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume (-π) 0 := by
    have h := (IntervalIntegrable.iff_comp_neg (f := fun t : ℝ => |t| ^ r) (a := 0) (b := π)
      (by simp)).mp hpos
    simp only [abs_neg, neg_zero] at h
    exact h.symm
  have := hneg.trans hpos
  rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos])] at this

/-- The infrared majorant `(Cπ²/2)³ ∏_i |k_i|^{-6/d}`. -/
def htc_IRMajorant (d : ℕ) (C : ℝ) (k : Fin d → ℝ) : ℝ :=
  (C * π ^ 2 / 2) ^ 3 * ∏ i, |k i| ^ (-(6 / (d : ℝ)))

/-- **The majorant is integrable on the torus iff-direction we need: `d > 6`.** Each factor is
`|t|^{-6/d}` with `-6/d > -1`. -/
theorem htc_integrable_IRMajorant (hd : 6 < d) (C : ℝ) :
    Integrable (htc_IRMajorant d C) (htc_torus d) := by
  have hdR : (6 : ℝ) < d := by exact_mod_cast hd
  have hr : -1 < -(6 / (d : ℝ)) := by
    rw [neg_lt_neg_iff, div_lt_one (by linarith)]; exact hdR
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => volume.restrict (Ioc (-π) π))
    (f := fun _ (t : ℝ) => |t| ^ (-(6 / (d : ℝ)))) fun _ => htc_integrableOn_abs_rpow hr
  exact h.const_mul _

/-- **Pointwise IR bound on the cube.** If `v (1 - D̂(k)) ≤ C` at a point of the torus with no
zero coordinate, then `v³ ≤ (Cπ²/2)³ ∏ |k_i|^{-6/d}`. -/
theorem htc_cube_le_majorant (hd : 0 < d) {C v : ℝ} (hC : 0 ≤ C) (k : Fin d → ℝ)
    (hk : ∀ i, |k i| ≤ π) (hk0 : ∀ i, k i ≠ 0) (hv : v * (1 - htc_Dhat k) ≤ C) :
    v ^ 3 ≤ htc_IRMajorant d C k := by
  have hpi := Real.pi_pos
  set P : ℝ := ∏ i, |k i| ^ (2 / (d : ℝ)) with hP
  have hP0 : 0 < P := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hk0 i)) _
  have hL := htc_one_sub_Dhat_ge hd k hk
  rw [← hP] at hL
  have hcP : 0 < 2 / π ^ 2 * P := by positivity
  have hmaj : htc_IRMajorant d C k = (C / (2 / π ^ 2 * P)) ^ 3 := by
    have hprod : ∏ i, |k i| ^ (-(6 / (d : ℝ))) = (P ^ 3)⁻¹ := by
      rw [hP, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_neg (abs_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; push_cast; ring
    rw [htc_IRMajorant, hprod]
    field_simp
  rw [hmaj]
  rcases le_or_gt v 0 with hv0 | hv0
  · have : v ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) hv0
    exact this.trans (by positivity)
  · have hle : v ≤ C / (2 / π ^ 2 * P) := by
      rw [le_div_iff₀ hcP]
      calc v * (2 / π ^ 2 * P) ≤ v * (1 - htc_Dhat k) := mul_le_mul_of_nonneg_left hL hv0.le
        _ ≤ C := hv
    exact pow_le_pow_left₀ hv0.le hle 3

/-- Almost every point of the torus lies in `[-π, π]^d` and has no zero coordinate. -/
theorem htc_ae_torus :
    ∀ᵐ k ∂htc_torus d, ∀ i, |k i| ≤ π ∧ k i ≠ 0 := by
  rw [ae_all_iff]
  intro i
  have h1 : ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), |t| ≤ π ∧ t ≠ 0 := by
    have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := -π) (b := π))
    have hne : ∀ᵐ t ∂(volume.restrict (Ioc (-π) π)), t ≠ 0 := by
      rw [ae_iff]
      simp only [ne_eq, not_not, ofPred_eq_eq_singleton]
      rw [Measure.restrict_apply (measurableSet_singleton 0)]
      exact measure_mono_null inter_subset_left (Real.volume_singleton)
    filter_upwards [hmem, hne] with t ht ht0
    exact ⟨abs_le.mpr ⟨ht.1.le, ht.2⟩, ht0⟩
  unfold htc_torus
  exact (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin d => volume.restrict (Ioc (-π) π))
    (i := i)).eventually h1

/-! ## D. Percolation: the Fourier infrared bound gives the triangle condition for `d > 6` -/

/-- The Fourier transform `τ̂_p(k) = ∑_x τ_p(0,x) e^{ik·x}` of the two-point function. -/
def htc_tauHat (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℂ := htc_ft (tri_conn d p (origin d)) k

theorem htc_conn_neg (p : ℝ) (x : Site d) :
    tri_conn d p (origin d) (-x) = tri_conn d p (origin d) x := by
  rw [htc_conn_comm, tbr_conn_sub p (origin d) (-x)]
  congr 1; funext i; simp [origin]

/-- `∇(p) = ∑_{a,b} τ(0,a) τ(0,b-a) τ(0,b)` for every `p`. -/
theorem htc_triangle_eq_conv (p : ℝ) :
    tri_triangle d p = ∑' a : Site d, ∑' b : Site d,
      ENNReal.ofReal (tri_conn d p (origin d) a) *
        ENNReal.ofReal (tri_conn d p (origin d) (b - a)) *
        ENNReal.ofReal (tri_conn d p (origin d) b) := by
  unfold tri_triangle
  refine tsum_congr fun a => tsum_congr fun b => ?_
  rw [tbr_conn_sub p b a, htc_conn_comm p b (origin d)]

/-- **Below `p_c`: Fourier IR bound ⇒ bound on `∇(p)`.** For `d > 6`, `0 ≤ p < p_c` and
`Re τ̂_p(k) (1 - D̂(k)) ≤ C` for all `k`, `∇(p) ≤ (2π)^{-d} ∫ (Cπ²/2)³ ∏|k_i|^{-6/d}`, a bound
depending only on `C` and `d`. -/
theorem htc_triangle_le_of_fourierIR (hd : 6 < d) {p C : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (hC : 0 ≤ C) (hIR : ∀ k, (htc_tauHat d p k).re * (1 - htc_Dhat k) ≤ C) :
    tri_triangle d p ≤
      ENNReal.ofReal (((2 * π) ^ d)⁻¹ * ∫ k, htc_IRMajorant d C k ∂htc_torus d) := by
  have hd0 : 0 < d := by omega
  set f : Site d → ℝ := tri_conn d p (origin d)
  have hf0 : ∀ x, 0 ≤ f x := tri_conn_nonneg d p _
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have heven : ∀ x, f (-x) = f x := htc_conn_neg p
  rw [htc_triangle_eq_conv, htc_triangle_eq_integral f hf0 hfs heven]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hbound : ∀ k, ‖htc_ft f k‖ ≤ ∑' x, f x := fun k => by
    refine (norm_tsum_le_tsum_norm (htc_summable_norm_term f hf0 hfs k)).trans (le_of_eq ?_)
    refine tsum_congr fun x => ?_
    rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]
  have hint : Integrable (fun k => htc_ft f k ^ 3) (htc_torus d) := by
    refine Integrable.of_bound ((htc_continuous_ft f hf0 hfs).pow 3).aestronglyMeasurable
      ((∑' x, f x) ^ 3) (Eventually.of_forall fun k => ?_)
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hbound k) 3
  change RCLike.re (∫ k, htc_ft f k ^ 3 ∂htc_torus d) ≤ _
  rw [← integral_re hint]
  refine integral_mono_ae hint.re (htc_integrable_IRMajorant hd C) ?_
  filter_upwards [htc_ae_torus] with k hk
  change (htc_ft f k ^ 3).re ≤ _
  rw [htc_ft_cube_re f hf0 hfs heven]
  exact htc_cube_le_majorant hd0 hC k (fun i => (hk i).1) (fun i => (hk i).2) (hIR k)

/-- **Left continuity of `τ_p(0,x)` in `p`.** For `0 < q ≤ 1`, `τ_p(0,x) → τ_q(0,x)` as
`p ↑ q`: `τ` is nondecreasing, and `τ_q(0,x)` is the limit of the box connection probabilities,
which are polynomials in `p`. -/
theorem htc_conn_tendsto_left (x : Site d) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun p => tri_conn d p (origin d) x) (𝓝[<] q) (𝓝 (tri_conn d q (origin d) x)) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · -- lower side: a box connection probability already exceeds `a`
    have hq' : q.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
    set w : ℕ → ℝ → ℝ := fun n t => prob t ((edgesWithinFinset (boxFinset d n)).restrict ''
      withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x)
    have hw_eq : ∀ n {t : ℝ} (ht0 : 0 ≤ t) (ht' : t.toNNReal ≤ 1), w n t =
        (bernoulliProductMeasure (E := Sym2 (Site d)) t.toNNReal ht').real
          (withinConnEvent d (boxFinset d n : Set (Site d)) (origin d) x) := by
      intro n t ht0 ht'
      rw [realProb_cylinder_eq_prob t.toNNReal ht' _ _ (withinConn_dependsOn _ _ _),
        Real.coe_toNNReal _ ht0]
    have hlim := tbr_tendsto_within (d := d) q.toNNReal hq' x
    rw [← tri_conn_of_le_one hq1] at hlim
    obtain ⟨n, hn⟩ := (hlim.eventually (lt_mem_nhds ha)).exists
    rw [← hw_eq n hq0.le hq'] at hn
    have hcont : ContinuousAt (w n) q :=
      (hasDerivAt_realProb_cylinder_pivotal _ (isIncreasing_withinConnEvent _ _ _) _ q
        ).continuousAt
    have hev : ∀ᶠ t in 𝓝 q, a < w n t := hcont.eventually (lt_mem_nhds hn)
    filter_upwards [nhdsWithin_le_nhds hev, Ioo_mem_nhdsLT hq0] with t ht ht'
    have ht1 : t ≤ 1 := ht'.2.le.trans hq1
    have htn : t.toNNReal ≤ 1 := by rwa [Real.toNNReal_le_one]
    rw [hw_eq n ht'.1.le htn] at ht
    exact ht.trans_le (tbr_within_le_conn ht1 htn _ _ _)
  · -- upper side: monotonicity
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (tri_conn_mono (le_of_lt ht) hq1 _ _).trans_lt ha

/-- **The Fourier infrared bound below `p_c`** for nearest-neighbour percolation:
`Re τ̂_p(k) (1 - D̂(k)) ≤ C` for all `0 ≤ p < p_c` and all `k`, with `C` independent of `p`.
**Not proved here.** It is the conclusion of the lace-expansion bootstrap (Hara–Slade 1990;
for nearest-neighbour bonds in high `d`, Fitzner–van der Hofstad 2017 for `d ≥ 11`). -/
def htc_FourierIRBound (d : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → p < pc d → ∀ k : Fin d → ℝ,
    (htc_tauHat d p k).re * (1 - htc_Dhat k) ≤ C

/-- **Fourier IR bound ⇒ triangle condition, `d > 6`.** The bound on `∇(p)` below `p_c` does
not depend on `p`, and `∇(p_c)` is the limit of its finite partial sums from the left. -/
theorem htc_triangleCondition_of_fourierIR (hd : 6 < d) (h : htc_FourierIRBound d) :
    tri_TriangleCondition d := by
  obtain ⟨C, hC, hIR⟩ := h
  have hd0 : 0 < d := by omega
  set B : ℝ≥0∞ := ENNReal.ofReal (((2 * π) ^ d)⁻¹ * ∫ k, htc_IRMajorant d C k ∂htc_torus d)
  have hpc0 : (0 : ℝ) < pc d := by exact_mod_cast pc_pos hd0
  have hpc1 : (pc d : ℝ) ≤ 1 := tri_pc_le_one d
  set g : ℝ → Site d × Site d → ℝ := fun p z =>
    tri_conn d p (origin d) z.1 * tri_conn d p (origin d) (z.2 - z.1) *
      tri_conn d p (origin d) z.2
  have hg0 : ∀ p z, 0 ≤ g p z := fun p z => by
    have := tri_conn_nonneg d p (origin d) z.1
    have := tri_conn_nonneg d p (origin d) (z.2 - z.1)
    have := tri_conn_nonneg d p (origin d) z.2
    simp only [g]; positivity
  have htri : ∀ p, tri_triangle d p = ∑' z : Site d × Site d, ENNReal.ofReal (g p z) := by
    intro p
    rw [htc_triangle_eq_conv, tsum_prod']
    refine tsum_congr fun a => tsum_congr fun b => ?_
    have h1 := tri_conn_nonneg d p (origin d) a
    have h2 := tri_conn_nonneg d p (origin d) (b - a)
    simp only [g]
    rw [ENNReal.ofReal_mul (mul_nonneg h1 h2), ENNReal.ofReal_mul h1]
  have hbelow : ∀ p : ℝ, 0 ≤ p → p < pc d → tri_triangle d p ≤ B := fun p hp0 hp =>
    htc_triangle_le_of_fourierIR hd hp0 hp hC (hIR p hp0 hp)
  have hle : tri_triangle d (pc d) ≤ B := by
    rw [htri, tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => hg0 _ z]
    have hlim : Tendsto (fun p => ∑ z ∈ s, g p z) (𝓝[<] (pc d : ℝ))
        (𝓝 (∑ z ∈ s, g (pc d) z)) := by
      refine tendsto_finsetSum _ fun z _ => ?_
      have h1 := htc_conn_tendsto_left (d := d) z.1 hpc0 hpc1
      have h2 := htc_conn_tendsto_left (d := d) (z.2 - z.1) hpc0 hpc1
      have h3 := htc_conn_tendsto_left (d := d) z.2 hpc0 hpc1
      exact (h1.mul h2).mul h3
    refine le_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
    filter_upwards [Ioo_mem_nhdsLT hpc0] with p hp
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => hg0 _ z]
    exact (sum_le_tsum s).trans ((htri p).symm.le.trans (hbelow p hp.1.le hp.2))
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-! ## E. The bootstrap: lace-expansion bounds give the Fourier infrared bound -/

/-- **The bootstrap (continuity) lemma.** If `f` is continuous on every `[0, r] ⊂ [0, q)`,
`f(0) ≤ a < b`, and `f(p) ≤ b ⇒ f(p) ≤ a` on `[0, q)`, then `f ≤ a` on `[0, q)`: the interval
`(a, b]` is a forbidden region that a continuous function starting below it cannot cross. -/
theorem htc_bootstrap {f : ℝ → ℝ} {q a b : ℝ} (hab : a < b)
    (hf : ∀ r, r < q → ContinuousOn f (Icc 0 r)) (h0 : f 0 ≤ a)
    (himp : ∀ p, 0 ≤ p → p < q → f p ≤ b → f p ≤ a) :
    ∀ p, 0 ≤ p → p < q → f p ≤ a := by
  intro p hp0 hpq
  by_contra hpa
  push Not at hpa
  have hpb : b < f p := by
    by_contra h; push Not at h; exact absurd (himp p hp0 hpq h) (not_le.mpr hpa)
  have hmid : (a + b) / 2 ∈ Icc (f 0) (f p) := ⟨by linarith, by linarith⟩
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hp0 (hf p hpq) hmid
  have := himp r hr.1 (lt_of_le_of_lt hr.2 hpq) (by rw [hfr]; linarith)
  rw [hfr] at this; linarith

/-- **The improvement step, as algebra.** Write `A = 1 + Π̂(k)`, `A₀ = 1 + Π̂(0)`, `μ = 2dp`,
`D = D̂(k)`. If `τ̂(1 - μDA) = A`, `μA₀ < 1`, `|A - 1|, |A₀ - 1| ≤ β ≤ 1/4` and
`|A₀ - A| ≤ β(1 - D)`, then `τ̂ (1 - D) ≤ 7`. -/
theorem htc_improve {μ D A A0 t β : ℝ} (hμ : 0 ≤ μ) (_hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (hD1 : D ≤ 1) (hD2 : -1 ≤ D) (hA : |A - 1| ≤ β) (hA0 : |A0 - 1| ≤ β)
    (hdiff : |A0 - A| ≤ β * (1 - D)) (hμA0 : μ * A0 < 1) (ht : t * (1 - μ * D * A) = A) :
    t * (1 - D) ≤ 7 := by
  have hA' := abs_le.mp hA
  have hA0' := abs_le.mp hA0
  have hdiff' := abs_le.mp hdiff
  set Den := 1 - μ * D * A with hDen
  have hsplit : Den = (1 - μ * A0) + μ * A0 * (1 - D) + μ * D * (A0 - A) := by ring
  -- `μ D (A₀ - A) ≥ -μ β (1 - D)`
  have hcross : -(μ * (β * (1 - D))) ≤ μ * D * (A0 - A) := by
    have h1 : |D * (A0 - A)| ≤ β * (1 - D) := by
      rw [abs_mul]
      calc |D| * |A0 - A| ≤ 1 * |A0 - A| :=
            mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hD2, hD1⟩) (abs_nonneg _)
        _ ≤ β * (1 - D) := by rw [one_mul]; exact hdiff
    have h2 := (abs_le.mp h1).1
    nlinarith
  have hlow : (1 - μ * A0) + μ * (1 - D) / 2 ≤ Den := by
    rw [hsplit]
    have : μ * (1 - D) / 2 ≤ μ * A0 * (1 - D) - μ * (β * (1 - D)) := by
      have h1D : 0 ≤ 1 - D := by linarith
      have : (1 : ℝ) / 2 ≤ A0 - β := by linarith
      nlinarith [mul_nonneg hμ h1D]
    linarith
  have h1D : 0 ≤ 1 - D := by linarith
  have hpos1 : 0 < 1 - μ * A0 := by linarith
  have hDen_pos : 0 < Den := by nlinarith [mul_nonneg hμ h1D]
  have hDen_ge : 3 / 16 * (1 - D) ≤ Den := by
    rcases le_or_gt (1 / 2) μ with hμ2 | hμ2
    · nlinarith [mul_le_mul_of_nonneg_right hμ2 h1D]
    · have : 3 / 8 ≤ 1 - μ * A0 := by nlinarith
      nlinarith [mul_nonneg hμ h1D]
  have htA : t = A / Den := by rw [eq_div_iff hDen_pos.ne']; exact ht
  rw [htA, div_mul_eq_mul_div, div_le_iff₀ hDen_pos]
  nlinarith

/-- `τ̂_p(0) = χ(p)`. -/
theorem htc_tauHat_zero_re (p : ℝ) : (htc_tauHat d p 0).re = tri_chi d p := by
  have he : ∀ x : Site d, htc_e 0 x = 1 := fun x => by simp [htc_e, htc_dot]
  simp only [htc_tauHat, htc_ft, he, mul_one]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re, tri_chi]

theorem htc_Dhat_zero (hd : 0 < d) : htc_Dhat (0 : Fin d → ℝ) = 1 := by
  have : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp [htc_Dhat, this]

theorem htc_Dhat_le_one (hd : 0 < d) (k : Fin d → ℝ) : htc_Dhat k ≤ 1 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold htc_Dhat
  calc 1 / (d : ℝ) * ∑ i, Real.cos (k i) ≤ 1 / (d : ℝ) * ∑ _i : Fin d, (1 : ℝ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Real.cos_le_one _) (by positivity)
    _ = 1 := by simp; field_simp

theorem htc_neg_one_le_Dhat (hd : 0 < d) (k : Fin d → ℝ) : -1 ≤ htc_Dhat k := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  unfold htc_Dhat
  calc (-1 : ℝ) = 1 / (d : ℝ) * ∑ _i : Fin d, (-1 : ℝ) := by simp; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Real.neg_one_le_cos _)
        (by positivity)

/-- **The lace expansion with its diagrammatic bounds**, for nearest-neighbour percolation
(Hara–Slade 1990, in the form of Slade's Saint-Flour notes, Thm 4.x and Prop 5.x): there is a
real lace coefficient `Π̂_p(k)` with
* the expansion identity `τ̂_p(k) (1 - 2dp D̂(k) (1 + Π̂_p(k))) = 1 + Π̂_p(k)` for `0 ≤ p < p_c`;
* the diagrammatic (BK) bounds `|Π̂_p(k)| ≤ 1/4` and `|Π̂_p(0) - Π̂_p(k)| ≤ (1/4)(1 - D̂(k))`
  whenever the bootstrap hypothesis `τ̂_p(k) (1 - D̂(k)) ≤ 8` holds for every `k`.
**Not proved here.** In the literature the bounds hold with `1/4` replaced by `O(1/d)` for
nearest-neighbour bonds in high `d` (and by `O(L^{-d})` in the spread-out model, `d > 6`); the
identity alone is empty (any `τ̂` defines such a `Π̂`), the content is in the bounds. -/
def htc_LaceExpansionBounds (d : ℕ) : Prop :=
  ∃ Pi : ℝ → (Fin d → ℝ) → ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d →
    (∀ k, (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + Pi p k)) = 1 + Pi p k) ∧
    ((∀ k, (htc_tauHat d p k).re * (1 - htc_Dhat k) ≤ 8) →
      ∀ k, |Pi p k| ≤ 1 / 4 ∧ |Pi p 0 - Pi p k| ≤ 1 / 4 * (1 - htc_Dhat k))

/-! ### The bootstrap function and its continuity -/

theorem htc_summable_norm_term_abs (f : Site d → ℝ) (hfs : Summable fun x => |f x|)
    (k : Fin d → ℝ) : Summable fun x => ‖(f x : ℂ) * htc_e k x‖ := by
  refine hfs.congr fun x => ?_
  rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- `‖f̂(k)‖ ≤ ∑ |f|`. -/
theorem htc_norm_ft_le (f : Site d → ℝ) (hfs : Summable fun x => |f x|) (k : Fin d → ℝ) :
    ‖htc_ft f k‖ ≤ ∑' x, |f x| := by
  refine (norm_tsum_le_tsum_norm (htc_summable_norm_term_abs f hfs k)).trans_eq (tsum_congr ?_)
  intro x
  rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]

theorem htc_ft_sub (f g : Site d → ℝ) (hf : Summable fun x => |f x|)
    (hg : Summable fun x => |g x|) (k : Fin d → ℝ) :
    htc_ft f k - htc_ft g k = htc_ft (fun x => f x - g x) k := by
  unfold htc_ft
  rw [← (htc_summable_norm_term_abs f hf k).of_norm.tsum_sub
    (htc_summable_norm_term_abs g hg k).of_norm]
  refine tsum_congr fun x => ?_
  push_cast; ring

/-- The bootstrap quantity `g_p(k) = τ̂_p(k) (1 - D̂(k))`. -/
def htc_bootG (d : ℕ) (p : ℝ) (k : Fin d → ℝ) : ℝ := (htc_tauHat d p k).re * (1 - htc_Dhat k)

/-- The bootstrap function `F(p) = sup_k τ̂_p(k) (1 - D̂(k))`. -/
def htc_bootF (d : ℕ) (p : ℝ) : ℝ := ⨆ k, htc_bootG d p k

theorem htc_abs_one_sub_Dhat (hd : 0 < d) (k : Fin d → ℝ) : |1 - htc_Dhat k| ≤ 2 := by
  have h1 := htc_Dhat_le_one hd k
  have h2 := htc_neg_one_le_Dhat hd k
  rw [abs_le]; constructor <;> linarith

theorem htc_summable_abs_conn (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    Summable fun x : Site d => |tri_conn d p (origin d) x| :=
  (tri_summable_conn hd hp0 hp).congr fun x => (abs_of_nonneg (tri_conn_nonneg d p _ x)).symm

/-- `|τ̂_q(k) - τ̂_p(k)| ≤ χ(q) - χ(p)` for `0 ≤ p ≤ q < p_c`. -/
theorem htc_tauHat_re_sub_le (hd : 0 < d) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < pc d) (k : Fin d → ℝ) :
    |(htc_tauHat d q k).re - (htc_tauHat d p k).re| ≤ tri_chi d q - tri_chi d p := by
  have hq1 : q ≤ 1 := hq.le.trans (tri_pc_le_one d)
  have hp : p < pc d := lt_of_le_of_lt hpq hq
  have hsq := htc_summable_abs_conn hd (hp0.trans hpq) hq
  have hsp := htc_summable_abs_conn hd hp0 hp
  have hmono : ∀ x, tri_conn d p (origin d) x ≤ tri_conn d q (origin d) x :=
    fun x => tri_conn_mono hpq hq1 _ x
  have hsd : Summable fun x => |tri_conn d q (origin d) x - tri_conn d p (origin d) x| :=
    (hsq.sub hsp).congr fun x => by
      rw [abs_of_nonneg (tri_conn_nonneg d q _ x), abs_of_nonneg (tri_conn_nonneg d p _ x),
        abs_of_nonneg (sub_nonneg.mpr (hmono x))]
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold htc_tauHat
  rw [htc_ft_sub _ _ hsq hsp]
  refine (htc_norm_ft_le _ hsd k).trans_eq ?_
  rw [tri_chi, tri_chi, ← (tri_summable_conn hd (hp0.trans hpq) hq).tsum_sub
    (tri_summable_conn hd hp0 hp)]
  exact tsum_congr fun x => abs_of_nonneg (sub_nonneg.mpr (hmono x))

theorem htc_bootG_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k : Fin d → ℝ) :
    htc_bootG d p k ≤ 2 * tri_chi d p := by
  have h1 : |(htc_tauHat d p k).re| ≤ tri_chi d p := by
    refine (Complex.abs_re_le_norm _).trans ((htc_norm_ft_le _
      (htc_summable_abs_conn hd hp0 hp) k).trans_eq ?_)
    exact tsum_congr fun x => abs_of_nonneg (tri_conn_nonneg d p _ x)
  unfold htc_bootG
  calc _ ≤ |(htc_tauHat d p k).re * (1 - htc_Dhat k)| := le_abs_self _
    _ = |(htc_tauHat d p k).re| * |1 - htc_Dhat k| := abs_mul _ _
    _ ≤ tri_chi d p * 2 :=
      mul_le_mul h1 (htc_abs_one_sub_Dhat hd k) (abs_nonneg _) ((abs_nonneg _).trans h1)
    _ = 2 * tri_chi d p := mul_comm _ _

theorem htc_bddAbove_bootG (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    BddAbove (range (htc_bootG d p)) :=
  ⟨2 * tri_chi d p, by rintro _ ⟨k, rfl⟩; exact htc_bootG_le hd hp0 hp k⟩

theorem htc_bootG_le_bootF (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (k : Fin d → ℝ) : htc_bootG d p k ≤ htc_bootF d p :=
  le_ciSup (htc_bddAbove_bootG hd hp0 hp) k

/-- One-sided Lipschitz estimate: `F(q) ≤ F(p) + 2(χ(q) - χ(p))` and vice versa. -/
theorem htc_abs_bootF_sub_le (hd : 0 < d) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q)
    (hq : q < pc d) : |htc_bootF d q - htc_bootF d p| ≤ 2 * (tri_chi d q - tri_chi d p) := by
  have hp : p < pc d := lt_of_le_of_lt hpq hq
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hG : ∀ k, |htc_bootG d q k - htc_bootG d p k| ≤ 2 * (tri_chi d q - tri_chi d p) := by
    intro k
    unfold htc_bootG
    rw [← sub_mul, abs_mul, mul_comm (2 : ℝ)]
    exact mul_le_mul (htc_tauHat_re_sub_le hd hp0 hpq hq k) (htc_abs_one_sub_Dhat hd k)
      (abs_nonneg _) ((abs_nonneg _).trans (htc_tauHat_re_sub_le hd hp0 hpq hq k))
  rw [abs_le]
  constructor
  · have : htc_bootF d p ≤ htc_bootF d q + 2 * (tri_chi d q - tri_chi d p) :=
      ciSup_le fun k => by
        have := (abs_le.mp (hG k)).1
        have := htc_bootG_le_bootF hd hq0 hq k
        linarith
    linarith
  · have : htc_bootF d q ≤ htc_bootF d p + 2 * (tri_chi d q - tri_chi d p) :=
      ciSup_le fun k => by
        have := (abs_le.mp (hG k)).2
        have := htc_bootG_le_bootF hd hp0 hp k
        linarith
    linarith

/-- `F` is continuous on every `[0, r] ⊂ [0, p_c)`. -/
theorem htc_continuousOn_bootF (hd : 0 < d) {r : ℝ} (hr : r < pc d) :
    ContinuousOn (htc_bootF d) (Icc 0 r) := by
  have hchi : ContinuousOn (tri_chi d) (Icc 0 r) := anT_continuousOn_chi hd le_rfl hr
  have hL : ∀ p ∈ Icc (0 : ℝ) r, ∀ q ∈ Icc (0 : ℝ) r,
      |htc_bootF d q - htc_bootF d p| ≤ 2 * |tri_chi d q - tri_chi d p| := by
    intro p hp q hq
    rcases le_total p q with h | h
    · exact (htc_abs_bootF_sub_le hd hp.1 h (lt_of_le_of_lt hq.2 hr)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
    · rw [abs_sub_comm, abs_sub_comm (tri_chi d q)]
      exact (htc_abs_bootF_sub_le hd hq.1 h (lt_of_le_of_lt hp.2 hr)).trans
        (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num))
  intro p hp
  have hc := hchi p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at hc ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (by simpa using hc.const_mul 2)
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [Real.norm_eq_abs]
  exact hL p hp q hq

/-! ### `p = 0`: no open bonds -/

/-- At `p = 0` every bond is closed, so `τ_0(0, x) = δ_{0,x}`. -/
theorem htc_conn_zero (x : Site d) :
    tri_conn d 0 (origin d) x = if x = origin d then 1 else 0 := by
  rw [tri_conn_of_le_one zero_le_one]
  have key : ∀ (q : ℝ≥0) (hq : q ≤ 1), q = 0 →
      (bernoulliProductMeasure (E := Sym2 (Site d)) q hq).real
        {ω | Connected d ω (origin d) x} = if x = origin d then 1 else 0 := by
    intro q hq hq0
    subst hq0
    have hb : bernoulliMeasure 0 hq = Measure.dirac false :=
      ProbabilityTheory.bernoulliMeasure_zero _ _
    rw [bernoulliProductMeasure, hb, Measure.infinitePi_dirac, measureReal_def,
      Measure.dirac_apply]
    have hg : openSubgraph d (fun _ : Sym2 (Site d) => false) = ⊥ := by ext; simp
    have hiff : (fun _ : Sym2 (Site d) => false) ∈ {ω | Connected d ω (origin d) x} ↔
        x = origin d := by
      rw [mem_ofPred_eq, Connected, hg, SimpleGraph.reachable_bot, eq_comm]
    by_cases hx : x = origin d
    · rw [indicator_of_mem (hiff.mpr hx)]; simp [hx]
    · rw [indicator_of_notMem (fun h => hx (hiff.mp h))]; simp [hx]
  exact key _ _ Real.toNNReal_zero

theorem htc_tauHat_zero_p (k : Fin d → ℝ) : htc_tauHat d 0 k = 1 := by
  unfold htc_tauHat htc_ft
  rw [tsum_eq_single (origin d)]
  · simp [htc_conn_zero, htc_e, htc_dot, origin]
  · intro x hx
    simp [htc_conn_zero, hx]

theorem htc_bootF_zero (hd : 0 < d) : htc_bootF d 0 ≤ 2 :=
  ciSup_le fun k => by
    simp only [htc_bootG, htc_tauHat_zero_p, Complex.one_re, one_mul]
    linarith [htc_neg_one_le_Dhat hd k]

/-! ### Assembly -/

/-- **Lace expansion ⇒ infrared bound.** Under the lace-expansion bounds
`htc_LaceExpansionBounds`, the bootstrap closes: `τ̂_p(k) (1 - D̂(k)) ≤ 7` for every
`0 ≤ p < p_c` and every `k`. -/
theorem htc_fourierIR_of_laceExpansion (hd : 0 < d) (h : htc_LaceExpansionBounds d) :
    htc_FourierIRBound d := by
  obtain ⟨Pi, hPi⟩ := h
  have himp : ∀ p : ℝ, 0 ≤ p → p < pc d → htc_bootF d p ≤ 8 → htc_bootF d p ≤ 7 := by
    intro p hp0 hp hF
    obtain ⟨hid, hbd⟩ := hPi p hp0 hp
    have hb := hbd fun k => (htc_bootG_le_bootF hd hp0 hp k).trans hF
    refine ciSup_le fun k => ?_
    have hk := hb k
    have h0 := hb 0
    have hA0 : |(1 + Pi p 0) - 1| ≤ 1 / 4 := by simpa using h0.1
    have hAk : |(1 + Pi p k) - 1| ≤ 1 / 4 := by simpa using hk.1
    have hdiff : |(1 + Pi p 0) - (1 + Pi p k)| ≤ 1 / 4 * (1 - htc_Dhat k) := by
      simpa using hk.2
    have hμ : 0 ≤ 2 * (d : ℝ) * p := by positivity
    have hμA0 : 2 * (d : ℝ) * p * (1 + Pi p 0) < 1 := by
      have hid0 := hid 0
      rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at hid0
      have hchi := tri_chi_pos hd hp0 hp
      have hA0pos : 0 < 1 + Pi p 0 := by
        have := (abs_le.mp h0.1).1; linarith
      by_contra hc
      push Not at hc
      have : tri_chi d p * (1 - 2 * d * p * (1 + Pi p 0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hchi.le (by linarith)
      linarith
    exact htc_improve hμ (by norm_num) le_rfl (htc_Dhat_le_one hd k)
      (htc_neg_one_le_Dhat hd k) hAk hA0 hdiff hμA0 (hid k)
  have hboot := htc_bootstrap (f := htc_bootF d) (q := pc d) (a := 7) (b := 8) (by norm_num)
    (fun r hr => htc_continuousOn_bootF hd hr) ((htc_bootF_zero hd).trans (by norm_num)) himp
  exact ⟨7, by norm_num, fun p hp0 hp k =>
    (htc_bootG_le_bootF hd hp0 hp k).trans (hboot p hp0 hp)⟩

/-- **The triangle condition from the lace expansion**, nearest-neighbour bonds, `d > 6`:
`htc_LaceExpansionBounds d → ∇(p_c) < ∞`. -/
theorem htc_triangleCondition_of_laceExpansion (hd : 6 < d) (h : htc_LaceExpansionBounds d) :
    tri_TriangleCondition d :=
  htc_triangleCondition_of_fourierIR hd (htc_fourierIR_of_laceExpansion (by omega) h)

end StatMech.Percolation
