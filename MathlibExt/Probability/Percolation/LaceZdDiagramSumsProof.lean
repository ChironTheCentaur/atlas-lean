/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceTwoSidedBootstrap

/-!
# Lace expansion, part G3b: the open bubble of `lzd_ZdDiagramSums_abs` by Parseval

Packet P37-G3b of the nearest-neighbour route to mean-field behaviour of percolation on `ℤ^d`.
P37-G3a (`LaceTwoSidedBootstrap.lean`) left the named `Prop` `lzd_ZdDiagramSums_abs d K A`: under
the two-sided bootstrap hypothesis (`2dp ≤ 2`, `sup_k |τ̂_p(k)| (1 - D̂(k)) ≤ 8`, `f₃ ≤ K`), four
families of box diagram sums are bounded by powers of `A β_d`.

This file proves the first of the four, the **open bubble**
`∑_{x ∈ Λ_n} (1 - δ_{0,x}) τ_p(0,x)² ≤ 256 β_d` for `d ≥ 16`, by Parseval, and reduces
`lzd_ZdDiagramSums_abs` to three narrower named `Prop`s.

## What is proved

* `lzs_integral_ft_sq_e`, `lzs_tsum_mul_shift`: **shifted Parseval** for a summable even
  `f ≥ 0` on `ℤ^d`: `∑_a f(a) f(a + w) = (2π)^{-d} Re ∫ f̂(k)² e^{ik·w} dk`.
* `lzs_sum_e_nb`: `∑_{e : |e| = 1} e^{ik·e} = 2d D̂(k)`, over the `2d` unit vectors `lzs_nb`.
* `lzs_tsum_g_sq`: with `g(x) = ∑_{|e|=1} f(x - e)`,
  `∑_x g(x)² = (2π)^{-d} ∫ (Re f̂)² (2d D̂)²`.
* `lzs_integral_bubble_le`: under `|τ̂_p|(1 - D̂) ≤ 8`,
  `∫ (Re τ̂_p)² D̂² ≤ 64 ∫ D̂² / (1 - D̂)²` (a.e. `1 - D̂ > 0` on the torus).
* `lzs_bubble`: **the open bubble.** Under `lzs_FirstBond d`, `d ≥ 16`, `0 ≤ p < p_c`,
  `2dp ≤ 2` and `f₂^{abs}(p) ≤ 8`: for every box `Λ_n`,
  `∑_{x ∈ Λ_n} (1 - δ_{0,x}) τ_p(0,x)² ≤ 256 β_d`.
* `lzs_zdDiagramSums_abs`: `lzd_ZdDiagramSums_abs d K A` for `A ≥ 256`, `d ≥ 16`, from
  `lzs_FirstBond d`, `lzs_WeightedBubble d K A` and `lzs_DiagramSumsN d K A`.
* `lzs_highDimPercolation`: P37-G3a's capstone `ltb_highDimPercolation` with
  `lzd_ZdDiagramSums_abs` replaced by those three `Prop`s.

## Named `Prop`s (open)

* `lzs_FirstBond d`: `τ_p(0, x) ≤ p ∑_{|e|=1} τ_p(e, x)` for `x ≠ 0` (an open path from `0` to
  `x ≠ 0` starts with an open bond `{0, e}` and continues off it; union bound and independence).
  **Probabilistic**, not deterministic: the packet's "zero probability" route needs it for the
  very first diagram. It is the standard `τ_+ ≤ 2dp D * τ` (P37-E3 listed it).
* `lzs_WeightedBubble d K A`: the `(1 - cos k·x)`-weighted open bubble `≤ A β_d (1 - D̂(k))`.
* `lzs_DiagramSumsN d K A`: the `N ≥ 0` diagrams `top(H_N)` of P37-D, unweighted
  `≤ (A β_d)^{N+1}` and weighted `≤ (A β_d)^{max(N,1)} (1 - D̂(k))`.

## Scope and findings

* The bubble needs only `f₁` and `f₂^{abs}`; `f₃` is not used.
* **Weighted diagrams and `f₃`.** The only bootstrap input that controls `(1 - cos k·x)`-weighted
  sums is `f₃`, through `|Δ_k τ̂_p(l)| ≤ f₃ U_{μ_p}(k, l)`. P37-A's weight `U_μ(k,l)` carries the
  prefactor `1 - μ D̂(k)`, which at `k → 0` tends to `1 - μ_p = 1/χ(p) > 0`, not to `0`. A direct
  Fourier bound on the weighted bubble therefore gives `O(β_d)(1 - μ_p D̂(k))`, which is **not**
  `≤ C β_d (1 - D̂(k))` uniformly for small `k` at fixed `p < p_c`. The weighted half of
  `lzd_ZdDiagramSums_abs` needs a different route (x-space second moments, or a change to
  the weight); it is not settled here. Not a claim that the `Prop` is false: physically the
  weighted bubble is `≤ C β_d (1 - D̂(k))` for `d > 6`.
* The `N ≥ 1` diagrams are the Hara–Slade core estimate (multi-session).

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 4 and 5.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Real

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Shifted Parseval on `ℤ^d` -/

section Parseval

variable (f : Site d → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f)
include hf0 hfs

/-- `f̂(k)² = ∑_{a,b} f(a) f(b) e^{ik·(a+b)}`. -/
theorem lzs_ft_sq (k : Fin d → ℝ) :
    htc_ft f k ^ 2 = ∑' z : Site d × Site d, ((f z.1 * f z.2 : ℝ) : ℂ) * htc_e k (z.1 + z.2) := by
  set g : Site d → ℂ := fun x => (f x : ℂ) * htc_e k x
  have hg := htc_summable_norm_term f hf0 hfs k
  rw [sq, htc_ft, tsum_mul_tsum_of_summable_norm hg hg]
  refine tsum_congr fun z => ?_
  simp only [htc_e_add]
  push_cast; ring

/-- `∫ f̂² e_w = (2π)^d ∑_{a + b + w = 0} f(a) f(b)`. -/
theorem lzs_integral_ft_sq_e (w : Site d) :
    ∫ k, htc_ft f k ^ 2 * htc_e k w ∂htc_torus d = ((2 * π : ℂ)) ^ d *
      ∑' z : Site d × Site d, ((f z.1 * f z.2 * (if z.1 + z.2 + w = 0 then 1 else 0) : ℝ) : ℂ) := by
  set F : Site d × Site d → (Fin d → ℝ) → ℂ := fun z k =>
    ((f z.1 * f z.2 : ℝ) : ℂ) * htc_e k (z.1 + z.2 + w)
  have hFint : ∀ z, Integrable (F z) (htc_torus d) := by
    intro z
    refine Integrable.const_mul ?_ _
    refine Integrable.of_bound (htc_continuous_e _).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun k => (htc_norm_e k _).le
  have hnorm : ∀ z, ∫ k, ‖F z k‖ ∂htc_torus d = f z.1 * f z.2 * (htc_torus d).real Set.univ := by
    intro z
    have : ∀ k, ‖F z k‖ = f z.1 * f z.2 := fun k => by
      simp only [F, norm_mul, htc_norm_e, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (mul_nonneg (hf0 z.1) (hf0 z.2))]
    simp only [this, integral_const, smul_eq_mul, mul_comm]
  have hFsum : Summable fun z => ∫ k, ‖F z k‖ ∂htc_torus d := by
    simp_rw [hnorm]
    exact (htc_summable_prod2 f hf0 hfs).mul_right _
  have hsq : ∀ k, htc_ft f k ^ 2 * htc_e k w = ∑' z, F z k := by
    intro k
    rw [lzs_ft_sq f hf0 hfs, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    simp only [F, htc_e_add]
    ring
  simp_rw [hsq]
  rw [← integral_tsum_of_summable_integral_norm hFint hFsum, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  simp only [F, integral_const_mul, htc_integral_e]
  split_ifs <;> push_cast <;> ring

/-- **Shifted Parseval.** For even `f`, `∑_a f(a) f(a + w) = (2π)^{-d} Re ∫ f̂² e_w`. -/
theorem lzs_tsum_mul_shift (heven : ∀ x, f (-x) = f x) (w : Site d) :
    ∑' a, f a * f (a + w) =
      ((2 * π) ^ d)⁻¹ * (∫ k, htc_ft f k ^ 2 * htc_e k w ∂htc_torus d).re := by
  set T : Site d × Site d → ℝ := fun z => f z.1 * f z.2 * (if z.1 + z.2 + w = 0 then 1 else 0)
  have hT0 : ∀ z, 0 ≤ T z := fun z => by
    have := hf0 z.1; have := hf0 z.2
    simp only [T]; split_ifs <;> positivity
  have hTs : Summable T := by
    refine (htc_summable_prod2 f hf0 hfs).of_nonneg_of_le hT0 fun z => ?_
    have := mul_nonneg (hf0 z.1) (hf0 z.2)
    simp only [T]; split_ifs <;> linarith
  have hre : (∫ k, htc_ft f k ^ 2 * htc_e k w ∂htc_torus d).re = (2 * π) ^ d * ∑' z, T z := by
    rw [lzs_integral_ft_sq_e f hf0 hfs, ← Complex.ofReal_tsum]
    have : ((2 * π : ℂ)) ^ d = (((2 * π) ^ d : ℝ) : ℂ) := by push_cast; ring
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hpos : (0 : ℝ) < (2 * π) ^ d := by positivity
  rw [hre, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul, hTs.tsum_prod' (fun a =>
    hTs.comp_injective (Prod.mk_right_injective a))]
  refine tsum_congr fun a => ?_
  rw [tsum_eq_single (-(a + w))]
  · have h0 : a + -(a + w) + w = 0 := by abel
    simp only [T, h0, ite_true, mul_one]
    rw [show -(a + w) = -(a + w) from rfl, heven]
  · intro b hb
    have : a + b + w ≠ 0 := fun h => hb (by
      have : b = -(a + w) := by
        have h' : b = -(a + w) + (a + b + w) := by abel
        rw [h', h, add_zero]
      exact this)
    simp [T, this]

end Parseval

/-! ## B. The `2d` nearest neighbours of the origin -/

/-- The unit vectors `±e_i`, indexed by `(i, b)`: `e_i` for `b = true`, `-e_i` for `b = false`. -/
def lzs_nb (j : Fin d × Bool) : Site d :=
  if j.2 then Pi.single j.1 1 else -Pi.single j.1 1

theorem lzs_dot_single (k : Fin d → ℝ) (i : Fin d) :
    htc_dot k (Pi.single i 1 : Site d) = k i := by
  classical
  unfold htc_dot
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem lzs_dot_neg (k : Fin d → ℝ) (x : Site d) : htc_dot k (-x) = -htc_dot k x := by
  simp [htc_dot, Finset.sum_neg_distrib]

theorem lzs_e_pm (k : Fin d → ℝ) (i : Fin d) :
    htc_e k (Pi.single i 1) + htc_e k (-Pi.single i 1) = ((2 * Real.cos (k i) : ℝ) : ℂ) := by
  rw [htc_e, htc_e, lzs_dot_neg, lzs_dot_single]
  rw [Complex.exp_mul_I, Complex.exp_mul_I]
  push_cast
  rw [Complex.cos_neg, Complex.sin_neg]
  ring

/-- `∑_{|e| = 1} e^{ik·e} = 2d D̂(k)`. -/
theorem lzs_sum_e_nb (hd : 0 < d) (k : Fin d → ℝ) :
    ∑ j : Fin d × Bool, htc_e k (lzs_nb j) = ((2 * d * htc_Dhat k : ℝ) : ℂ) := by
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [Fintype.sum_prod_type]
  have : ∀ i : Fin d, ∑ b : Bool, htc_e k (lzs_nb (i, b)) = ((2 * Real.cos (k i) : ℝ) : ℂ) := by
    intro i
    rw [Fintype.sum_bool]
    simp only [lzs_nb, ite_true, Bool.false_eq_true, ite_false]
    exact lzs_e_pm k i
  simp_rw [this]
  rw [← Complex.ofReal_sum]
  congr 1
  unfold htc_Dhat
  rw [← Finset.mul_sum]
  field_simp

/-- `∑_{|e| = 1} e^{-ik·e} = 2d D̂(k)`. -/
theorem lzs_sum_e_neg_nb (hd : 0 < d) (k : Fin d → ℝ) :
    ∑ j : Fin d × Bool, htc_e k (-lzs_nb j) = ((2 * d * htc_Dhat k : ℝ) : ℂ) := by
  rw [← lzs_sum_e_nb hd k, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_bool, Fintype.sum_bool]
  simp only [lzs_nb, ite_true, Bool.false_eq_true, ite_false, neg_neg]
  ring

/-! ## C. `∑_x g(x)²` for `g = ∑_{|e|=1} f(· - e)` -/

section Sq

variable (f : Site d → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) (hfs : Summable f)
  (heven : ∀ x, f (-x) = f x)

/-- `g(x) = ∑_{|e| = 1} f(x - e)`. -/
def lzs_g (x : Site d) : ℝ := ∑ j : Fin d × Bool, f (x - lzs_nb j)

include hf0 hf1 hfs in
theorem lzs_summable_shift_mul (u v : Site d) : Summable fun x => f (x - u) * f (x - v) := by
  have hs : Summable fun x => f (x - u) :=
    (Equiv.subRight u).summable_iff.mpr hfs
  refine hs.of_nonneg_of_le (fun x => mul_nonneg (hf0 _) (hf0 _)) fun x => ?_
  calc f (x - u) * f (x - v) ≤ f (x - u) * 1 :=
        mul_le_mul_of_nonneg_left (hf1 _) (hf0 _)
    _ = f (x - u) := mul_one _

include hf0 hfs heven in
theorem lzs_tsum_shift_mul (u v : Site d) :
    ∑' x, f (x - u) * f (x - v) =
      ((2 * π) ^ d)⁻¹ * (∫ k, htc_ft f k ^ 2 * htc_e k (u - v) ∂htc_torus d).re := by
  rw [← lzs_tsum_mul_shift f hf0 hfs heven, ← (Equiv.addRight u).tsum_eq]
  refine tsum_congr fun a => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  congr 1
  abel_nf

include hf0 hf1 hfs in
theorem lzs_summable_g_sq : Summable fun x => lzs_g f x ^ 2 := by
  have : (fun x => lzs_g f x ^ 2) = fun x => ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      f (x - lzs_nb j) * f (x - lzs_nb j') := by
    funext x; rw [lzs_g, sq, Finset.sum_mul_sum]
  rw [this]
  exact summable_sum fun j _ => summable_sum fun j' _ =>
    lzs_summable_shift_mul f hf0 hf1 hfs _ _

theorem lzs_integrable_ft_sq_e (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f) (w : Site d) :
    Integrable (fun k => htc_ft f k ^ 2 * htc_e k w) (htc_torus d) := by
  have hc : Continuous fun k => htc_ft f k ^ 2 * htc_e k w :=
    ((htc_continuous_ft f hf0 hfs).pow 2).mul (htc_continuous_e w)
  have hbound : ∀ k, ‖htc_ft f k‖ ≤ ∑' x, f x := fun k => by
    refine (norm_tsum_le_tsum_norm (htc_summable_norm_term f hf0 hfs k)).trans (le_of_eq ?_)
    refine tsum_congr fun x => ?_
    rw [norm_mul, htc_norm_e, mul_one, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]
  refine Integrable.of_bound hc.aestronglyMeasurable ((∑' x, f x) ^ 2)
    (Eventually.of_forall fun k => ?_)
  rw [norm_mul, htc_norm_e, mul_one, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbound k) 2

include hf0 hf1 hfs heven in
/-- **`∑_x g(x)² = (2π)^{-d} ∫ (Re f̂)² (2d D̂)²`.** -/
theorem lzs_tsum_g_sq (hd : 0 < d) :
    ∑' x, lzs_g f x ^ 2 =
      ((2 * π) ^ d)⁻¹ * ∫ k, (htc_ft f k).re ^ 2 * (2 * d * htc_Dhat k) ^ 2 ∂htc_torus d := by
  have hexp : ∀ x, lzs_g f x ^ 2 = ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      f (x - lzs_nb j) * f (x - lzs_nb j') := fun x => by
    rw [lzs_g, sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [Summable.tsum_finsetSum fun j _ => summable_sum fun j' _ =>
    lzs_summable_shift_mul f hf0 hf1 hfs _ _]
  simp_rw [Summable.tsum_finsetSum fun j' _ => lzs_summable_shift_mul f hf0 hf1 hfs _ _]
  simp_rw [lzs_tsum_shift_mul f hf0 hfs heven]
  have hint := fun w => lzs_integrable_ft_sq_e f hf0 hfs w
  have hpt : ∀ k, ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      htc_ft f k ^ 2 * htc_e k (lzs_nb j - lzs_nb j') =
        (((htc_ft f k).re ^ 2 * (2 * d * htc_Dhat k) ^ 2 : ℝ) : ℂ) := by
    intro k
    have hR : htc_ft f k = ((htc_ft f k).re : ℂ) :=
      Complex.ext (by simp) (by simp [htc_ft_im_eq_zero f hf0 hfs heven k])
    have hsplit : ∀ j j' : Fin d × Bool, htc_ft f k ^ 2 * htc_e k (lzs_nb j - lzs_nb j') =
        htc_ft f k ^ 2 * (htc_e k (lzs_nb j) * htc_e k (-lzs_nb j')) := fun j j' => by
      rw [sub_eq_add_neg, htc_e_add]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, lzs_sum_e_nb hd k,
      lzs_sum_e_neg_nb hd k]
    rw [hR]
    push_cast
    simp only [Complex.ofReal_re]
    ring
  have hsum : ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
      ((2 * π) ^ d)⁻¹ * (∫ k, htc_ft f k ^ 2 * htc_e k (lzs_nb j - lzs_nb j') ∂htc_torus d).re =
        ((2 * π) ^ d)⁻¹ * (∫ k, ∑ j : Fin d × Bool, ∑ j' : Fin d × Bool,
          htc_ft f k ^ 2 * htc_e k (lzs_nb j - lzs_nb j') ∂htc_torus d).re := by
    rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hint _]
    simp_rw [integral_finsetSum _ fun j' _ => hint _]
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
  rw [hsum]
  simp_rw [hpt]
  rw [integral_complex_ofReal, Complex.ofReal_re]

end Sq

/-! ## D. The open bubble -/

/-- **Named `Prop`: the first bond.** For `0 ≤ p ≤ 1` and `x ≠ 0`,
`τ_p(0, x) ≤ p ∑_{|e| = 1} τ_p(e, x)`: an open self-avoiding path from `0` to `x` starts with an
open bond `{0, e}` and continues from `e` to `x` off that bond (union bound over `e`, then
independence of the bond from the rest). Probabilistic; this is `τ_+ ≤ 2dp D * τ`. -/
def lzs_FirstBond (d : ℕ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 → ∀ x : Site d, x ≠ 0 →
    tri_conn d p (origin d) x ≤ p * ∑ j : Fin d × Bool, tri_conn d p (lzs_nb j) x

theorem lzs_firstBond_g (hFB : lzs_FirstBond d) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {x : Site d} (hx : x ≠ 0) :
    tri_conn d p (origin d) x ≤ p * lzs_g (tri_conn d p (origin d)) x := by
  refine (hFB p hp0 hp1 x hx).trans_eq ?_
  unfold lzs_g
  congr 1
  exact Finset.sum_congr rfl fun j _ => tbr_conn_sub p x (lzs_nb j)

/-- Almost everywhere on the torus, `1 - D̂(k) > 0`. -/
theorem lzs_ae_one_sub_Dhat_pos (hd : 0 < d) : ∀ᵐ k ∂htc_torus d, 0 < 1 - htc_Dhat k := by
  filter_upwards [htc_ae_torus] with k hk
  refine lt_of_lt_of_le ?_ (htc_one_sub_Dhat_ge hd k fun i => (hk i).1)
  have hpi : 0 < π := Real.pi_pos
  exact mul_pos (by positivity)
    (Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hk i).2) _)

/-- **The bubble integral.** Under `f₂^{abs}(p) ≤ 8`,
`∫ (Re τ̂_p)² D̂² ≤ 64 ∫ D̂² / (1 - D̂)²` (`d ≥ 16`, so the right side is integrable). -/
theorem lzs_integral_bubble_le (hd : 16 ≤ d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h2 : lsb_f2_abs d p ≤ 8) :
    ∫ k, (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 ∂htc_torus d ≤
      64 * ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus d := by
  have hd0 : 0 < d := by omega
  obtain ⟨hI, -⟩ := lsb_integral_Dhat_pow_div_le hd0 1 2 (by omega)
  set f := tri_conn d p (origin d)
  have hf0 : ∀ x, 0 ≤ f x := tri_conn_nonneg d p _
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have hcont : Continuous fun k => (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 :=
    ((Complex.continuous_re.comp (htc_continuous_ft f hf0 hfs)).pow 2).mul
      (lsb_continuous_Dhat.pow 2)
  have hint : Integrable (fun k => (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2) (htc_torus d) := by
    refine Integrable.of_bound hcont.aestronglyMeasurable (tri_chi d p ^ 2)
      (Eventually.of_forall fun k => ?_)
    have hR := lsb_abs_tauHat_re_le hd0 hp0 hp k
    have hD := lsb_abs_Dhat_le hd0 k
    rw [Real.norm_of_nonneg (by positivity)]
    have hR2 : (htc_tauHat d p k).re ^ 2 ≤ tri_chi d p ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hR 2
    have hD2 : htc_Dhat k ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hD
    calc _ ≤ tri_chi d p ^ 2 * 1 :=
          mul_le_mul hR2 hD2 (sq_nonneg _) (sq_nonneg _)
      _ = _ := mul_one _
  rw [← integral_const_mul]
  refine integral_mono_ae hint (hI.const_mul 64) ?_
  filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with k hk
  have hg : |(htc_tauHat d p k).re| * (1 - htc_Dhat k) ≤ 8 :=
    (ltb_absG_le_f2_abs hd0 hp0 hp k).trans h2
  have hg0 : 0 ≤ |(htc_tauHat d p k).re| * (1 - htc_Dhat k) := mul_nonneg (abs_nonneg _) hk.le
  have hsq : (htc_tauHat d p k).re ^ 2 * (1 - htc_Dhat k) ^ 2 ≤ 64 := by
    have := pow_le_pow_left₀ hg0 hg 2
    rw [mul_pow, sq_abs] at this
    linarith
  have hu : 0 < (1 - htc_Dhat k) ^ 2 := by positivity
  change (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 ≤
    64 * (htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2)
  rw [show 2 * 1 = 2 from rfl, mul_div_assoc', le_div_iff₀ hu]
  calc (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 * (1 - htc_Dhat k) ^ 2 =
        ((htc_tauHat d p k).re ^ 2 * (1 - htc_Dhat k) ^ 2) * htc_Dhat k ^ 2 := by ring
    _ ≤ 64 * htc_Dhat k ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- **The open bubble.** Under `lzs_FirstBond d`, for `d ≥ 16`, `0 ≤ p < p_c`, `2dp ≤ 2` and
`f₂^{abs}(p) ≤ 8`: `∑_{x ∈ Λ_n} (1 - δ_{0,x}) τ_p(0, x)² ≤ 256 β_d` for every box `Λ_n`. -/
theorem lzs_bubble (hd : 16 ≤ d) (hFB : lzs_FirstBond d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (n : ℕ) :
    ∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 ≤
      256 * lbc_beta d := by
  classical
  have hd0 : 0 < d := by omega
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set f := tri_conn d p (origin d) with hf
  have hf0 : ∀ x, 0 ≤ f x := tri_conn_nonneg d p _
  have hf1 : ∀ x, f x ≤ 1 := anT_conn_le_one p _
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have heven : ∀ x, f (-x) = f x := htc_conn_neg p
  set F : Site d → ℝ := fun x => (if x = 0 then 0 else 1) * f x ^ 2 with hFdef
  have hF0 : ∀ x, 0 ≤ F x := fun x => by
    simp only [F]; split_ifs <;> positivity
  have hFg : ∀ x, F x ≤ p ^ 2 * lzs_g f x ^ 2 := fun x => by
    simp only [F]
    split_ifs with hx
    · rw [zero_mul]; positivity
    · rw [one_mul, ← mul_pow]
      exact pow_le_pow_left₀ (hf0 x) (lzs_firstBond_g hFB hp0 hp1 hx) 2
  have hgs := lzs_summable_g_sq f hf0 hf1 hfs
  have hFs : Summable F := (hgs.mul_left (p ^ 2)).of_nonneg_of_le hF0 hFg
  have hbox : ∑ x : lbc_Box d n, (1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2 =
      ∑ x : lbc_Box d n, F x.1 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have ht : lzd_t d p n (lzd_o d n) x = f x.1 := rfl
    rw [ht]
    simp only [F, lei_delta, lzd_o]
    congr 1
    by_cases hx : x.1 = 0
    · have : (⟨0, lbc_zero_mem_box d n⟩ : lbc_Box d n) = x := Subtype.ext hx.symm
      simp [this, hx]
    · have : (⟨0, lbc_zero_mem_box d n⟩ : lbc_Box d n) ≠ x := fun h => hx (by rw [← h])
      simp [this, hx]
  have hle_tsum : ∑ x : lbc_Box d n, F x.1 ≤ ∑' x, F x := by
    have hmap := Finset.sum_map (Finset.univ : Finset (lbc_Box d n))
      (Function.Embedding.subtype _) F
    simp only [Function.Embedding.coe_subtype] at hmap
    rw [← hmap]
    exact hFs.sum_le_tsum _ fun x _ => hF0 x
  have htsum : ∑' x, F x ≤ p ^ 2 * ∑' x, lzs_g f x ^ 2 := by
    rw [← tsum_mul_left]
    exact hFs.tsum_le_tsum hFg (hgs.mul_left _)
  set c : ℝ := ((2 * π) ^ d)⁻¹ with hc
  have hc0 : 0 < c := by have := Real.pi_pos; positivity
  set J : ℝ := ∫ k, (htc_tauHat d p k).re ^ 2 * htc_Dhat k ^ 2 ∂htc_torus d with hJdef
  set I2 : ℝ := ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 2 ∂htc_torus d
  set I3 : ℝ := ∫ k, htc_Dhat k ^ (2 * 1) / (1 - htc_Dhat k) ^ 3 ∂htc_torus d
  have hg2 : ∑' x, lzs_g f x ^ 2 = c * ((2 * d) ^ 2 * J) := by
    rw [lzs_tsum_g_sq f hf0 hf1 hfs heven hd0, hJdef, ← integral_const_mul ((2 * (d : ℝ)) ^ 2)]
    congr 1
    congr 1
    funext k
    simp only [htc_tauHat, f]
    ring
  have hJ0 : 0 ≤ J := integral_nonneg fun k => by positivity
  have hJ : J ≤ 64 * I2 := lzs_integral_bubble_le hd hp0 hp h2
  have hI3 : 0 ≤ I3 := integral_nonneg fun k => div_nonneg
    (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
    (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 k) _)
  have hbeta : lbc_beta d = c * (I2 + I3) := by
    unfold lbc_beta; rw [hc, div_eq_inv_mul]
  have hf1' : (2 * d * p) ^ 2 ≤ 4 := by
    have h0 : 0 ≤ 2 * d * p := by positivity
    have : 2 * d * p ≤ 2 := h1
    nlinarith
  rw [hbox, hbeta]
  calc ∑ x : lbc_Box d n, F x.1 ≤ p ^ 2 * (c * ((2 * d) ^ 2 * J)) :=
        hle_tsum.trans (htsum.trans_eq (by rw [hg2]))
    _ = c * ((2 * d * p) ^ 2 * J) := by ring
    _ ≤ c * (4 * J) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hf1' hJ0) hc0.le
    _ ≤ c * (4 * (64 * I2)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hJ (by norm_num)) hc0.le
    _ ≤ 256 * (c * (I2 + I3)) := by nlinarith

/-! ## E. The remaining diagram sums and the reduction -/

/-- **Named `Prop`: the weighted open bubble.** Under the two-sided bootstrap hypothesis, for
every box and every `k`, `∑_x (1 - cos k·x)(1 - δ_{0,x}) τ_p(0,x)² ≤ A β_d (1 - D̂(k))`.
The second conjunct of `ltb_ZdSumsAt`. -/
def lzs_WeightedBubble (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ (n : ℕ) (k : Fin d → ℝ), ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
        ((1 - lei_delta (lzd_o d n) x) * lzd_t d p n (lzd_o d n) x ^ 2) ≤
      A * lbc_beta d * (1 - htc_Dhat k)

/-- **Named `Prop`: the `N`-th diagrams.** Under the two-sided bootstrap hypothesis, for every
box and `N`, `∑_x top(H_N^{(x)})(0) ≤ (A β_d)^{N+1}` and the `(1 - cos k·x)`-weighted sum is
`≤ (A β_d)^{max(N,1)} (1 - D̂(k))`. The third conjunct of `ltb_ZdSumsAt`. -/
def lzs_DiagramSumsN (d : ℕ) (K A : ℝ) : Prop :=
  ∀ p : ℝ, 0 ≤ p → p < pc d → lsb_f1 d p ≤ 2 → lsb_f2_abs d p ≤ 8 → lsb_f3 d p ≤ K →
    ∀ n N : ℕ,
      (∑ x : lbc_Box d n,
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ (N + 1)) ∧
      ∀ k : Fin d → ℝ, ∑ x : lbc_Box d n, (1 - Real.cos (htc_dot k x.1)) *
          lzd_top (lbc_boxQ d n p) (lzd_t d p n)
            (lzd_H (lbc_boxQ d n p) (lzd_t d p n) x N) (lzd_o d n) ≤
        (A * lbc_beta d) ^ max N 1 * (1 - htc_Dhat k)

/-- `lzs_WeightedBubble` is implied by `lzd_ZdDiagramSums_abs` (it is not stronger). -/
theorem lzs_weightedBubble_of {K A : ℝ} (h : lzd_ZdDiagramSums_abs d K A) :
    lzs_WeightedBubble d K A := fun p hp0 hp h1 h2 h3 n =>
  (h p hp0 hp h1 h2 h3 n).2.1

/-- `lzs_DiagramSumsN` is implied by `lzd_ZdDiagramSums_abs` (it is not stronger). -/
theorem lzs_diagramSumsN_of {K A : ℝ} (h : lzd_ZdDiagramSums_abs d K A) :
    lzs_DiagramSumsN d K A := fun p hp0 hp h1 h2 h3 n =>
  (h p hp0 hp h1 h2 h3 n).2.2

/-- **`lzd_ZdDiagramSums_abs` from the first bond, the weighted bubble and the `N`-th
diagrams**, for `d ≥ 16` and `A ≥ 256`: the open bubble is proved (`lzs_bubble`). -/
theorem lzs_zdDiagramSums_abs (hd : 16 ≤ d) {K A : ℝ} (hA : 256 ≤ A) (hFB : lzs_FirstBond d)
    (hW : lzs_WeightedBubble d K A) (hN : lzs_DiagramSumsN d K A) :
    lzd_ZdDiagramSums_abs d K A := by
  intro p hp0 hp h1 h2 h3 n
  refine ⟨?_, hW p hp0 hp h1 h2 h3 n, fun N => hN p hp0 hp h1 h2 h3 n N⟩
  exact (lzs_bubble hd hFB hp0 hp h1 h2 n).trans
    (mul_le_mul_of_nonneg_right hA (lbc_beta_nonneg (by omega)))

/-- The lace `Prop`s after G3b: P37-G3a's `ltb_LacePropsAbs` with `lzd_ZdDiagramSums_abs`
replaced by `lzs_FirstBond`, `lzs_WeightedBubble` and `lzs_DiagramSumsN`. -/
def lzs_LaceProps (d : ℕ) (K A : ℝ) : Prop :=
  lbx_BoxConvergence d ∧ lbx_XSpaceIdentity d ∧ lzd_BoxTauLe d ∧ lzs_FirstBond d ∧
    lzs_WeightedBubble d K A ∧ lzs_DiagramSumsN d K A

/-- **Mean-field critical behaviour of nearest-neighbour percolation on `ℤ^d`, `d ≥ d₁`**, from
`lzs_LaceProps` (`K ≥ 1000`, `A ≥ 256`): `γ = 1`, `β = 1`, `δ = 2`, `θ(p_c) = 0`, `Δ = 2`. -/
theorem lzs_highDimPercolation {K A : ℝ} (hK : 1000 ≤ K) (hA : 256 ≤ A) {d₀ : ℕ}
    (h : ∀ d ≥ d₀, lzs_LaceProps d K A) :
    ∃ d₁ : ℕ, ∀ d ≥ d₁, hdp_MeanFieldExponents d :=
  ltb_highDimPercolation hK (by linarith) (d₀ := max d₀ 16) fun d hd => by
    obtain ⟨hC, hX, hT, hFB, hW, hN⟩ := h d (le_trans (le_max_left _ _) hd)
    exact ⟨hC, hX, hT, lzs_zdDiagramSums_abs (le_trans (le_max_right _ _) hd) hA hFB hW hN⟩

end StatMech.Percolation
