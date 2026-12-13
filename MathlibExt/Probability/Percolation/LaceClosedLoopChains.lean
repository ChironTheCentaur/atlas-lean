/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.LaceClosedLoopWeighted

/-!
# The weighted box chains (P37-H4)

`lcw_WeightedBoxChains d K G` (P37-H3) is the last named `Prop` of the closed-loop lace route to
mean-field percolation. This file proves it for `d ≥ 40`, every `K` and the `d`-independent
constant `G = lch_G K` (`lch_weightedBoxChains`); the unconditional capstone is in
`HighDimPercolationZeroProp.lean`.

## What is proved

* **A. The weighted two-point function** `f_w(x) = (1 - cos k·x) τ_p(x)`:
  `f̂_w(l) = f̂(l) - (f̂(l + k) + f̂(l - k))/2` (`lch_ft_w`), so `‖f̂_w‖ = |Δ_k F|/2` with
  `F = Re τ̂_p` (`lch_norm_ft_w`), and `f₃ ≤ K` gives `‖f̂_w‖ ≤ 8 K W S_μ` (`lch_Wt_w`),
  `W = 1 - μ_p D̂(k)`, `U_μ = 16 W S_μ`.
* **B. Inversion bounds** with a majorant: `V(x) ≤ (2π)^{-d} ∫ B` and, for even `V`,
  `∑_{j,j'} V(y - e_j - e_j') ≤ (2π)^{-d} ∫ (2d D̂)² B` whenever `‖V̂‖ ≤ B`.
* **C. Torus integrals**, uniform in `k`: `∫ S_μ |F|ⁿ ≤ (2π)^d C_n` for `8(n + 2) ≤ d`
  (`x y zⁿ ≤ x^{n+2} + y^{n+2} + z^{n+2}` and translation invariance), and
  `∫ D̂² |F|² S_μ ≤ (2π)^d Q₂/d` for `d ≥ 32` (`lch_J2_le`, the AM-GM argument of `lwm_J_le`).
* **D. The `ℤ^d` chains.** Weighted chains `f_w ⋆ τ^{⋆n}` in any order have `‖V̂‖ ≤ 8 K W S_μ |F|ⁿ`,
  hence `V ≤ 8 K W C_n` (`lch_Wt_val`). The weighted bond path, the `β_d`-critical one, is
  split by the first bond twice: `τ ⋆ τ ≤ δ + p g_τ + p g_{τ⋆τ}` and
  `f_w(x) ≤ 2p ∑_j f_w(x - e_j) + 2p ∑_j ω(e_j) τ(x - e_j)`, leaving two `D̂` factors (two-bond
  integrals of order `1/d ≤ 8 β_d`) or the explicit `2d (1 - D̂(k)) ≤ 4 d W` (`lch_Ew_zd`).
* **E. The box.** Every box chain is at most the `ℤ^d` convolution at the end points
  (`lch_box2`, `lch_box3`).
* **F.** `lch_weightedBoxChains`: `lcw_WeightedBoxChains d K (lch_G K)` for `d ≥ 40`.

`d ≥ 40` is used only for `∫ (1 - D̂)^{-5} < ∞` (`lsb_integral_Dhat_pow_div_le`, `8m ≤ d`), the
four-line chains.

## References

* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5.
* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
-/

@[expose] public section

noncomputable section

open Finset Real MeasureTheory Filter

namespace StatMech.Percolation

open StatMech.Lattice

/-! ## A. The weighted two-point function and its transform -/

section Weight

variable {d : ℕ}

/-- `f_w(x) = (1 - cos k·x) f(x)`. -/
def lch_w (k : Fin d → ℝ) (f : Site d → ℝ) (x : Site d) : ℝ := (1 - Real.cos (htc_dot k x)) * f x

variable {f : Site d → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f)

include hf0 in
theorem lch_w_nonneg (k : Fin d → ℝ) (x : Site d) : 0 ≤ lch_w k f x :=
  mul_nonneg (sub_nonneg.2 (Real.cos_le_one _)) (hf0 x)

include hf0 in
theorem lch_w_le (k : Fin d → ℝ) (x : Site d) : lch_w k f x ≤ 2 * f x :=
  mul_le_mul_of_nonneg_right (by linarith [Real.neg_one_le_cos (htc_dot k x)]) (hf0 x)

include hf0 hfs in
theorem lch_summable_w (k : Fin d → ℝ) : Summable (lch_w k f) :=
  (hfs.mul_left 2).of_nonneg_of_le (lch_w_nonneg hf0 k) (lch_w_le hf0 k)

theorem lch_w_even (heven : ∀ x, f (-x) = f x) (k : Fin d → ℝ) (x : Site d) :
    lch_w k f (-x) = lch_w k f x := by
  unfold lch_w; rw [lcw_dot_neg, Real.cos_neg, heven]

/-- `e_k + e_{-k} = 2 cos k·x`. -/
theorem lch_e_add_e_neg (k : Fin d → ℝ) (x : Site d) :
    htc_e k x + htc_e (-k) x = 2 * (Real.cos (htc_dot k x) : ℂ) := by
  rw [htc_e, htc_e, lwm_dot_neg_left]
  push_cast
  rw [show -(htc_dot k x : ℂ) * Complex.I = (-(htc_dot k x : ℂ)) * Complex.I by ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  ring

include hf0 hfs in
/-- **The transform of the weighted function.** `f̂_w(l) = f̂(l) - (f̂(l + k) + f̂(l - k))/2`. -/
theorem lch_ft_w (k l : Fin d → ℝ) :
    htc_ft (lch_w k f) l = htc_ft f l - (htc_ft f (l + k) + htc_ft f (l - k)) / 2 := by
  have hs : ∀ l', Summable fun x => (f x : ℂ) * htc_e l' x := fun l' =>
    (htc_summable_norm_term f hf0 hfs l').of_norm
  have hpt : ∀ x, ((lch_w k f x : ℝ) : ℂ) * htc_e l x = (f x : ℂ) * htc_e l x -
      ((f x : ℂ) * htc_e (l + k) x + (f x : ℂ) * htc_e (l - k) x) / 2 := by
    intro x
    have h := lch_e_add_e_neg k x
    rw [sub_eq_add_neg l k, lwm_e_add_left, lwm_e_add_left]
    unfold lch_w
    push_cast at h ⊢
    linear_combination ((f x : ℂ) * htc_e l x / 2) * h
  unfold htc_ft
  rw [tsum_congr hpt, (hs l).tsum_sub (((hs _).add (hs _)).div_const 2), tsum_div_const,
    (hs _).tsum_add (hs _)]

include hf0 hfs in
/-- `‖f̂_w(l)‖ = |Δ_k F(l)| / 2` for even `f`, `F = Re f̂`. -/
theorem lch_norm_ft_w (heven : ∀ x, f (-x) = f x) (k l : Fin d → ℝ) :
    ‖htc_ft (lch_w k f) l‖ = |lsb_lap (fun l => (htc_ft f l).re) k l| / 2 := by
  rw [lch_ft_w hf0 hfs, lwm_ft_eq_re f hf0 hfs heven l, lwm_ft_eq_re f hf0 hfs heven (l + k),
    lwm_ft_eq_re f hf0 hfs heven (l - k)]
  set a := (htc_ft f l).re
  set b := (htc_ft f (l + k)).re
  set c := (htc_ft f (l - k)).re
  have e : ((a : ℂ) - ((b : ℂ) + (c : ℂ)) / 2) = ((-(b + c - 2 * a) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_two]
  rfl

include hf0 hfs in
theorem lch_norm_ft_eq (heven : ∀ x, f (-x) = f x) (l : Fin d → ℝ) :
    ‖htc_ft f l‖ = |(htc_ft f l).re| := by
  rw [lwm_ft_eq_re f hf0 hfs heven l, Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]

end Weight

/-! ## B. Convolutions and the inversion bounds -/

section Conv

variable {d : ℕ}

/-- Nonnegativity, summability and the transform norm of a convolution. -/
theorem lch_conv_data {φ ψ : Site d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφs : Summable φ)
    (hψ0 : ∀ x, 0 ≤ ψ x) (hψs : Summable ψ) :
    (∀ x, 0 ≤ lcw_conv φ ψ x) ∧ Summable (lcw_conv φ ψ) ∧
      ∀ l, ‖htc_ft (lcw_conv φ ψ) l‖ = ‖htc_ft φ l‖ * ‖htc_ft ψ l‖ :=
  ⟨lcw_conv_nonneg hφ0 hψ0, lcw_summable_conv hφ0 hφs hψ0 hψs, fun l => by
    rw [lcw_ft_conv hφ0 hφs hψ0 hψs, norm_mul]⟩

theorem lch_integrable_norm_ft {V : Site d → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVs : Summable V) :
    Integrable (fun l => ‖htc_ft V l‖) (htc_torus d) :=
  lwm_integrable_of_bound_re (htc_continuous_ft V hV0 hVs).norm (∑' x, V x) fun l => by
    rw [abs_norm]; exact lwm_norm_ft_le V hV0 hVs l

/-- **Inversion with a majorant.** `V(x) ≤ (2π)^{-d} ∫ B` if `‖V̂‖ ≤ B`. -/
theorem lch_val_le {V : Site d → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVs : Summable V)
    {B : (Fin d → ℝ) → ℝ} (hB : Integrable B (htc_torus d)) (hVB : ∀ l, ‖htc_ft V l‖ ≤ B l)
    (x : Site d) : V x ≤ ((2 * π) ^ d)⁻¹ * ∫ l, B l ∂htc_torus d := by
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  exact (lcw_le_integral_norm_ft hV0 hVs x).trans (mul_le_mul_of_nonneg_left
    (integral_mono (lch_integrable_norm_ft hV0 hVs) hB hVB) (inv_nonneg.2 hpi.le))

/-- **Two neighbour steps with a majorant.** For even `V`,
`∑_{j,j'} V(y - e_j - e_j') ≤ (2π)^{-d} ∫ (2d D̂)² B` if `‖V̂‖ ≤ B`. -/
theorem lch_h_le {V : Site d → ℝ} (hV0 : ∀ x, 0 ≤ V x) (hVs : Summable V)
    (hVe : ∀ x, V (-x) = V x) (hd : 0 < d) {B : (Fin d → ℝ) → ℝ}
    (hB : Integrable B (htc_torus d)) (hVB : ∀ l, ‖htc_ft V l‖ ≤ B l) (y : Site d) :
    lwm_h V y ≤ ((2 * π) ^ d)⁻¹ * ∫ l, (2 * d * htc_Dhat l) ^ 2 * B l ∂htc_torus d := by
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  refine (lwm_h_le V hV0 hVs hVe hd y).trans (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hpi.le))
  have hD : Continuous fun l : Fin d → ℝ => (2 * d * htc_Dhat l) ^ 2 :=
    (continuous_const.mul lsb_continuous_Dhat).pow 2
  have i1 : Integrable (fun l => (2 * d * htc_Dhat l) ^ 2 * |(htc_ft V l).re|) (htc_torus d) :=
    lwm_integrable_of_bound_re (hD.mul (lwm_continuous_re_ft V hV0 hVs).abs)
      ((2 * (d : ℝ)) ^ 2 * ∑' x, V x) fun l => by
        rw [abs_mul, abs_abs]
        exact mul_le_mul (lwm_abs_Dhat_sq_le hd l) (lwm_abs_re_ft_le V hV0 hVs hVe l)
          (abs_nonneg _) (by positivity)
  have i2 : Integrable (fun l => (2 * d * htc_Dhat l) ^ 2 * B l) (htc_torus d) :=
    hB.bdd_mul (c := (2 * (d : ℝ)) ^ 2) hD.aestronglyMeasurable
      (Eventually.of_forall fun l => by
        rw [Real.norm_eq_abs]; exact lwm_abs_Dhat_sq_le hd l)
  refine integral_mono i1 i2 fun l => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  exact (Complex.abs_re_le_norm _).trans (hVB l)

end Conv

/-! ## C. The torus integrals -/

section Integrals

variable {d : ℕ}

/-- `S_μ(k, l) = Ĉ(l-k)Ĉ(l) + Ĉ(l)Ĉ(l+k) + Ĉ(l-k)Ĉ(l+k)`, so `U_μ = 16 (1 - μ D̂(k)) S_μ`. -/
def lch_S (μ : ℝ) (k l : Fin d → ℝ) : ℝ :=
  lsb_Chat μ (l - k) * lsb_Chat μ l + lsb_Chat μ l * lsb_Chat μ (l + k) +
    lsb_Chat μ (l - k) * lsb_Chat μ (l + k)

theorem lch_U_eq (μ : ℝ) (k l : Fin d → ℝ) :
    lsb_U μ k l = 16 * (1 - μ * htc_Dhat k) * lch_S μ k l := rfl

/-- `x y zⁿ ≤ x^{n+2} + y^{n+2} + z^{n+2}`. -/
theorem lch_prod_le {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (n : ℕ) :
    x * y * z ^ n ≤ x ^ (n + 2) + y ^ (n + 2) + z ^ (n + 2) := by
  obtain ⟨M, hxM, hyM, hzM, hM⟩ : ∃ M, x ≤ M ∧ y ≤ M ∧ z ≤ M ∧ (M = x ∨ M = y ∨ M = z) := by
    refine ⟨max x (max y z), le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
      le_trans (le_max_right _ _) (le_max_right _ _), ?_⟩
    rcases max_choice x (max y z) with h | h
    · exact Or.inl h
    · rcases max_choice y z with h' | h'
      · exact Or.inr (Or.inl (h.trans h'))
      · exact Or.inr (Or.inr (h.trans h'))
  have hM0 : 0 ≤ M := hx.trans hxM
  have h1 : x * y * z ^ n ≤ M ^ (n + 2) := by
    calc x * y * z ^ n ≤ M * M * M ^ n :=
          mul_le_mul (mul_le_mul hxM hyM hy hM0) (pow_le_pow_left₀ hz hzM n) (pow_nonneg hz n)
            (mul_nonneg hM0 hM0)
      _ = M ^ (n + 2) := by ring
  have := pow_nonneg hx (n + 2); have := pow_nonneg hy (n + 2); have := pow_nonneg hz (n + 2)
  rcases hM with rfl | rfl | rfl <;> linarith

/-- The constant of the `n`-line chain integral. -/
def lch_Cn (n : ℕ) : ℝ := (6 * 2 ^ (n + 2) + 3 * 8 ^ (n + 2)) * lsb_C 0 (n + 2)

theorem lch_Cn_nonneg (n : ℕ) : 0 ≤ lch_Cn n := by
  unfold lch_Cn; have := lsb_C_pos 0 (n + 2); positivity

/-- The constant of the two-bond, two-line integral. -/
def lch_Q2 : ℝ := 256 * lsb_C 1 4 + 4096 * lsb_C 2 4 + 16 * lsb_C 0 4

theorem lch_Q2_nonneg : 0 ≤ lch_Q2 := by
  unfold lch_Q2
  have := lsb_C_pos 1 4; have := lsb_C_pos 2 4; have := lsb_C_pos 0 4
  positivity

section Mu

variable {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
include hμ0 hμ1

theorem lch_S_nonneg (hd : 0 < d) (k l : Fin d → ℝ) : 0 ≤ lch_S μ k l := by
  have := lwm_Chat_pos hμ0 hμ1 hd (l - k); have := lwm_Chat_pos hμ0 hμ1 hd l
  have := lwm_Chat_pos hμ0 hμ1 hd (l + k)
  unfold lch_S; positivity

theorem lch_S_le (hd : 0 < d) (k l : Fin d → ℝ) : lch_S μ k l ≤ 3 * (1 / (1 - μ)) ^ 2 := by
  have hCp := lwm_Chat_pos hμ0 hμ1 hd
  have hCl := lwm_Chat_le hμ0 hμ1 hd
  have hpq : ∀ x y : Fin d → ℝ, lsb_Chat μ x * lsb_Chat μ y ≤ (1 / (1 - μ)) ^ 2 :=
    fun x y => by
      rw [sq]; exact mul_le_mul (hCl x) (hCl y) (hCp y).le ((hCp x).le.trans (hCl x))
  unfold lch_S
  linarith [hpq (l - k) l, hpq l (l + k), hpq (l - k) (l + k)]

theorem lch_continuous_S (hd : 0 < d) (k : Fin d → ℝ) : Continuous (lch_S μ k) := by
  have hC := lwm_continuous_Chat hμ0 hμ1 hd
  have hsh : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l - s) :=
    fun s => hC.comp (continuous_id.sub continuous_const)
  have hsh' : ∀ s : Fin d → ℝ, Continuous fun l => lsb_Chat μ (l + s) :=
    fun s => hC.comp (continuous_id.add continuous_const)
  exact (((hsh k).mul hC).add (hC.mul (hsh' k))).add ((hsh k).mul (hsh' k))

theorem lch_integrable_S_pow (hd : 0 < d) {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) {M : ℝ}
    (hFM : ∀ l, |F l| ≤ M) (k : Fin d → ℝ) (n : ℕ) :
    Integrable (fun l => lch_S μ k l * |F l| ^ n) (htc_torus d) :=
  lwm_integrable_of_bound_re ((lch_continuous_S hμ0 hμ1 hd k).mul (hFc.abs.pow n))
    (3 * (1 / (1 - μ)) ^ 2 * M ^ n) fun l => by
      rw [abs_mul, abs_of_nonneg (lch_S_nonneg hμ0 hμ1 hd k l),
        abs_of_nonneg (pow_nonneg (abs_nonneg _) _)]
      exact mul_le_mul (lch_S_le hμ0 hμ1 hd k l)
        (pow_le_pow_left₀ (abs_nonneg _) (hFM l) n) (pow_nonneg (abs_nonneg _) _)
        (by positivity)

/-- **The `n`-line chain integral.** For `8(n + 2) ≤ d` and `|F|(1 - D̂) ≤ 8`, uniformly in `k`:
`∫ S_μ(k, l) |F(l)|ⁿ dl ≤ (2π)^d C_n`. -/
theorem lch_integral_S_pow {n : ℕ} (hd : 8 * (n + 2) ≤ d) {F : (Fin d → ℝ) → ℝ}
    (hFc : Continuous F) {M : ℝ} (hFM : ∀ l, |F l| ≤ M)
    (hF8 : ∀ l, |F l| * (1 - htc_Dhat l) ≤ 8) (k : Fin d → ℝ) :
    ∫ l, lch_S μ k l * |F l| ^ n ∂htc_torus d ≤ (2 * π) ^ d * lch_Cn n := by
  have hd0 : 0 < d := by omega
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hC := lwm_continuous_Chat hμ0 hμ1 hd0
  have hCp := lwm_Chat_pos hμ0 hμ1 hd0
  have hCl := lwm_Chat_le hμ0 hμ1 hd0
  have hC0 := (lsb_C_pos 0 (n + 2)).le
  obtain ⟨iP, bP⟩ := lsb_integral_Dhat_pow_div_le hd0 0 (n + 2) (by omega)
  rw [pow_zero, div_one] at bP
  set P : (Fin d → ℝ) → ℝ := fun l => htc_Dhat l ^ (2 * 0) / (1 - htc_Dhat l) ^ (n + 2)
    with hP
  have ish : ∀ s : Fin d → ℝ, Integrable (fun l => lsb_Chat μ (l + s) ^ (n + 2))
      (htc_torus d) := fun s =>
    lwm_integrable_of_bound_re ((hC.comp (continuous_id.add continuous_const)).pow _)
      ((1 / (1 - μ)) ^ (n + 2)) fun l => by
        rw [abs_of_nonneg (pow_nonneg (hCp _).le _)]
        exact pow_le_pow_left₀ (hCp _).le (hCl _) _
  have hshift : ∀ s : Fin d → ℝ, ∫ l, lsb_Chat μ (l + s) ^ (n + 2) ∂htc_torus d =
      ∫ l, lsb_Chat μ l ^ (n + 2) ∂htc_torus d := fun s => by
    have h := lwm_integral_shift_Dhat hd0 (lwm_continuousOn_inv_pow hμ0 hμ1 (n + 2)) (-s)
    simp only [sub_neg_eq_add] at h
    exact h
  have iC : Integrable (fun l => lsb_Chat μ l ^ (n + 2)) (htc_torus d) := by
    simpa using ish 0
  have hPe : ∀ l, P l = 1 / (1 - htc_Dhat l) ^ (n + 2) := fun l => by
    simp only [hP, mul_zero, pow_zero]
  have hb : ∀ᵐ l ∂htc_torus d, lsb_Chat μ l ^ (n + 2) ≤ 2 ^ (n + 2) * P l := by
    filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    rw [hPe, mul_one_div, le_div_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hCp l).le hu.le) (lwm_Chat_mul_le hμ0 hμ1 hd0 l) _
  have hz : ∀ᵐ l ∂htc_torus d, |F l| ^ (n + 2) ≤ 8 ^ (n + 2) * P l := by
    filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    rw [hPe, mul_one_div, le_div_iff₀ (by positivity), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) hu.le) (hF8 l) _
  have hIC : ∫ l, lsb_Chat μ l ^ (n + 2) ∂htc_torus d ≤
      2 ^ (n + 2) * ∫ l, P l ∂htc_torus d := by
    rw [← integral_const_mul]; exact integral_mono_ae iC (iP.const_mul _) hb
  set c' : ℝ := 2 * 2 ^ (n + 2) + 3 * 8 ^ (n + 2) with hc'
  set G : (Fin d → ℝ) → ℝ := fun l => 2 * (lsb_Chat μ (l + -k) ^ (n + 2) +
    lsb_Chat μ (l + k) ^ (n + 2)) + c' * P l with hG
  have iG : Integrable G (htc_torus d) :=
    (((ish (-k)).add (ish k)).const_mul 2).add (iP.const_mul c')
  have iL := lch_integrable_S_pow hμ0 hμ1 hd0 hFc hFM k n
  have hpt : ∀ᵐ l ∂htc_torus d, lch_S μ k l * |F l| ^ n ≤ G l := by
    filter_upwards [hb, hz] with l hbl hzl
    set a := lsb_Chat μ (l - k)
    set b := lsb_Chat μ l
    set c := lsb_Chat μ (l + k)
    set z := |F l|
    have ha := (hCp (l - k)).le; have hb0 := (hCp l).le; have hc := (hCp (l + k)).le
    have hz0 : 0 ≤ z := abs_nonneg _
    have e1 := lch_prod_le ha hb0 hz0 n
    have e2 := lch_prod_le hb0 hc hz0 n
    have e3 := lch_prod_le ha hc hz0 n
    have hS : lch_S μ k l * z ^ n = a * b * z ^ n + b * c * z ^ n + a * c * z ^ n := by
      simp only [lch_S]; ring
    have hak : lsb_Chat μ (l + -k) = a := by rw [← sub_eq_add_neg]
    simp only [hG, hak]
    rw [hS]
    nlinarith
  refine (integral_mono_ae iL iG hpt).trans ?_
  have eG : ∫ l, G l ∂htc_torus d = 2 * (∫ l, lsb_Chat μ (l + -k) ^ (n + 2) ∂htc_torus d +
      ∫ l, lsb_Chat μ (l + k) ^ (n + 2) ∂htc_torus d) + c' * ∫ l, P l ∂htc_torus d := by
    have e1 := integral_add (((ish (-k)).add (ish k)).const_mul 2) (iP.const_mul c')
    have e2 := integral_add (ish (-k)) (ish k)
    simp only [Pi.add_apply] at e1 e2
    simp only [hG]
    rw [e1, integral_const_mul, integral_const_mul, e2]
  rw [eG, hshift, hshift]
  have hP0 : 0 ≤ ∫ l, P l ∂htc_torus d := integral_nonneg fun l => by
    rw [hPe]; exact div_nonneg zero_le_one (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 l) _)
  have h2 : (0 : ℝ) < 2 ^ (n + 2) := by positivity
  calc 2 * (∫ l, lsb_Chat μ l ^ (n + 2) ∂htc_torus d + ∫ l, lsb_Chat μ l ^ (n + 2) ∂htc_torus d) +
        c' * ∫ l, P l ∂htc_torus d ≤ (4 * 2 ^ (n + 2) + c') * ∫ l, P l ∂htc_torus d := by
        nlinarith
    _ ≤ (4 * 2 ^ (n + 2) + c') * ((2 * π) ^ d * lsb_C 0 (n + 2)) :=
        mul_le_mul_of_nonneg_left bP (by positivity)
    _ = (2 * π) ^ d * lch_Cn n := by unfold lch_Cn; rw [hc']; ring

/-- **The two-bond, two-line integral.** For `d ≥ 32` and `|F|(1 - D̂) ≤ 8`, uniformly in `k`:
`∫ D̂(l)² |F(l)|² S_μ(k, l) dl ≤ (2π)^d Q₂ / d` (pointwise AM-GM with weight `d`, as in
`lwm_J_le`). -/
theorem lch_J2_le (hd : 32 ≤ d) {F : (Fin d → ℝ) → ℝ} (hFc : Continuous F) {M : ℝ}
    (hFM : ∀ l, |F l| ≤ M) (hF8 : ∀ l, |F l| * (1 - htc_Dhat l) ≤ 8) (k : Fin d → ℝ) :
    ∫ l, htc_Dhat l ^ 2 * |F l| ^ 2 * lch_S μ k l ∂htc_torus d ≤ (2 * π) ^ d * lch_Q2 / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hC := lwm_continuous_Chat hμ0 hμ1 hd0
  have hCp := lwm_Chat_pos hμ0 hμ1 hd0
  have hCl := lwm_Chat_le hμ0 hμ1 hd0
  obtain ⟨i14, b14⟩ := lsb_integral_Dhat_pow_div_le hd0 1 4 (by omega)
  obtain ⟨i24, b24⟩ := lsb_integral_Dhat_pow_div_le hd0 2 4 (by omega)
  have i4 : ∀ g : (Fin d → ℝ) → (Fin d → ℝ), Continuous g →
      Integrable (fun l => lsb_Chat μ (g l) ^ 4) (htc_torus d) := fun g hg =>
    lwm_integrable_of_bound_re ((hC.comp hg).pow 4) ((1 / (1 - μ)) ^ 4) fun l => by
      rw [abs_of_nonneg (pow_nonneg (hCp _).le _)]
      exact pow_le_pow_left₀ (hCp _).le (hCl _) 4
  have i4m := i4 (fun l => l - k) (continuous_id.sub continuous_const)
  have i4p := i4 (fun l => l + k) (continuous_id.add continuous_const)
  set G : (Fin d → ℝ) → ℝ := fun l => 256 * (htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 4) +
    4096 * d * (htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 4) +
    (lsb_Chat μ (l - k) ^ 4 + lsb_Chat μ (l + k) ^ 4) / (2 * d) with hG
  have iG : Integrable G (htc_torus d) :=
    ((i14.const_mul 256).add (i24.const_mul _)).add ((i4m.add i4p).div_const _)
  have iL : Integrable (fun l => htc_Dhat l ^ 2 * |F l| ^ 2 * lch_S μ k l) (htc_torus d) := by
    refine lwm_integrable_of_bound_re (((lsb_continuous_Dhat.pow 2).mul (hFc.abs.pow 2)).mul
      (lch_continuous_S hμ0 hμ1 hd0 k)) (1 * M ^ 2 * (3 * (1 / (1 - μ)) ^ 2)) fun l => ?_
    have hD2 : htc_Dhat l ^ 2 ≤ 1 := by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (lsb_abs_Dhat_le hd0 l)
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg (lch_S_nonneg hμ0 hμ1 hd0 k l)]
    exact mul_le_mul (mul_le_mul hD2 (pow_le_pow_left₀ (abs_nonneg _) (hFM l) 2) (sq_nonneg _)
      zero_le_one) (lch_S_le hμ0 hμ1 hd0 k l) (lch_S_nonneg hμ0 hμ1 hd0 k l) (by positivity)
  have hpt : ∀ᵐ l ∂htc_torus d, htc_Dhat l ^ 2 * |F l| ^ 2 * lch_S μ k l ≤ G l := by
    filter_upwards [lzs_ae_one_sub_Dhat_pos hd0] with l hu
    set u := 1 - htc_Dhat l with hu_def
    set a := lsb_Chat μ (l - k)
    set b := lsb_Chat μ l
    set c := lsb_Chat μ (l + k)
    set X := htc_Dhat l ^ 2 * |F l| ^ 2 with hX
    have ha := hCp (l - k); have hb := hCp l; have hc := hCp (l + k)
    have hX0 : 0 ≤ X := by positivity
    have hbu : b * u ≤ 2 := lwm_Chat_mul_le hμ0 hμ1 hd0 l
    have hFu : |F l| * u ≤ 8 := hF8 l
    have hS : lch_S μ k l = a * b + b * c + a * c := rfl
    have s1 : a * b + b * c + a * c ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
      nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]
    have s2 : X * b ^ 2 ≤ 256 * (htc_Dhat l ^ (2 * 1) / u ^ 4) := by
      rw [show 2 * 1 = 2 from rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc X * b ^ 2 * u ^ 4 = htc_Dhat l ^ 2 * (|F l| * u) ^ 2 * (b * u) ^ 2 := by
            rw [hX]; ring
        _ ≤ htc_Dhat l ^ 2 * 8 ^ 2 * 2 ^ 2 := by
            gcongr
        _ = 256 * htc_Dhat l ^ 2 := by ring
    have s3 : X ^ 2 ≤ 4096 * (htc_Dhat l ^ (2 * 2) / u ^ 4) := by
      rw [show 2 * 2 = 4 from rfl, mul_div_assoc', le_div_iff₀ (by positivity)]
      calc X ^ 2 * u ^ 4 = htc_Dhat l ^ 4 * (|F l| * u) ^ 4 := by rw [hX]; ring
        _ ≤ htc_Dhat l ^ 4 * 8 ^ 4 := by
            gcongr
        _ = 4096 * htc_Dhat l ^ 4 := by ring
    have s4a := lwm_amgm (X := X) (a := a) hdR
    have s4c := lwm_amgm (X := X) (a := c) hdR
    rw [hS]
    calc X * (a * b + b * c + a * c) ≤ X * (a ^ 2 + b ^ 2 + c ^ 2) :=
          mul_le_mul_of_nonneg_left s1 hX0
      _ = X * b ^ 2 + X * a ^ 2 + X * c ^ 2 := by ring
      _ ≤ 256 * (htc_Dhat l ^ (2 * 1) / u ^ 4) + (d * X ^ 2 + a ^ 4 / d) / 2 +
          (d * X ^ 2 + c ^ 4 / d) / 2 := by linarith
      _ = 256 * (htc_Dhat l ^ (2 * 1) / u ^ 4) + d * X ^ 2 + (a ^ 4 + c ^ 4) / (2 * d) := by
          field_simp; ring
      _ ≤ G l := by
          simp only [hG]
          have := mul_le_mul_of_nonneg_left s3 hdR.le
          nlinarith
  refine (integral_mono_ae iL iG hpt).trans ?_
  have eG : ∫ l, G l ∂htc_torus d = 256 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 4
      ∂htc_torus d + 4096 * d * ∫ l, htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 4 ∂htc_torus d +
      (∫ l, lsb_Chat μ (l - k) ^ 4 ∂htc_torus d + ∫ l, lsb_Chat μ (l + k) ^ 4 ∂htc_torus d) /
        (2 * d) := by
    simp only [hG]
    have e1 := integral_add ((i14.const_mul 256).add (i24.const_mul (4096 * (d : ℝ))))
      ((i4m.add i4p).div_const (2 * (d : ℝ)))
    have e2 := integral_add (i14.const_mul 256) (i24.const_mul (4096 * (d : ℝ)))
    have e3 := integral_add i4m i4p
    simp only [Pi.add_apply] at e1 e2 e3
    rw [e1, e2, integral_div, e3, integral_const_mul, integral_const_mul]
  have hm := lwm_integral_Chat_shift hμ0 hμ1 hd0 k
  have hp := lwm_integral_Chat_shift hμ0 hμ1 hd0 (-k)
  simp only [sub_neg_eq_add] at hp
  have h4 := lwm_integral_Chat_pow_four_le hμ0 hμ1 hd (d := d)
  obtain ⟨-, b04⟩ := lsb_integral_Dhat_pow_div_le hd0 0 4 (by omega)
  rw [eG, hm, hp]
  have hC14 := lsb_C_pos 1 4; have hC24 := lsb_C_pos 2 4; have hC04 := lsb_C_pos 0 4
  rw [pow_one] at b14
  rw [pow_zero, div_one] at b04
  have e24 : 4096 * (d : ℝ) * ((2 * π) ^ d * lsb_C 2 4 / (d : ℝ) ^ 2) =
      4096 * ((2 * π) ^ d * lsb_C 2 4) / d := by field_simp
  have hI4 : (∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d + ∫ l, lsb_Chat μ l ^ 4 ∂htc_torus d) /
      (2 * d) ≤ 16 * ((2 * π) ^ d * lsb_C 0 4) / d := by
    rw [div_le_div_iff₀ (by positivity) hdR]
    nlinarith
  have h14 : 256 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 4 ∂htc_torus d ≤
      256 * ((2 * π) ^ d * lsb_C 1 4) / d := by
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left b14 (by norm_num)
  have h24 : 4096 * (d : ℝ) * ∫ l, htc_Dhat l ^ (2 * 2) / (1 - htc_Dhat l) ^ 4 ∂htc_torus d ≤
      4096 * ((2 * π) ^ d * lsb_C 2 4) / d :=
    (mul_le_mul_of_nonneg_left b24 (by positivity)).trans_eq e24
  calc _ ≤ 256 * ((2 * π) ^ d * lsb_C 1 4) / d + 4096 * ((2 * π) ^ d * lsb_C 2 4) / d +
        16 * ((2 * π) ^ d * lsb_C 0 4) / d := by linarith
    _ = (2 * π) ^ d * lch_Q2 / d := by unfold lch_Q2; ring

end Mu

end Integrals

section Split

variable {d : ℕ}

/-- **Splitting a convolution along `g ≤ δ + p g_A + p g_B`.**
`(φ ⋆ g)(z) ≤ φ(z) + p ∑_j (φ ⋆ A)(z - e_j) + p ∑_j (φ ⋆ B)(z - e_j)`. -/
theorem lch_conv_le_three {φ g A B : Site d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφs : Summable φ)
    (hg0 : ∀ x, 0 ≤ g x) (hgs : Summable g) (hA0 : ∀ x, 0 ≤ A x) (hAs : Summable A)
    (hB0 : ∀ x, 0 ≤ B x) (hBs : Summable B) {p : ℝ}
    (hg : ∀ x, g x ≤ lcu_delta x + p * lzs_g A x + p * lzs_g B x) (z : Site d) :
    lcw_conv φ g z ≤ φ z + p * ∑ j : Fin d × Bool, lcw_conv φ A (z - lzs_nb j) +
      p * ∑ j : Fin d × Bool, lcw_conv φ B (z - lzs_nb j) := by
  classical
  have sδ : Summable fun a => φ a * lcu_delta (z - a) :=
    hφs.of_nonneg_of_le (fun a => mul_nonneg (hφ0 a) (lcu_delta_nonneg _)) fun a => by
      unfold lcu_delta; split_ifs <;> simp [hφ0 a]
  have sA : ∀ j : Fin d × Bool, Summable fun a => φ a * A (z - lzs_nb j - a) := fun j =>
    lcw_summable_conv_term hφ0 hφs hA0 hAs (z - lzs_nb j)
  have sB : ∀ j : Fin d × Bool, Summable fun a => φ a * B (z - lzs_nb j - a) := fun j =>
    lcw_summable_conv_term hφ0 hφs hB0 hBs (z - lzs_nb j)
  have sAj : Summable fun a => p * ∑ j : Fin d × Bool, φ a * A (z - lzs_nb j - a) :=
    (summable_sum fun j _ => sA j).mul_left p
  have sBj : Summable fun a => p * ∑ j : Fin d × Bool, φ a * B (z - lzs_nb j - a) :=
    (summable_sum fun j _ => sB j).mul_left p
  calc lcw_conv φ g z = ∑' a, φ a * g (z - a) := rfl
    _ ≤ ∑' a, (φ a * lcu_delta (z - a) + p * ∑ j : Fin d × Bool, φ a * A (z - lzs_nb j - a) +
        p * ∑ j : Fin d × Bool, φ a * B (z - lzs_nb j - a)) := by
        refine Summable.tsum_le_tsum (fun a => ?_) (lcw_summable_conv_term hφ0 hφs hg0 hgs z)
          ((sδ.add sAj).add sBj)
        refine (mul_le_mul_of_nonneg_left (hg (z - a)) (hφ0 a)).trans (le_of_eq ?_)
        simp only [lzs_g, sub_right_comm z a, ← Finset.mul_sum]
        ring
    _ = φ z + p * ∑ j : Fin d × Bool, lcw_conv φ A (z - lzs_nb j) +
        p * ∑ j : Fin d × Bool, lcw_conv φ B (z - lzs_nb j) := by
        rw [(sδ.add sAj).tsum_add sBj, sδ.tsum_add sAj, tsum_mul_left, tsum_mul_left,
          Summable.tsum_finsetSum (fun j _ => sA j), Summable.tsum_finsetSum (fun j _ => sB j)]
        congr 2
        rw [tsum_eq_single z (fun a ha => by simp [lcu_delta, sub_eq_zero, Ne.symm ha])]
        simp [lcu_delta]

end Split

/-! ## D. The `ℤ^d` chain values under the bootstrap hypothesis -/

section Zd

variable {d : ℕ}

/-- Unweighted propagator data: `U ≥ 0` summable, even, `‖Û‖ ≤ |F|^m`, `F = Re τ̂_p`. -/
def lch_Un (d : ℕ) (p : ℝ) (U : Site d → ℝ) (m : ℕ) : Prop :=
  (∀ x, 0 ≤ U x) ∧ Summable U ∧ (∀ x, U (-x) = U x) ∧
    ∀ l, ‖htc_ft U l‖ ≤ |(htc_ft (lcu_tau d p) l).re| ^ m

/-- Weighted propagator data: `V ≥ 0` summable, even, `‖V̂‖ ≤ 8 K W S_μ |F|^n`,
`W = 1 - μ_p D̂(k)`. -/
def lch_Wt (d : ℕ) (p K : ℝ) (k : Fin d → ℝ) (V : Site d → ℝ) (n : ℕ) : Prop :=
  (∀ x, 0 ≤ V x) ∧ Summable V ∧ (∀ x, V (-x) = V x) ∧
    ∀ l, ‖htc_ft V l‖ ≤ 8 * K * (1 - lsb_mu d p * htc_Dhat k) * lch_S (lsb_mu d p) k l *
      |(htc_ft (lcu_tau d p) l).re| ^ n

theorem lch_Un_conv {p : ℝ} {U U' : Site d → ℝ} {m m' : ℕ} (hU : lch_Un d p U m)
    (hU' : lch_Un d p U' m') : lch_Un d p (lcw_conv U U') (m + m') := by
  obtain ⟨h0, hs, he, hb⟩ := hU
  obtain ⟨h0', hs', he', hb'⟩ := hU'
  obtain ⟨c0, cs, cn⟩ := lch_conv_data h0 hs h0' hs'
  refine ⟨c0, cs, lcw_conv_even he he', fun l => ?_⟩
  rw [cn, pow_add]
  exact mul_le_mul (hb l) (hb' l) (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)

theorem lch_Wt_conv_left {p K : ℝ} {k : Fin d → ℝ} {U V : Site d → ℝ} {m n : ℕ}
    (hU : lch_Un d p U m) (hV : lch_Wt d p K k V n) : lch_Wt d p K k (lcw_conv U V) (m + n) := by
  obtain ⟨h0, hs, he, hb⟩ := hU
  obtain ⟨h0', hs', he', hb'⟩ := hV
  obtain ⟨c0, cs, cn⟩ := lch_conv_data h0 hs h0' hs'
  refine ⟨c0, cs, lcw_conv_even he he', fun l => ?_⟩
  rw [cn]
  calc ‖htc_ft U l‖ * ‖htc_ft V l‖ ≤ |(htc_ft (lcu_tau d p) l).re| ^ m *
        (8 * K * (1 - lsb_mu d p * htc_Dhat k) * lch_S (lsb_mu d p) k l *
          |(htc_ft (lcu_tau d p) l).re| ^ n) :=
        mul_le_mul (hb l) (hb' l) (norm_nonneg _) (pow_nonneg (abs_nonneg _) _)
    _ = _ := by rw [pow_add]; ring

theorem lch_Wt_conv_right {p K : ℝ} {k : Fin d → ℝ} {U V : Site d → ℝ} {m n : ℕ}
    (hV : lch_Wt d p K k V n) (hU : lch_Un d p U m) : lch_Wt d p K k (lcw_conv V U) (n + m) := by
  obtain ⟨h0, hs, he, hb⟩ := hU
  obtain ⟨h0', hs', he', hb'⟩ := hV
  obtain ⟨c0, cs, cn⟩ := lch_conv_data h0' hs' h0 hs
  refine ⟨c0, cs, lcw_conv_even he' he, fun l => ?_⟩
  rw [cn]
  calc ‖htc_ft V l‖ * ‖htc_ft U l‖ ≤ (8 * K * (1 - lsb_mu d p * htc_Dhat k) *
        lch_S (lsb_mu d p) k l * |(htc_ft (lcu_tau d p) l).re| ^ n) *
          |(htc_ft (lcu_tau d p) l).re| ^ m :=
        mul_le_mul (hb' l) (hb l) (norm_nonneg _) (le_trans (norm_nonneg _) (hb' l))
    _ = _ := by rw [pow_add]; ring

variable {p K : ℝ} (hd0 : 0 < d) (hp0 : 0 ≤ p) (hp : p < pc d)

include hd0 hp0 hp in
theorem lch_Un_tau : lch_Un d p (lcu_tau d p) 1 := by
  refine ⟨lcu_tau_nonneg p, tri_summable_conn hd0 hp0 hp, lcu_tau_even p, fun l => ?_⟩
  rw [pow_one, lch_norm_ft_eq (lcu_tau_nonneg p) (tri_summable_conn hd0 hp0 hp)
    (lcu_tau_even p) l]

include hd0 hp0 hp in
theorem lch_mu_lt_one : lsb_mu d p < 1 := by
  obtain ⟨-, hμ⟩ := lsb_mu_facts hd0 hp0 hp
  have hχ := tri_chi_pos hd0 hp0 hp
  have : 0 < 1 / tri_chi d p := by positivity
  linarith

include hd0 hp0 hp in
theorem lch_K_nonneg (h3 : lsb_f3 d p ≤ K) : 0 ≤ K := by
  have := lsb_g3_le_f3 hd0 hp0 hp (0, 0)
  have : 0 ≤ lsb_g3 d p (0, 0) := div_nonneg (abs_nonneg _)
    (le_trans (by have := tri_chi_pos hd0 hp0 hp; positivity)
      (lsb_U_ge hd0 hp0 hp (c := 1 / tri_chi d p)
        (by have := tri_chi_pos hd0 hp0 hp; positivity) le_rfl 0 0))
  linarith

include hd0 hp0 hp in
/-- **The weighted two-point function** has `‖f̂_w‖ ≤ 8 K W S_μ` (from `f₃ ≤ K`). -/
theorem lch_Wt_w (h3 : lsb_f3 d p ≤ K) (k : Fin d → ℝ) :
    lch_Wt d p K k (lch_w k (lcu_tau d p)) 0 := by
  have hf0 := lcu_tau_nonneg (d := d) p
  have hfs := tri_summable_conn hd0 hp0 hp
  refine ⟨lch_w_nonneg hf0 k, lch_summable_w hf0 hfs k, lch_w_even (lcu_tau_even p) k,
    fun l => ?_⟩
  rw [lch_norm_ft_w hf0 hfs (lcu_tau_even p), pow_zero, mul_one]
  have hU := lsb_U_ge hd0 hp0 hp (c := 1 / tri_chi d p)
    (by have := tri_chi_pos hd0 hp0 hp; positivity) le_rfl k l
  have hU0 : 0 < lsb_U (lsb_mu d p) k l :=
    lt_of_lt_of_le (by have := tri_chi_pos hd0 hp0 hp; positivity) hU
  have hg := (lsb_g3_le_f3 hd0 hp0 hp (k, l)).trans h3
  unfold lsb_g3 at hg
  rw [div_le_iff₀ hU0, lch_U_eq] at hg
  have e : lsb_lap (fun l => (htc_ft (lcu_tau d p) l).re) k l =
      lsb_lap (fun l => (htc_tauHat d p l).re) k l := rfl
  rw [e]
  linarith

include hp0 hp in
/-- **The first bond under the weight.** `f_w(x) ≤ 2p ∑_j f_w(x - e_j) + 2p ∑_j ω(e_j) f(x - e_j)`,
`ω(e) = 1 - cos k·e`. -/
theorem lch_w_fb (k : Fin d → ℝ) (x : Site d) :
    lch_w k (lcu_tau d p) x ≤ 2 * p * ∑ j : Fin d × Bool, lch_w k (lcu_tau d p) (x - lzs_nb j) +
      2 * p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
        lcu_tau d p (x - lzs_nb j) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  have hf0 := lcu_tau_nonneg (d := d) p
  have hω : ∀ y : Site d, 0 ≤ 1 - Real.cos (htc_dot k y) := fun y =>
    sub_nonneg.2 (Real.cos_le_one _)
  have hR : 0 ≤ 2 * p * ∑ j : Fin d × Bool, lch_w k (lcu_tau d p) (x - lzs_nb j) +
      2 * p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
        lcu_tau d p (x - lzs_nb j) := by
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => lch_w_nonneg hf0 k (x - lzs_nb j)
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
      mul_nonneg (hω (lzs_nb j)) (hf0 (x - lzs_nb j))
    positivity
  by_cases hx : x = 0
  · subst hx
    have : lch_w k (lcu_tau d p) 0 = 0 := by simp [lch_w, htc_dot]
    rw [this]; exact hR
  · have hfb : lcu_tau d p x ≤ p * lzs_g (lcu_tau d p) x :=
      lzs_firstBond_g lz2_firstBond hp0 hp1 hx
    have hcos : ∀ j : Fin d × Bool, 1 - Real.cos (htc_dot k x) ≤
        2 * (1 - Real.cos (htc_dot k (x - lzs_nb j))) +
          2 * (1 - Real.cos (htc_dot k (lzs_nb j))) := fun j => by
      have h := lbf_one_sub_cos_add_le (htc_dot k (x - lzs_nb j)) (htc_dot k (lzs_nb j))
      rwa [← lcw_dot_add, sub_add_cancel] at h
    calc lch_w k (lcu_tau d p) x = (1 - Real.cos (htc_dot k x)) * lcu_tau d p x := rfl
      _ ≤ (1 - Real.cos (htc_dot k x)) * (p * lzs_g (lcu_tau d p) x) :=
          mul_le_mul_of_nonneg_left hfb (hω x)
      _ = p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k x)) * lcu_tau d p (x - lzs_nb j) := by
          simp only [lzs_g, Finset.mul_sum]; ring_nf
      _ ≤ p * ∑ j : Fin d × Bool, (2 * (1 - Real.cos (htc_dot k (x - lzs_nb j))) +
          2 * (1 - Real.cos (htc_dot k (lzs_nb j)))) * lcu_tau d p (x - lzs_nb j) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_right (hcos j) (hf0 _)) hp0
      _ = _ := by
          simp only [lch_w, add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
          ring_nf

include hp0 hp in
/-- `g_τ(z) ≤ 1 + p h_τ(z)`. -/
theorem lch_g_le (z : Site d) :
    lzs_g (lcu_tau d p) z ≤ 1 + p * lwm_h (lcu_tau d p) z := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  calc lzs_g (lcu_tau d p) z = ∑ j : Fin d × Bool, lcu_tau d p (z - lzs_nb j) := rfl
    _ ≤ ∑ j : Fin d × Bool, (lcu_delta (z - lzs_nb j) +
        p * lzs_g (lcu_tau d p) (z - lzs_nb j)) :=
        Finset.sum_le_sum fun j _ => lcu_tau_fb hp0 hp1 _
    _ = ∑ j : Fin d × Bool, lcu_delta (z - lzs_nb j) + p * lwm_h (lcu_tau d p) z := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rfl
    _ ≤ 1 + p * lwm_h (lcu_tau d p) z := by linarith [lcu_sum_nb_delta_le (d := d) z]

section Bounds

variable (h1 : lsb_f1 d p ≤ 2) (h2 : lsb_f2_abs d p ≤ 8) (h3 : lsb_f3 d p ≤ K)

include hd0 hp0 hp h2 h3 in
/-- **A weighted chain value**: `V(x) ≤ 8 K W C_n` for `8(n + 2) ≤ d`. -/
theorem lch_Wt_val {k : Fin d → ℝ} {V : Site d → ℝ} {n : ℕ} (hn : 8 * (n + 2) ≤ d)
    (hV : lch_Wt d p K k V n) (x : Site d) :
    V x ≤ 8 * K * (1 - lsb_mu d p * htc_Dhat k) * lch_Cn n := by
  obtain ⟨h0, hs, -, hb⟩ := hV
  have hf0 := lcu_tau_nonneg (d := d) p
  have hfs := tri_summable_conn hd0 hp0 hp
  have hFc := lwm_continuous_re_ft (lcu_tau d p) hf0 hfs
  have hFM := lwm_abs_re_ft_le (lcu_tau d p) hf0 hfs (lcu_tau_even p)
  have hF8 : ∀ l, |(htc_ft (lcu_tau d p) l).re| * (1 - htc_Dhat l) ≤ 8 := fun l =>
    (ltb_absG_le_f2_abs hd0 hp0 hp l).trans h2
  obtain ⟨hμ0, -⟩ := lsb_mu_facts hd0 hp0 hp
  have hμ1 := lch_mu_lt_one hd0 hp0 hp
  have hW0 : 0 ≤ 1 - lsb_mu d p * htc_Dhat k := (lwm_den_pos hμ0 hμ1 hd0 k).le
  have hK0 := lch_K_nonneg hd0 hp0 hp h3
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have iS := lch_integrable_S_pow hμ0 hμ1 hd0 hFc hFM k n
  have hI := lch_integral_S_pow hμ0 hμ1 hn hFc hFM hF8 k
  refine (lch_val_le h0 hs (iS.const_mul (8 * K * (1 - lsb_mu d p * htc_Dhat k)))
    (fun l => (hb l).trans_eq (by ring)) x).trans ?_
  rw [integral_const_mul]
  have hc : 0 ≤ 8 * K * (1 - lsb_mu d p * htc_Dhat k) := by positivity
  calc ((2 * π) ^ d)⁻¹ * (8 * K * (1 - lsb_mu d p * htc_Dhat k) *
        ∫ l, lch_S (lsb_mu d p) k l * |(htc_ft (lcu_tau d p) l).re| ^ n ∂htc_torus d)
      ≤ ((2 * π) ^ d)⁻¹ * (8 * K * (1 - lsb_mu d p * htc_Dhat k) *
        ((2 * π) ^ d * lch_Cn n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hI hc) (inv_nonneg.2 hpi.le)
    _ = 8 * K * (1 - lsb_mu d p * htc_Dhat k) * lch_Cn n := by field_simp

include hd0 hp0 hp h1 h3 in
/-- **Two bond steps around a weighted chain**: if `∫ D̂² S_μ |F|ⁿ ≤ (2π)^d Q'/d`, then
`p² h_V(y) ≤ 256 K Q' β_d W`. -/
theorem lch_Wt_h_gen (hd16 : 16 ≤ d) {k : Fin d → ℝ} {V : Site d → ℝ} {n : ℕ}
    (hV : lch_Wt d p K k V n) {Q' : ℝ} (hQ' : 0 ≤ Q')
    (hJ : ∫ l, htc_Dhat l ^ 2 * (lch_S (lsb_mu d p) k l *
      |(htc_ft (lcu_tau d p) l).re| ^ n) ∂htc_torus d ≤ (2 * π) ^ d * Q' / d) (y : Site d) :
    p ^ 2 * lwm_h V y ≤ 256 * K * Q' * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k) := by
  obtain ⟨h0, hs, he, hb⟩ := hV
  have hf0 := lcu_tau_nonneg (d := d) p
  have hfs := tri_summable_conn hd0 hp0 hp
  have hFc := lwm_continuous_re_ft (lcu_tau d p) hf0 hfs
  have hFM := lwm_abs_re_ft_le (lcu_tau d p) hf0 hfs (lcu_tau_even p)
  obtain ⟨hμ0, -⟩ := lsb_mu_facts hd0 hp0 hp
  have hμ1 := lch_mu_lt_one hd0 hp0 hp
  set W := 1 - lsb_mu d p * htc_Dhat k with hW
  have hW0 : 0 ≤ W := (lwm_den_pos hμ0 hμ1 hd0 k).le
  have hK0 := lch_K_nonneg hd0 hp0 hp h3
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have iS := lch_integrable_S_pow hμ0 hμ1 hd0 hFc hFM k n
  have h := lch_h_le h0 hs he hd0 (iS.const_mul (8 * K * W))
    (fun l => (hb l).trans_eq (by ring)) y
  have eI : ∫ l, (2 * d * htc_Dhat l) ^ 2 * (8 * K * W * (lch_S (lsb_mu d p) k l *
      |(htc_ft (lcu_tau d p) l).re| ^ n)) ∂htc_torus d = (2 * d) ^ 2 * (8 * K * W) *
      ∫ l, htc_Dhat l ^ 2 * (lch_S (lsb_mu d p) k l *
        |(htc_ft (lcu_tau d p) l).re| ^ n) ∂htc_torus d := by
    rw [← integral_const_mul]; congr 1; funext l; ring
  rw [eI] at h
  have hβd : 1 / (8 * d) ≤ lbc_beta d := lwm_beta_ge hd16
  have hdβ : 1 / (d : ℝ) ≤ 8 * lbc_beta d := by
    have : 1 / (d : ℝ) = 8 * (1 / (8 * d)) := by field_simp
    rw [this]; linarith
  have hpd : 2 * d * p ≤ 2 := h1
  have hp2 : p ^ 2 * (2 * d) ^ 2 ≤ 4 := by
    have h0' : 0 ≤ 2 * (d : ℝ) * p := by positivity
    calc p ^ 2 * (2 * d) ^ 2 = (2 * d * p) ^ 2 := by ring
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0' hpd 2
      _ = 4 := by norm_num
  have hc0 : (0 : ℝ) ≤ ((2 * π) ^ d)⁻¹ := inv_nonneg.2 hpi.le
  have hKW : 0 ≤ 8 * K * W := by positivity
  calc p ^ 2 * lwm_h V y ≤ p ^ 2 * (((2 * π) ^ d)⁻¹ * ((2 * d) ^ 2 * (8 * K * W) *
        ((2 * π) ^ d * Q' / d))) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hJ (by positivity)) hc0)) (sq_nonneg _)
    _ = (p ^ 2 * (2 * d) ^ 2) * (8 * K * W * Q') * (1 / d) := by field_simp
    _ ≤ 4 * (8 * K * W * Q') * (8 * lbc_beta d) := by
        gcongr
    _ = 256 * K * Q' * lbc_beta d * W := by ring

include hd0 hp0 hp h1 h2 in
/-- `p² h_τ(y) ≤ 64 β_d` (two first bonds and inversion). -/
theorem lch_tau_h_le (hd16 : 16 ≤ d) (y : Site d) :
    p ^ 2 * lwm_h (lcu_tau d p) y ≤ 64 * lbc_beta d := by
  have hf0 := lcu_tau_nonneg (d := d) p
  have hfs := tri_summable_conn hd0 hp0 hp
  have hFc := lwm_continuous_re_ft (lcu_tau d p) hf0 hfs
  have hFM := lwm_abs_re_ft_le (lcu_tau d p) hf0 hfs (lcu_tau_even p)
  have hF8 : ∀ l, |(htc_ft (lcu_tau d p) l).re| * (1 - htc_Dhat l) ≤ 8 := fun l =>
    (ltb_absG_le_f2_abs hd0 hp0 hp l).trans h2
  have hpi : (0 : ℝ) < (2 * π) ^ d := by positivity
  set c : ℝ := ((2 * π) ^ d)⁻¹ with hc
  have hc0 : 0 < c := inv_pos.mpr hpi
  have h := lwm_h_le (lcu_tau d p) hf0 hfs (lcu_tau_even p) hd0 y
  have hJ := lwm_integral_Dhat_sq_abs_le hd16 hFc hFM hF8
  have hexp : ∫ l, (2 * d * htc_Dhat l) ^ 2 * |(htc_ft (lcu_tau d p) l).re| ∂htc_torus d =
      (2 * d) ^ 2 * ∫ l, htc_Dhat l ^ 2 * |(htc_ft (lcu_tau d p) l).re| ∂htc_torus d := by
    rw [← integral_const_mul]; congr 1; funext l; ring
  rw [hexp, ← hc] at h
  have hI13 : 0 ≤ ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 3 ∂htc_torus d :=
    integral_nonneg fun l => div_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg _) _)
      (pow_nonneg (ltb_one_sub_Dhat_nonneg hd0 l) _)
  have hcI : c * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d ≤
      lbc_beta d := by
    rw [lbc_beta, div_eq_inv_mul, ← hc]
    exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have hpd : 2 * d * p ≤ 2 := h1
  have hp2 : p ^ 2 * (2 * d) ^ 2 ≤ 4 := by
    have h0' : 0 ≤ 2 * (d : ℝ) * p := by positivity
    calc p ^ 2 * (2 * d) ^ 2 = (2 * d * p) ^ 2 := by ring
      _ ≤ 2 ^ 2 := pow_le_pow_left₀ h0' hpd 2
      _ = 4 := by norm_num
  calc p ^ 2 * lwm_h (lcu_tau d p) y ≤
        p ^ 2 * (c * ((2 * d) ^ 2 * ∫ l, htc_Dhat l ^ 2 * |(htc_ft (lcu_tau d p) l).re|
          ∂htc_torus d)) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = (p ^ 2 * (2 * d) ^ 2) * (c * ∫ l, htc_Dhat l ^ 2 * |(htc_ft (lcu_tau d p) l).re|
          ∂htc_torus d) := by ring
    _ ≤ 4 * (c * (16 * ∫ l, htc_Dhat l ^ (2 * 1) / (1 - htc_Dhat l) ^ 2 ∂htc_torus d)) := by
        refine mul_le_mul hp2 (mul_le_mul_of_nonneg_left hJ hc0.le) ?_ (by norm_num)
        exact mul_nonneg hc0.le (integral_nonneg fun l => by positivity)
    _ ≤ 64 * lbc_beta d := by nlinarith

/-- The constant of the weighted bond path: `G_E(K) = 576 + 384 K Q + 256 K Q₂`. -/
def lch_GE (K : ℝ) : ℝ := 576 + 384 * K * lwm_Q + 256 * K * lch_Q2

include hd0 hp0 hp h1 h2 h3 in
/-- **The weighted bond path on `ℤ^d`.** For `d ≥ 40`,
`p ∑_j (f_w ⋆ τ ⋆ τ)(y - e_j) ≤ G_E(K) β_d W`. -/
theorem lch_Ew_zd (hd : 40 ≤ d) (k : Fin d → ℝ) (y : Site d) :
    p * ∑ j : Fin d × Bool, lcw_conv (lch_w k (lcu_tau d p))
        (lcw_conv (lcu_tau d p) (lcu_tau d p)) (y - lzs_nb j) ≤
      lch_GE K * lbc_beta d * (1 - lsb_mu d p * htc_Dhat k) := by
  have hp1 : p ≤ 1 := hp.le.trans (tri_pc_le_one d)
  set f := lcu_tau d p with hfdef
  have hf0 : ∀ x, 0 ≤ f x := lcu_tau_nonneg p
  have hf1 : ∀ x, f x ≤ 1 := lcu_tau_le_one p
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  have hFc := lwm_continuous_re_ft f hf0 hfs
  have hFM := lwm_abs_re_ft_le f hf0 hfs (lcu_tau_even p)
  have hF8 : ∀ l, |(htc_ft f l).re| * (1 - htc_Dhat l) ≤ 8 := fun l =>
    (ltb_absG_le_f2_abs hd0 hp0 hp l).trans h2
  obtain ⟨hμ0, -⟩ := lsb_mu_facts hd0 hp0 hp
  have hμ1 := lch_mu_lt_one hd0 hp0 hp
  set μ := lsb_mu d p with hμ
  set W := 1 - μ * htc_Dhat k with hW
  have hW0 : 0 ≤ W := (lwm_den_pos hμ0 hμ1 hd0 k).le
  set β := lbc_beta d with hβ
  have hβd : 1 / (8 * d) ≤ β := lwm_beta_ge (by omega)
  have hβ0 : 0 ≤ β := le_trans (by positivity) hβd
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have hpd : 2 * d * p ≤ 2 := h1
  have hpβ : p ≤ 8 * β := by
    have : p ≤ 1 / d := by rw [le_div_iff₀ hdR]; linarith
    have e : 8 * (1 / (8 * (d : ℝ))) = 1 / d := by field_simp
    linarith
  have hK0 := lch_K_nonneg hd0 hp0 hp h3
  have hQ := lwm_Q_nonneg
  have hQ2 := lch_Q2_nonneg
  set w := lch_w k f with hw
  set b := lcw_conv f f with hb
  have hu : lch_Un d p f 1 := lch_Un_tau hd0 hp0 hp
  have hub : lch_Un d p b 2 := lch_Un_conv hu hu
  have hww : lch_Wt d p K k w 0 := lch_Wt_w hd0 hp0 hp h3 k
  obtain ⟨hw0, hws, -, -⟩ := hww
  obtain ⟨hb0, hbs, -, -⟩ := hub
  -- the split `b ≤ δ + p g_f + p g_b`
  have hdec : ∀ z, lcw_conv w b z ≤ w z + p * ∑ j : Fin d × Bool, lcw_conv w f (z - lzs_nb j) +
      p * ∑ j : Fin d × Bool, lcw_conv w b (z - lzs_nb j) :=
    lch_conv_le_three hw0 hws hb0 hbs hf0 hfs hb0 hbs
      (fun x => lcu_b_le_three hf0 hf1 hfs (lcu_tau_fb hp0 hp1) x)
  have hsum : ∑ j : Fin d × Bool, lcw_conv w b (y - lzs_nb j) ≤
      ∑ j : Fin d × Bool, w (y - lzs_nb j) + p * lwm_h (lcw_conv w f) y +
        p * lwm_h (lcw_conv w b) y := by
    refine (Finset.sum_le_sum fun j _ => hdec (y - lzs_nb j)).trans (le_of_eq ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, lwm_h]
  -- the three two-bond integrals
  have hJ1 : ∫ l, htc_Dhat l ^ 2 * (lch_S μ k l * |(htc_ft f l).re| ^ 1) ∂htc_torus d ≤
      (2 * π) ^ d * lwm_Q / d := by
    have h := lwm_J_le (by omega) hμ0 hμ1 hFc hFM hF8 k
    refine le_of_eq_of_le ?_ h
    congr 1; funext l; simp only [lch_S, pow_one]; ring
  have hJ2 : ∫ l, htc_Dhat l ^ 2 * (lch_S μ k l * |(htc_ft f l).re| ^ 2) ∂htc_torus d ≤
      (2 * π) ^ d * lch_Q2 / d := by
    have h := lch_J2_le hμ0 hμ1 (by omega) hFc hFM hF8 k
    refine le_of_eq_of_le ?_ h
    congr 1; funext l; ring
  have hJ0 : ∫ l, htc_Dhat l ^ 2 * (lch_S μ k l * |(htc_ft f l).re| ^ 0) ∂htc_torus d ≤
      (2 * π) ^ d * (lwm_Q / 4) / d := by
    have h := lwm_J_le (by omega) hμ0 hμ1 (F := fun _ => (4 : ℝ)) continuous_const (M := 4)
      (fun _ => by norm_num) (fun l => by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [ltb_one_sub_Dhat_le_two hd0 l]) k
    have e : ∫ l, htc_Dhat l ^ 2 * (lch_S μ k l * |(htc_ft f l).re| ^ 0) ∂htc_torus d =
        (1 / 4) * ∫ l, htc_Dhat l ^ 2 * |(4 : ℝ)| * (lsb_Chat μ (l - k) * lsb_Chat μ l +
          lsb_Chat μ l * lsb_Chat μ (l + k) + lsb_Chat μ (l - k) * lsb_Chat μ (l + k))
            ∂htc_torus d := by
      rw [← integral_const_mul]; congr 1; funext l
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 4)]; simp only [lch_S, pow_zero]; ring
    rw [e]
    have : (2 * π) ^ d * (lwm_Q / 4) / d = (1 / 4) * ((2 * π) ^ d * lwm_Q / d) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  have hVf : lch_Wt d p K k (lcw_conv w f) 1 := by
    have h := lch_Wt_conv_right (lch_Wt_w hd0 hp0 hp h3 k) hu
    rwa [zero_add] at h
  have hVb : lch_Wt d p K k (lcw_conv w b) 2 := by
    have h := lch_Wt_conv_right (lch_Wt_w hd0 hp0 hp h3 k) (lch_Un_conv hu hu)
    rwa [zero_add] at h
  have e1 := lch_Wt_h_gen hd0 hp0 hp h1 h3 (by omega) hVf hQ hJ1 y
  have e2 := lch_Wt_h_gen hd0 hp0 hp h1 h3 (by omega) hVb hQ2 hJ2 y
  have e0 := lch_Wt_h_gen hd0 hp0 hp h1 h3 (by omega) (lch_Wt_w hd0 hp0 hp h3 k)
    (by positivity) hJ0 y
  -- the `δ` part: `∑_j f_w(y - e_j)`
  have hδ : ∑ j : Fin d × Bool, w (y - lzs_nb j) ≤ 2 * p * lwm_h w y +
      2 * p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
        lzs_g f (y - lzs_nb j) := by
    refine (Finset.sum_le_sum fun j _ => lch_w_fb hp0 hp k (y - lzs_nb j)).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    congr 1
    simp only [lzs_g, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    rw [sub_right_comm]
  have hg : ∀ z, p * lzs_g f z ≤ p + 64 * β := fun z => by
    have := lch_g_le hp0 hp z
    have := lch_tau_h_le hd0 hp0 hp h1 h2 (by omega) z
    nlinarith
  have hω : ∀ j : Fin d × Bool, 0 ≤ 1 - Real.cos (htc_dot k (lzs_nb j)) := fun j =>
    sub_nonneg.2 (Real.cos_le_one _)
  have hδ2 : 2 * p ^ 2 * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
      lzs_g f (y - lzs_nb j) ≤ 576 * β * W := by
    have hDW : 1 - htc_Dhat k ≤ 2 * W :=
      lz2_one_sub_le_two_mul hμ0 hμ1.le (htc_Dhat_le_one hd0 k) (htc_neg_one_le_Dhat hd0 k)
    have h0 : 0 ≤ 1 - htc_Dhat k := ltb_one_sub_Dhat_nonneg hd0 k
    calc 2 * p ^ 2 * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
          lzs_g f (y - lzs_nb j)
        = 2 * p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
          (p * lzs_g f (y - lzs_nb j)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 2 * p * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) * (p + 64 * β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hg _) (hω j)) (by positivity)
      _ = (2 * d * p) * (1 - htc_Dhat k) * (2 * (p + 64 * β)) := by
          rw [← Finset.sum_mul, lwm_sum_one_sub_cos_nb hd0 k]; ring
      _ ≤ 2 * (2 * W) * (2 * (8 * β + 64 * β)) := by gcongr
      _ = 576 * β * W := by ring
  -- assembly
  have hlhs : p * ∑ j : Fin d × Bool, lcw_conv w b (y - lzs_nb j) ≤
      p * ∑ j : Fin d × Bool, w (y - lzs_nb j) + p ^ 2 * lwm_h (lcw_conv w f) y +
        p ^ 2 * lwm_h (lcw_conv w b) y := by
    have := mul_le_mul_of_nonneg_left hsum hp0
    nlinarith
  have hδ' : p * ∑ j : Fin d × Bool, w (y - lzs_nb j) ≤ 2 * (p ^ 2 * lwm_h w y) +
      2 * p ^ 2 * ∑ j : Fin d × Bool, (1 - Real.cos (htc_dot k (lzs_nb j))) *
        lzs_g f (y - lzs_nb j) := by
    have := mul_le_mul_of_nonneg_left hδ hp0
    nlinarith
  have hfin : 2 * (256 * K * (lwm_Q / 4) * β * W) + 576 * β * W + 256 * K * lwm_Q * β * W +
      256 * K * lch_Q2 * β * W = lch_GE K * β * W := by unfold lch_GE; ring
  linarith

end Bounds


end Zd


/-! ## E. The box chains -/

section Box

variable {d : ℕ}

variable {φ ψ χ ξ : Site d → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφs : Summable φ) (hψ0 : ∀ x, 0 ≤ ψ x)
  (hψs : Summable ψ) (hχ0 : ∀ x, 0 ≤ χ x) (hχs : Summable χ)

include hφ0 hφs hψ0 hψs hχ0 hχs in
/-- **A two-step box chain** is at most a `ℤ^d` convolution:
`∑_{m, u} φ(m - a) ψ(u - m) χ(c - u) ≤ (φ ⋆ (ψ ⋆ χ))(c - a)`. -/
theorem lch_box2 (n : ℕ) (a c : Site d) :
    ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, φ (m.1 - a) * ψ (u.1 - m.1) * χ (c - u.1) ≤
      lcw_conv φ (lcw_conv ψ χ) (c - a) := by
  obtain ⟨c0, cs, -⟩ := lch_conv_data hψ0 hψs hχ0 hχs
  calc ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, φ (m.1 - a) * ψ (u.1 - m.1) * χ (c - u.1)
      = ∑ m : lbc_Box d n, φ (m.1 - a) * ∑ u : lbc_Box d n, ψ (u.1 - m.1) * χ (c - u.1) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ m : lbc_Box d n, φ (m.1 - a) * lcw_conv ψ χ (c - m.1) :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
          (lcw_box_conv_le hψ0 hψs hχ0 hχs n m.1 c) (hφ0 _)
    _ ≤ _ := lcw_box_conv_le hφ0 hφs c0 cs n a c

include hφ0 hφs hψ0 hψs hχ0 hχs in
/-- **A three-step box chain**:
`∑_{y, s, m} φ(y - a) ψ(s - y) χ(m - s) ξ(c - m) ≤ (φ ⋆ (ψ ⋆ (χ ⋆ ξ)))(c - a)`. -/
theorem lch_box3 (hξ0 : ∀ x, 0 ≤ ξ x) (hξs : Summable ξ) (n : ℕ) (a c : Site d) :
    ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
        φ (y.1 - a) * ψ (s.1 - y.1) * χ (m.1 - s.1) * ξ (c - m.1) ≤
      lcw_conv φ (lcw_conv ψ (lcw_conv χ ξ)) (c - a) := by
  obtain ⟨c0, cs, -⟩ := lch_conv_data hχ0 hχs hξ0 hξs
  obtain ⟨c0', cs', -⟩ := lch_conv_data hψ0 hψs c0 cs
  calc ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
        φ (y.1 - a) * ψ (s.1 - y.1) * χ (m.1 - s.1) * ξ (c - m.1)
      = ∑ y : lbc_Box d n, φ (y.1 - a) * ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
          ψ (s.1 - y.1) * χ (m.1 - s.1) * ξ (c - m.1) := by
        simp only [Finset.mul_sum, mul_assoc]
    _ ≤ ∑ y : lbc_Box d n, φ (y.1 - a) * lcw_conv ψ (lcw_conv χ ξ) (c - y.1) :=
        Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
          (lch_box2 hψ0 hψs hχ0 hχs hξ0 hξs n y.1 c) (hφ0 _)
    _ ≤ _ := lcw_box_conv_le hφ0 hφs c0' cs' n a c

end Box

/-! ## F. Main results -/

section Main

variable {d : ℕ}

/-- The constant of the weighted box chains, `G(K) = 8 K (C₁ + C₂ + C₃) + G_E(K)`, independent
of `d`. -/
def lch_G (K : ℝ) : ℝ := 8 * K * (lch_Cn 1 + lch_Cn 2 + lch_Cn 3) + lch_GE K

/-- **The weighted box chains (P37-H4).** For `d ≥ 40`, `lcw_WeightedBoxChains d K (G(K))`
holds for every `K`: the named `Prop` of P37-H3 is a theorem. -/
theorem lch_weightedBoxChains (hd : 40 ≤ d) (K : ℝ) : lcw_WeightedBoxChains d K (lch_G K) := by
  intro p hp0 hp h1 h2 h3 n k
  have hd0 : 0 < d := by omega
  set f := lcu_tau d p with hfdef
  have hf0 : ∀ x, 0 ≤ f x := lcu_tau_nonneg p
  have hfs : Summable f := tri_summable_conn hd0 hp0 hp
  obtain ⟨hμ0, -⟩ := lsb_mu_facts hd0 hp0 hp
  have hμ1 := lch_mu_lt_one hd0 hp0 hp
  set W := 1 - lsb_mu d p * htc_Dhat k with hW
  have hW0 : 0 ≤ W := (lwm_den_pos hμ0 hμ1 hd0 k).le
  have hK0 := lch_K_nonneg hd0 hp0 hp h3
  have hβ0 : 0 ≤ lbc_beta d := lbc_beta_nonneg hd0
  set w := lch_w k f with hwdef
  have hu : lch_Un d p f 1 := lch_Un_tau hd0 hp0 hp
  have hww : lch_Wt d p K k w 0 := lch_Wt_w hd0 hp0 hp h3 k
  obtain ⟨hw0, hws, hwe, -⟩ := hww
  -- the kernel on the box
  have ht : ∀ a c : lbc_Box d n, lzd_t d p n a c = f (c.1 - a.1) := fun a c =>
    tbr_conn_sub p c.1 a.1
  have htw : ∀ a c : lbc_Box d n, lcw_tw (lcw_om k n) (lzd_t d p n) a c = w (c.1 - a.1) :=
    fun a c => by simp only [lcw_tw, lcw_om, ht, hwdef, lch_w]
  have hev : ∀ x y : Site d, f (x - y) = f (y - x) := fun x y => by
    rw [← neg_sub]; exact lcu_tau_even p _
  have hwv : ∀ x y : Site d, w (x - y) = w (y - x) := fun x y => by rw [← neg_sub, hwe]
  -- the six weighted chain functions
  have hV1 : lch_Wt d p K k (lcw_conv w (lcw_conv f f)) 2 :=
    lch_Wt_conv_right (lch_Wt_w hd0 hp0 hp h3 k) (lch_Un_conv hu hu)
  have hV2 : lch_Wt d p K k (lcw_conv w f) 1 := lch_Wt_conv_right (lch_Wt_w hd0 hp0 hp h3 k) hu
  have hV3 : lch_Wt d p K k (lcw_conv f (lcw_conv w f)) 2 := lch_Wt_conv_left hu hV2
  have hV4 : lch_Wt d p K k (lcw_conv w (lcw_conv f (lcw_conv f f))) 3 :=
    lch_Wt_conv_right (lch_Wt_w hd0 hp0 hp h3 k) (lch_Un_conv hu (lch_Un_conv hu hu))
  have hV5 : lch_Wt d p K k (lcw_conv f (lcw_conv w (lcw_conv f f))) 3 := lch_Wt_conv_left hu hV1
  have hV6 : lch_Wt d p K k (lcw_conv f (lcw_conv f (lcw_conv w f))) 3 := lch_Wt_conv_left hu hV3
  -- the constants
  have hC1 := lch_Cn_nonneg 1; have hC2 := lch_Cn_nonneg 2; have hC3 := lch_Cn_nonneg 3
  have hGE : 0 ≤ lch_GE K := by
    unfold lch_GE; have := lwm_Q_nonneg; have := lch_Q2_nonneg; positivity
  have hG : ∀ {m : ℕ}, m = 1 ∨ m = 2 ∨ m = 3 → 8 * K * W * lch_Cn m ≤ lch_G K * W := by
    intro m hm
    have hle : 8 * K * lch_Cn m ≤ lch_G K := by
      unfold lch_G
      rcases hm with rfl | rfl | rfl <;> nlinarith
    nlinarith
  have hval : ∀ {V : Site d → ℝ} {m : ℕ}, m = 1 ∨ m = 2 ∨ m = 3 → lch_Wt d p K k V m →
      ∀ x, V x ≤ lch_G K * W := fun {V m} hm hV x => by
    have hn : 8 * (m + 2) ≤ d := by rcases hm with rfl | rfl | rfl <;> omega
    exact (lch_Wt_val hd0 hp0 hp h2 h3 hn hV x).trans (hG hm)
  -- the inner bound of the three-line chain with the weight at the far end
  have h5 : ∀ v b : lbc_Box d n, ∑ y, lcw_tw (lcw_om k n) (lzd_t d p n) b y *
      ∑ s, lzd_t d p n v s * lzd_t d p n s y ≤ lcw_conv w (lcw_conv f f) (v.1 - b.1) := by
    intro v b
    calc _ = ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, w (y.1 - b.1) * f (s.1 - y.1) *
          f (v.1 - s.1) := by
          simp only [ht, htw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
          rw [hev s.1 v.1, hev y.1 s.1]; ring
      _ ≤ _ := lch_box2 hw0 hws hf0 hfs hf0 hfs n b.1 v.1
  refine ⟨fun a => ?_, fun a c => ?_, fun a c => ?_, fun a c => ?_, fun v b => ?_,
    fun v b => ?_, fun v b => ?_, fun v b => ?_, fun a b => ?_⟩
  · -- T_w
    calc _ = ∑ z : lbc_Box d n, ∑ u : lbc_Box d n, w (z.1 - a.1) * f (u.1 - z.1) *
          f (a.1 - u.1) := by
          simp only [ht, htw]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun u _ => ?_
          rw [hev u.1 a.1]; ring
      _ ≤ lcw_conv w (lcw_conv f f) (a.1 - a.1) := lch_box2 hw0 hws hf0 hfs hf0 hfs n a.1 a.1
      _ ≤ _ := hval (by norm_num) hV1 _
  · -- B_w
    calc _ = ∑ x : lbc_Box d n, w (x.1 - a.1) * f (c.1 - x.1) := by
          simp only [ht, htw]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hev x.1 c.1]
      _ ≤ lcw_conv w f (c.1 - a.1) := lcw_box_conv_le hw0 hws hf0 hfs n a.1 c.1
      _ ≤ _ := hval (by norm_num) hV2 _
  · -- C₃, weight on the first line
    calc _ = ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, w (m.1 - a.1) * f (u.1 - m.1) *
          f (c.1 - u.1) := by
          simp only [ht, htw]
      _ ≤ _ := lch_box2 hw0 hws hf0 hfs hf0 hfs n a.1 c.1
      _ ≤ _ := hval (by norm_num) hV1 _
  · -- C₃, weight on the middle line
    calc _ = ∑ m : lbc_Box d n, ∑ u : lbc_Box d n, f (m.1 - a.1) * w (u.1 - m.1) *
          f (c.1 - u.1) := by
          simp only [ht, htw]
      _ ≤ _ := lch_box2 hf0 hfs hw0 hws hf0 hfs n a.1 c.1
      _ ≤ _ := hval (by norm_num) hV3 _
  · -- C₃, weight on the far line
    exact (h5 v b).trans (hval (by norm_num) hV1 _)
  · -- C₄, weight on the last line
    calc _ = ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
          w (y.1 - b.1) * f (s.1 - y.1) * f (m.1 - s.1) * f (v.1 - m.1) := by
          simp only [ht, htw, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun m _ => ?_
          rw [hev m.1 v.1, hev s.1 m.1, hev y.1 s.1]; ring
      _ ≤ _ := lch_box3 hw0 hws hf0 hfs hf0 hfs hf0 hfs n b.1 v.1
      _ ≤ _ := hval (by norm_num) hV4 _
  · -- C₄, weight on the third line
    calc _ = ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
          f (y.1 - b.1) * w (s.1 - y.1) * f (m.1 - s.1) * f (v.1 - m.1) := by
          simp only [ht, htw, lcw_P4c, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun m _ => ?_
          rw [hev m.1 v.1, hev s.1 m.1, hwv y.1 s.1]; ring
      _ ≤ _ := lch_box3 hf0 hfs hw0 hws hf0 hfs hf0 hfs n b.1 v.1
      _ ≤ _ := hval (by norm_num) hV5 _
  · -- C₄, weight on the second line
    calc _ = ∑ y : lbc_Box d n, ∑ s : lbc_Box d n, ∑ m : lbc_Box d n,
          f (y.1 - b.1) * f (s.1 - y.1) * w (m.1 - s.1) * f (v.1 - m.1) := by
          simp only [ht, htw, lcw_P4b, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ =>
            Finset.sum_congr rfl fun m _ => ?_
          rw [hev m.1 v.1, hwv s.1 m.1, hev y.1 s.1]; ring
      _ ≤ _ := lch_box3 hf0 hfs hf0 hfs hw0 hws hf0 hfs n b.1 v.1
      _ ≤ _ := hval (by norm_num) hV6 _
  · -- E_w, the weighted bond path
    obtain ⟨h10, -, h1e, -⟩ := hV1
    have hq := lcu_boxQ_nonneg n hp0 (d := d)
    have hE : p * ∑ j : Fin d × Bool, lcw_conv w (lcw_conv f f) (b.1 - a.1 - lzs_nb j) ≤
        lch_GE K * lbc_beta d * W := lch_Ew_zd hd0 hp0 hp h1 h2 h3 hd k (b.1 - a.1)
    calc _ ≤ ∑ v : lbc_Box d n, lbc_boxQ d n p s(a, v) *
          lcw_conv w (lcw_conv f f) (v.1 - b.1) :=
          Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left (h5 v b) (hq _)
      _ ≤ p * ∑ j : Fin d × Bool, lcw_conv w (lcw_conv f f) (a.1 + lzs_nb j - b.1) :=
          lcu_boxQ_le n hp0 (Ψ := fun x => lcw_conv w (lcw_conv f f) (x - b.1))
            (fun x => h10 _) a
      _ = p * ∑ j : Fin d × Bool, lcw_conv w (lcw_conv f f) (b.1 - a.1 - lzs_nb j) := by
          refine congrArg (fun t => p * t) (Finset.sum_congr rfl fun j _ => ?_)
          have e : -(b.1 - a.1 - lzs_nb j) = a.1 + lzs_nb j - b.1 := by abel
          rw [← e, h1e]
      _ ≤ lch_GE K * lbc_beta d * W := hE
      _ ≤ lch_G K * lbc_beta d * W := by
          have : lch_GE K ≤ lch_G K := by
            unfold lch_G; have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hK0)
              (add_nonneg (add_nonneg hC1 hC2) hC3)
            linarith
          gcongr

end Main

end StatMech.Percolation
