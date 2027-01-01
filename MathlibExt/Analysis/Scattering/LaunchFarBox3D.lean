/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Region B of the box comparison: far pairs inside the box (rung K2B-4c, step 3, item 5)

`PAPER_AXIS_CONE.md` (region B) with its review: for `R_t = c₁ t^{−1/3} ≤ |Δ|` (region A's
`2Kδ ≤ 1` stops at `~t^{−1/3}`, review R2; and `|Δ| ≲ c/t` in box units, where the distance of
`ray_bounds_of_factor` is comparable to `dsc`), both kernels
decay like `A e^{−a|Δ|}` (the true one by K2B-5's far decay, a NAMED input; the frozen one by
its own Gaussians), and the comparison is paid by `|k − K| ≤ |k| + |K|`.

* `exp_neg_le_mul` : `e^{−b d} ≤ (24/b⁴) x d` once `d ≥ R > 0` and `x R⁵ ≥ 1` (with
  `R = c₁ t^{−1/3}`, `x = t` this is `x R⁵ = c₁⁵ t^{−2/3} ≥ 1` for `t` small;
  `LaunchConeGauss3D.far_start_ok`).
* `far_sub_le` (headline, values): if `|k|, |K| ≤ A e^{−a d}` with `2c < a`, then
  `|k − K| ≤ 2A·24/(a − 2c)⁴ · x d e^{−2cd}`: the `hE` shape of `ray_bounds_of_factor` with
  envelope decay rate `2c`.
* `far_norm_sub_le`: the same for derivatives (`‖k′‖, ‖K′‖ ≤ A e^{−a d}`), the `hDE` shape.

What this does NOT do: prove the decay of either kernel (inputs), or the part `|Δ| ≳ c/t` of the
pair set (chart coordinates or a pair cutoff, review of PAPER_AXIS_CONE.md, fix (a)/(b)).
-/

@[expose] public section

noncomputable section

open Real

namespace MathlibExt.Analysis.Scattering.LaunchFarBox3D

/-- A far exponential is `O(x d)`: `e^{−b d} ≤ (24/b⁴) x d` for `d ≥ R > 0`, `x R⁵ ≥ 1`. -/
theorem exp_neg_le_mul {b d R x : ℝ} (hb : 0 < b) (hR : 0 < R) (hd : R ≤ d)
    (hxR : 1 ≤ x * R ^ 5) : rexp (-(b * d)) ≤ 24 / b ^ 4 * x * d := by
  have hd0 : 0 < d := hR.trans_le hd
  have h := Real.pow_div_factorial_le_exp (b * d) (by positivity) 4
  have hf : ((Nat.factorial 4 : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h1 : rexp (-(b * d)) ≤ 24 / (b * d) ^ 4 := by
    rw [Real.exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
    linarith [h]
  have hx0 : 0 < x := by
    by_contra hx
    have : x * R ^ 5 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hx) (by positivity)
    linarith
  have h2 : 1 ≤ x * d ^ 5 := hxR.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hR.le hd 5) hx0.le)
  calc rexp (-(b * d)) ≤ 24 / (b * d) ^ 4 := h1
    _ = 24 / b ^ 4 * d / d ^ 5 := by field_simp
    _ ≤ 24 / b ^ 4 * d * x := by
        rw [div_le_iff₀ (by positivity)]
        have : 0 ≤ 24 / b ^ 4 * d := by positivity
        nlinarith
    _ = 24 / b ^ 4 * x * d := by ring

/-- **Region B, values:** two kernels that decay faster than the envelope differ by
`O(x d) e^{−2cd}`. -/
theorem far_sub_le {a c A R x d k K : ℝ} (hac : 2 * c < a) (hA : 0 ≤ A) (hR : 0 < R)
    (hd : R ≤ d) (hxR : 1 ≤ x * R ^ 5) (hk : |k| ≤ A * rexp (-(a * d)))
    (hK : |K| ≤ A * rexp (-(a * d))) :
    |k - K| ≤ 2 * A * (24 / (a - 2 * c) ^ 4) * x * d * rexp (-(2 * c * d)) := by
  have hb : 0 < a - 2 * c := by linarith
  have he := exp_neg_le_mul hb hR hd hxR
  have hsplit : rexp (-(a * d)) = rexp (-((a - 2 * c) * d)) * rexp (-(2 * c * d)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc |k - K| ≤ |k| + |K| := abs_sub _ _
    _ ≤ 2 * A * rexp (-(a * d)) := by linarith
    _ = 2 * A * rexp (-((a - 2 * c) * d)) * rexp (-(2 * c * d)) := by rw [hsplit]; ring
    _ ≤ 2 * A * (24 / (a - 2 * c) ^ 4 * x * d) * rexp (-(2 * c * d)) := by gcongr
    _ = _ := by ring

/-- **Region B, derivatives:** the same for the two derivatives. -/
theorem far_norm_sub_le {E : Type*} [SeminormedAddCommGroup E] {a c A R x d : ℝ} {k K : E}
    (hac : 2 * c < a) (hA : 0 ≤ A) (hR : 0 < R) (hd : R ≤ d) (hxR : 1 ≤ x * R ^ 5)
    (hk : ‖k‖ ≤ A * rexp (-(a * d))) (hK : ‖K‖ ≤ A * rexp (-(a * d))) :
    ‖k - K‖ ≤ 2 * A * (24 / (a - 2 * c) ^ 4) * x * d * rexp (-(2 * c * d)) := by
  have h := far_sub_le (k := ‖k‖) (K := -‖K‖) hac hA hR hd hxR (by rwa [abs_norm])
    (by rwa [abs_neg, abs_norm])
  rw [sub_neg_eq_add, abs_of_nonneg (by positivity)] at h
  exact (norm_sub_le _ _).trans h

end MathlibExt.Analysis.Scattering.LaunchFarBox3D
