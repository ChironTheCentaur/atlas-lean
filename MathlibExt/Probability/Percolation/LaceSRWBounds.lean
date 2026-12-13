/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Percolation.HighDimTriangleFourier
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Lace expansion, part A: SRW Fourier integrals and the three-function bootstrap

Packet P37-A of the nearest-neighbour route to `∃ d₀, ∀ d ≥ d₀, tri_TriangleCondition d`
(Hara–Slade 1990, in the form of Slade's Saint-Flour notes, Ch. 5). Everything here is proved,
except the named `Prop` `lsb_LaceInput`, which P37-B..E are to discharge.

## Main results

* `lsb_integral_Dhat_pow_le`: `∫_{(-π,π]^d} D̂^{2r} ≤ (2π)^d · 2e^{1/2}(2r)! / d^r`, i.e. the
  simple-random-walk return probability `ℙ(S_{2r} = 0)` is `O(d^{-r})`. Proved by an
  exponential moment, `∫ e^{λ ∑ cos k_i} ≤ (2π)^d e^{dλ²/2}` (`lsb_integral_exp_S_le`), at
  `λ = d^{-1/2}`.
* `lsb_integral_Dhat_pow_div_le`: for all `r, m` and `d ≥ max(1, 8m)`, `D̂^{2r}/(1 - D̂)^m` is
  integrable on the torus and `∫ D̂^{2r} / (1 - D̂)^m ≤ C_{r,m} (2π)^d / d^r`, with an explicit
  `C_{r,m}` (`lsb_C`) independent of `d`. This covers `m, r ∈ {1, 2, 3}` for `d ≥ 24`.
  The split: on `{D̂ ≤ 1/2}` the singular factor is at most `2^m`; on `{D̂ > 1/2}` (a large
  deviation) AM–GM separates `(1 - D̂)^{-2m}`, whose integral is `O((2π)^d)` by the AM–GM infrared
  bound of PR #35 (`lsb_integral_M_le`), from a Chernoff weight of size `(2π)^d e^{-d/8}`.
* `lsb_one_sub_cos_sum_le`, `lsb_one_sub_cos_dot_sum_le`: cosine splitting,
  `1 - cos(k · ∑_{j ∈ s} x_j) ≤ |s| ∑_{j ∈ s} (1 - cos(k · x_j))`.
* The three bootstrap functions: `f₁(p) = 2dp` (`lsb_f1`), `f₂ = htc_bootF` (PR #35),
  and Slade's `f₃(p) = sup_{k,l} |Δ_k τ̂_p(l)| / U_{μ_p}(k, l)` (`lsb_f3`), with
  `μ_p = 1 - 1/χ(p)` and `U_μ` the weight `lsb_U`. Proved: `f₃` is finite below `p_c`
  (`lsb_g3_le`), `f₃(0) = 0` (`lsb_f3_zero`), and `f₃` is continuous on every `[0, r] ⊂ [0, p_c)`
  (`lsb_continuousOn_f3`), via a uniform Lipschitz bound in `χ` (`lsb_abs_g3_sub_le`).
* `lsb_bootstrap3`: the three-function forbidden-region lemma, from `htc_bootstrap`.
* `lsb_LaceInput d K` (named `Prop`, **not proved**): the lace-expansion identity and the bounds
  `|Π̂| ≤ 1/4`, `|Π̂(0) - Π̂(k)| ≤ (1/4)(1 - D̂(k))`, `f₃ ≤ K/2`, under the bootstrap
  hypothesis `f₁ ≤ 2`, `f₂ ≤ 8`, `f₃ ≤ K`. It supersedes `htc_LaceExpansionBounds`, which
  assumed only `f₂ ≤ 8`; that is not enough for the `O(1/d)` bounds (the P37 re-spec "trap").
* `lsb_bootstrap_closes`, `lsb_fourierIR_of_laceInput`, `lsb_triangleCondition_of_laceInput`,
  `lsb_eventually_triangleCondition`: the bootstrap closes under `lsb_LaceInput`, giving the
  Fourier infrared bound with constant `7`, `∇(p_c) < ∞` for `d > 6`, and
  `(∀ d ≥ d₀, ∃ K > 0, lsb_LaceInput d K) → ∃ d₀', ∀ d ≥ d₀', tri_TriangleCondition d`.

## Scope

`lsb_LaceInput` is a hypothesis about nearest-neighbour percolation. We expect it to hold for a
fixed `K` and all `d ≥ d₀(K)` (Hara–Slade 1990; Slade 2006, Ch. 5 and 9), but this file does not
prove that. No numerical tables are used anywhere: all constants are explicit and `d`-free.

## References

* T. Hara, G. Slade, *Mean-field critical behaviour for percolation in high dimensions*,
  Comm. Math. Phys. 128 (1990) 333–391.
* G. Slade, *The Lace Expansion and its Applications*, LNM 1879 (2006), Ch. 5 and 9.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology Set Real
open scoped ENNReal NNReal BigOperators

namespace StatMech.Percolation

open StatMech.Lattice

variable {d : ℕ}

/-! ## A. Exponential moments of `∑ cos k_i` on the torus -/

/-- Convexity of `exp`: `e^{λx} ≤ cosh λ + x sinh λ` for `|x| ≤ 1`. -/
theorem lsb_exp_mul_le_cosh {l x : ℝ} (hx : |x| ≤ 1) :
    Real.exp (l * x) ≤ Real.cosh l + x * Real.sinh l := by
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  have ha : 0 ≤ (1 + x) / 2 := by linarith
  have hb : 0 ≤ (1 - x) / 2 := by linarith
  have h := convexOn_exp.2 (Set.mem_univ l) (Set.mem_univ (-l)) ha hb (by ring)
  simp only [smul_eq_mul] at h
  rw [Real.cosh_eq, Real.sinh_eq]
  calc Real.exp (l * x) = Real.exp ((1 + x) / 2 * l + (1 - x) / 2 * -l) := by ring_nf
    _ ≤ (1 + x) / 2 * Real.exp l + (1 - x) / 2 * Real.exp (-l) := h
    _ = _ := by ring

theorem lsb_integrableOn_cont {f : ℝ → ℝ} (hf : Continuous f) :
    IntegrableOn f (Ioc (-π) π) :=
  hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self

/-- `∫_{-π}^{π} e^{λ cos t} dt ≤ 2π cosh λ`. -/
theorem lsb_integral_exp_cos_le (l : ℝ) :
    ∫ t in Ioc (-π) π, Real.exp (l * Real.cos t) ≤ 2 * π * Real.cosh l := by
  have hpi := Real.pi_pos
  have hint : IntegrableOn (fun t => Real.cosh l + Real.cos t * Real.sinh l) (Ioc (-π) π) :=
    lsb_integrableOn_cont (by fun_prop)
  calc ∫ t in Ioc (-π) π, Real.exp (l * Real.cos t)
      ≤ ∫ t in Ioc (-π) π, (Real.cosh l + Real.cos t * Real.sinh l) :=
        setIntegral_mono_on (lsb_integrableOn_cont (by fun_prop)) hint measurableSet_Ioc
          fun t _ => lsb_exp_mul_le_cosh (Real.abs_cos_le_one t)
    _ = 2 * π * Real.cosh l := by
        rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_add
          (continuous_const.intervalIntegrable _ _)
          ((by fun_prop : Continuous fun t => Real.cos t * Real.sinh l).intervalIntegrable _ _),
          intervalIntegral.integral_mul_const, integral_cos, intervalIntegral.integral_const,
          Real.sin_neg, Real.sin_pi, smul_eq_mul]
        ring

/-- The sum `S(k) = ∑_i cos k_i = d D̂(k)`. -/
def lsb_S (k : Fin d → ℝ) : ℝ := ∑ i, Real.cos (k i)

theorem lsb_Dhat_eq (k : Fin d → ℝ) : htc_Dhat k = lsb_S k / d := by
  rw [htc_Dhat, lsb_S]; ring

theorem lsb_continuous_S : Continuous (lsb_S (d := d)) := by
  unfold lsb_S; fun_prop

theorem lsb_exp_S (l : ℝ) (k : Fin d → ℝ) :
    Real.exp (l * lsb_S k) = ∏ i, Real.exp (l * Real.cos (k i)) := by
  rw [lsb_S, Finset.mul_sum, Real.exp_sum]

theorem lsb_integrable_exp_S (l : ℝ) :
    Integrable (fun k : Fin d → ℝ => Real.exp (l * lsb_S k)) (htc_torus d) := by
  simp_rw [lsb_exp_S]
  exact Integrable.fintype_prod (μ := fun _ : Fin d => volume.restrict (Ioc (-π) π))
    (f := fun _ (t : ℝ) => Real.exp (l * Real.cos t)) fun _ => lsb_integrableOn_cont (by fun_prop)

/-- **Exponential moment.** `∫_torus e^{λ S} ≤ (2π)^d e^{dλ²/2}`. -/
theorem lsb_integral_exp_S_le (l : ℝ) :
    ∫ k, Real.exp (l * lsb_S k) ∂htc_torus d ≤ (2 * π) ^ d * Real.exp (d * l ^ 2 / 2) := by
  have hpi := Real.pi_pos
  simp_rw [lsb_exp_S]
  unfold htc_torus
  rw [integral_fintype_prod_eq_prod (f := fun _ (t : ℝ) => Real.exp (l * Real.cos t))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h0 : 0 ≤ ∫ t in Ioc (-π) π, Real.exp (l * Real.cos t) :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
  calc (∫ t in Ioc (-π) π, Real.exp (l * Real.cos t)) ^ d
      ≤ (2 * π * Real.exp (l ^ 2 / 2)) ^ d := by
        refine pow_le_pow_left₀ h0 ((lsb_integral_exp_cos_le l).trans ?_) d
        exact mul_le_mul_of_nonneg_left (Real.cosh_le_exp_half_sq l) (by positivity)
    _ = (2 * π) ^ d * Real.exp (d * l ^ 2 / 2) := by
        rw [mul_pow, ← Real.exp_nat_mul]; ring_nf

/-- `x^{2r} ≤ (2r)! (e^x + e^{-x})`. -/
theorem lsb_pow_two_mul_le (x : ℝ) (r : ℕ) :
    x ^ (2 * r) ≤ (2 * r).factorial * (Real.exp x + Real.exp (-x)) := by
  have h := Real.pow_div_factorial_le_exp (x := |x|) (abs_nonneg x) (2 * r)
  have hf : (0 : ℝ) < (2 * r).factorial := by positivity
  rw [div_le_iff₀ hf, pow_mul, sq_abs, ← pow_mul] at h
  have habs : Real.exp |x| ≤ Real.exp x + Real.exp (-x) := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  calc x ^ (2 * r) ≤ Real.exp |x| * (2 * r).factorial := h
    _ ≤ (Real.exp x + Real.exp (-x)) * (2 * r).factorial :=
        mul_le_mul_of_nonneg_right habs hf.le
    _ = _ := mul_comm _ _

/-- **Moment bound.** `∫_torus D̂^{2r} ≤ (2π)^d · 2 e^{1/2} (2r)! / d^r`, i.e. the SRW return
probability `ℙ(S_{2r} = 0) = (2π)^{-d} ∫ D̂^{2r}` is `O(d^{-r})`. -/
theorem lsb_integral_Dhat_pow_le (hd : 0 < d) (r : ℕ) :
    ∫ k, htc_Dhat k ^ (2 * r) ∂htc_torus d ≤
      (2 * π) ^ d * (2 * Real.exp (1 / 2) * (2 * r).factorial) / (d : ℝ) ^ r := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set l : ℝ := Real.sqrt (1 / d) with hl
  have hl0 : 0 < l := Real.sqrt_pos.mpr (by positivity)
  have hl2 : l ^ 2 = 1 / d := Real.sq_sqrt (by positivity)
  set c : ℝ := (2 * r).factorial / (l ^ (2 * r) * (d : ℝ) ^ (2 * r)) with hc
  have hc0 : 0 ≤ c := by positivity
  set g : (Fin d → ℝ) → ℝ := fun k => c * (Real.exp (l * lsb_S k) + Real.exp ((-l) * lsb_S k))
  have hgi : Integrable g (htc_torus d) :=
    ((lsb_integrable_exp_S l).add (lsb_integrable_exp_S (-l))).const_mul c
  have hpt : ∀ k, htc_Dhat k ^ (2 * r) ≤ g k := by
    intro k
    have h := lsb_pow_two_mul_le (l * lsb_S k) r
    have hlS : (l * lsb_S k) ^ (2 * r) =
        l ^ (2 * r) * (d : ℝ) ^ (2 * r) * htc_Dhat k ^ (2 * r) := by
      rw [lsb_Dhat_eq, div_pow, mul_pow]; field_simp
    rw [hlS] at h
    have hpos : 0 < l ^ (2 * r) * (d : ℝ) ^ (2 * r) := by positivity
    simp only [g, hc, neg_mul]
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have hle := integral_mono_of_nonneg (Eventually.of_forall fun k => by
    change 0 ≤ htc_Dhat k ^ (2 * r); rw [pow_mul]; positivity) hgi (Eventually.of_forall hpt)
  refine hle.trans ?_
  simp only [g]
  rw [integral_const_mul, integral_add (lsb_integrable_exp_S l) (lsb_integrable_exp_S (-l))]
  have h1 := lsb_integral_exp_S_le (d := d) l
  have h2 := lsb_integral_exp_S_le (d := d) (-l)
  rw [neg_sq, hl2] at h2
  rw [hl2] at h1
  have hE : (d : ℝ) * (1 / d) / 2 = 1 / 2 := by field_simp
  rw [hE] at h1 h2
  have hcv : c = (2 * r).factorial / (d : ℝ) ^ r := by
    rw [hc, pow_mul, hl2]
    congr 1
    rw [pow_mul, ← mul_pow, show (1 / (d : ℝ)) * d ^ 2 = d by field_simp]
  calc c * (∫ k, Real.exp (l * lsb_S k) ∂htc_torus d + ∫ k, Real.exp (-l * lsb_S k) ∂htc_torus d)
      ≤ c * ((2 * π) ^ d * Real.exp (1 / 2) + (2 * π) ^ d * Real.exp (1 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hc0
    _ = _ := by rw [hcv]; ring

/-! ## B. The singular factor `(1 - D̂)^{-m}` -/

/-- `∫_{-π}^{π} |t|^r dt = 2 π^{r+1} / (r + 1)` for `r > -1`. -/
theorem lsb_integral_abs_rpow {r : ℝ} (hr : -1 < r) :
    ∫ t in Ioc (-π) π, |t| ^ r = 2 * π ^ (r + 1) / (r + 1) := by
  have hpi := Real.pi_pos
  have hI : IntegrableOn (fun t : ℝ => |t| ^ r) (Ioc (-π) π) := htc_integrableOn_abs_rpow hr
  have hneg : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume (-π) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    exact hI.mono_set (Ioc_subset_Ioc le_rfl hpi.le)
  have hpos : IntervalIntegrable (fun t : ℝ => |t| ^ r) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
    exact hI.mono_set (Ioc_subset_Ioc (by linarith) le_rfl)
  have h0π : ∫ t in (0 : ℝ)..π, |t| ^ r = π ^ (r + 1) / (r + 1) := by
    rw [intervalIntegral.integral_congr (g := fun t : ℝ => t ^ r) fun t ht => by
      rw [uIcc_of_le hpi.le] at ht; simp only [abs_of_nonneg ht.1]]
    rw [integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]
  have hm : ∫ t in (-π)..0, |t| ^ r = ∫ t in (0 : ℝ)..π, |t| ^ r := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun t : ℝ => |t| ^ r)
    simp only [abs_neg, neg_zero] at this
    exact this.symm
  rw [← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals hneg hpos, hm, h0π]
  ring

/-- `e^{-2x} ≤ 1 - x` on `[0, 1/2]`. -/
theorem lsb_exp_neg_two_mul_le {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have he := Real.add_one_le_exp (2 * x)
  have hpos : 0 < 1 + 2 * x := by linarith
  rw [show -2 * x = -(2 * x) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  nlinarith

/-- The singular majorant `M_m(k) = (π²/2)^{2m} ∏_i |k_i|^{-4m/d} ≥ (1 - D̂(k))^{-2m}`. -/
def lsb_M (d m : ℕ) (k : Fin d → ℝ) : ℝ :=
  (π ^ 2 / 2) ^ (2 * m) * ∏ i, |k i| ^ (-(4 * m / (d : ℝ)))

theorem lsb_exponent_gt (hd : 0 < d) {m : ℕ} (hm : 8 * m ≤ d) :
    -1 < -(4 * m / (d : ℝ)) ∧ 4 * m / (d : ℝ) ≤ 1 / 2 := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hmR : 8 * (m : ℝ) ≤ d := by exact_mod_cast hm
  have h : 4 * m / (d : ℝ) ≤ 1 / 2 := by rw [div_le_iff₀ hdR]; linarith
  exact ⟨by linarith, h⟩

theorem lsb_integrable_M (hd : 0 < d) {m : ℕ} (hm : 8 * m ≤ d) :
    Integrable (lsb_M d m) (htc_torus d) := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin d => volume.restrict (Ioc (-π) π))
    (f := fun _ (t : ℝ) => |t| ^ (-(4 * m / (d : ℝ))))
    fun _ => htc_integrableOn_abs_rpow (lsb_exponent_gt hd hm).1
  exact h.const_mul _

/-- `∫_torus M_m ≤ (2π)^d e^{8m}` for `d ≥ 8m`. -/
theorem lsb_integral_M_le (hd : 0 < d) {m : ℕ} (hm : 8 * m ≤ d) :
    ∫ k, lsb_M d m k ∂htc_torus d ≤ (2 * π) ^ d * Real.exp (8 * m) := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  obtain ⟨hgt, hle⟩ := lsb_exponent_gt hd hm
  set a : ℝ := 4 * m / (d : ℝ) with ha
  have ha0 : 0 ≤ a := by positivity
  have h1a : 0 < 1 - a := by linarith
  unfold lsb_M htc_torus
  rw [integral_const_mul, integral_fintype_prod_eq_prod
    (f := fun _ (t : ℝ) => |t| ^ (-a)), Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    lsb_integral_abs_rpow hgt]
  rw [show -a + 1 = 1 - a by ring]
  have hval : (π ^ 2 / 2) ^ (2 * m) * (2 * π ^ (1 - a) / (1 - a)) ^ d =
      (2 * π) ^ d / (4 ^ m * (1 - a) ^ d) := by
    have hpa : (π ^ (1 - a)) ^ d = π ^ d / π ^ (4 * m) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le,
        show (1 - a) * (d : ℝ) = (d : ℝ) - ((4 * m : ℕ) : ℝ) by
          rw [ha]; push_cast; field_simp,
        Real.rpow_sub hpi, Real.rpow_natCast, Real.rpow_natCast]
    rw [div_pow (2 * π ^ (1 - a)), mul_pow 2 (π ^ (1 - a)), hpa,
      show (4 : ℝ) ^ m = 2 ^ (2 * m) by rw [pow_mul]; norm_num]
    field_simp
    have h : (1 / 2 : ℝ) ^ (m * 2) * 2 ^ (m * 2) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (π ^ (m * 4) * π ^ d * 2 ^ d) * h
  rw [hval, div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-(8 * m)) ≤ (1 - a) ^ d := by
    calc Real.exp (-(8 * m)) = Real.exp (-2 * a) ^ d := by
          rw [← Real.exp_nat_mul]; congr 1; rw [ha]; field_simp; ring
      _ ≤ (1 - a) ^ d := pow_le_pow_left₀ (Real.exp_pos _).le (lsb_exp_neg_two_mul_le ha0 hle) d
  have h4 : (1 : ℝ) ≤ 4 ^ m := one_le_pow₀ (by norm_num)
  have hE : 1 ≤ Real.exp (8 * m) * (1 - a) ^ d := by
    calc (1 : ℝ) = Real.exp (8 * m) * Real.exp (-(8 * m)) := by
          rw [← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le
  have h2π : 0 ≤ (2 * π) ^ d := by positivity
  calc (2 * π) ^ d = (2 * π) ^ d * 1 * 1 := by ring
    _ ≤ (2 * π) ^ d * (Real.exp (8 * m) * (1 - a) ^ d) * 4 ^ m := by gcongr
    _ = _ := by ring

theorem lsb_continuous_Dhat : Continuous (htc_Dhat (d := d)) := by
  unfold htc_Dhat; fun_prop

/-- Pointwise: `(1 - D̂(k))^{-2m} ≤ M_m(k)` on the torus away from the coordinate hyperplanes. -/
theorem lsb_inv_pow_le_M (hd : 0 < d) (m : ℕ) (k : Fin d → ℝ) (hk : ∀ i, |k i| ≤ π)
    (hk0 : ∀ i, k i ≠ 0) :
    0 < 1 - htc_Dhat k ∧ ((1 - htc_Dhat k) ^ (2 * m))⁻¹ ≤ lsb_M d m k := by
  have hpi := Real.pi_pos
  set P : ℝ := ∏ i, |k i| ^ (2 / (d : ℝ)) with hP
  have hP0 : 0 < P := Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hk0 i)) _
  have hL := htc_one_sub_Dhat_ge hd k hk
  rw [← hP] at hL
  have hcP : 0 < 2 / π ^ 2 * P := by positivity
  have hA : 0 < 1 - htc_Dhat k := hcP.trans_le hL
  refine ⟨hA, ?_⟩
  have hM : lsb_M d m k = ((2 / π ^ 2 * P) ^ (2 * m))⁻¹ := by
    have hprod : ∏ i, |k i| ^ (-(4 * m / (d : ℝ))) = (P ^ (2 * m))⁻¹ := by
      rw [hP, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Real.rpow_neg (abs_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      congr 2; push_cast; ring
    rw [lsb_M, hprod, mul_pow, mul_inv, ← inv_pow (2 / π ^ 2)]
    congr 1
    rw [inv_div, div_pow]
  rw [hM]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hcP.le hL _)

/-! ## C. The SRW Fourier integrals `∫ D̂^{2r} / (1 - D̂)^m = O(d^{-r})` -/

/-- The pointwise split behind the main bound. Either `D ≤ 1/2`, so `(1 - D)^{-m} ≤ 2^m`, or
`D > 1/2`, a large deviation, paid for by `y ≥ 1` and AM–GM `xy ≤ (δx² + y²/δ)/2`. -/
theorem lsb_pointwise {D M δ y : ℝ} (r m : ℕ) (hD1 : D ≤ 1) (hD2 : -1 ≤ D) (hA : 0 < 1 - D)
    (hM : ((1 - D) ^ (2 * m))⁻¹ ≤ M) (hδ : 0 < δ) (hy : 1 / 2 < D → 1 ≤ y) :
    D ^ (2 * r) / (1 - D) ^ m ≤ 2 ^ m * D ^ (2 * r) + δ / 2 * M + y ^ 2 / (2 * δ) := by
  have hD2r : 0 ≤ D ^ (2 * r) := by rw [pow_mul]; positivity
  have hAm : 0 < (1 - D) ^ m := pow_pos hA m
  have hM0 : 0 ≤ M := (inv_nonneg.mpr (pow_pos hA _).le).trans hM
  have hy2 : 0 ≤ y ^ 2 / (2 * δ) := by positivity
  rcases le_or_gt D (1 / 2) with hD | hD
  · have hge : (1 / 2 : ℝ) ^ m ≤ (1 - D) ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h1 : D ^ (2 * r) / (1 - D) ^ m ≤ 2 ^ m * D ^ (2 * r) := by
      rw [div_le_iff₀ hAm]
      have h2 : (2 : ℝ) ^ m * (1 / 2) ^ m = 1 := by rw [← mul_pow]; norm_num
      calc D ^ (2 * r) = 2 ^ m * D ^ (2 * r) * (1 / 2) ^ m := by
            linear_combination (-(D ^ (2 * r))) * h2
        _ ≤ 2 ^ m * D ^ (2 * r) * (1 - D) ^ m := by gcongr
    have : 0 ≤ δ / 2 * M := by positivity
    linarith
  · have hD2r1 : D ^ (2 * r) ≤ 1 := by
      rw [pow_mul]; exact pow_le_one₀ (sq_nonneg _) (by nlinarith)
    set x := ((1 - D) ^ m)⁻¹ with hx
    have hx0 : 0 ≤ x := inv_nonneg.mpr hAm.le
    have hx2 : x ^ 2 ≤ M := by rw [hx, inv_pow, ← pow_mul, mul_comm]; exact hM
    have h1 : D ^ (2 * r) / (1 - D) ^ m ≤ x := by
      rw [div_eq_mul_inv]; exact mul_le_of_le_one_left hx0 hD2r1
    have h2 : x ≤ x * y := le_mul_of_one_le_right hx0 (hy hD)
    have h3 : x * y ≤ δ / 2 * x ^ 2 + y ^ 2 / (2 * δ) := by
      have hid : δ / 2 * x ^ 2 + y ^ 2 / (2 * δ) - x * y = (δ * x - y) ^ 2 / (2 * δ) := by
        field_simp; ring
      have : 0 ≤ (δ * x - y) ^ 2 / (2 * δ) := by positivity
      linarith
    have h4 : δ / 2 * x ^ 2 ≤ δ / 2 * M := mul_le_mul_of_nonneg_left hx2 (by positivity)
    have : 0 ≤ 2 ^ m * D ^ (2 * r) := by positivity
    linarith

/-- The constant `C_{r,m} = 2^m · 2e^{1/2}(2r)! + e^{8m} r! 16^r`. -/
def lsb_C (r m : ℕ) : ℝ :=
  2 ^ m * (2 * Real.exp (1 / 2) * (2 * r).factorial) + Real.exp (8 * m) * r.factorial * 16 ^ r

theorem lsb_C_pos (r m : ℕ) : 0 < lsb_C r m := by unfold lsb_C; positivity

/-- `e^{-d/16} ≤ r! 16^r / d^r`. -/
theorem lsb_exp_neg_le (hd : 0 < d) (r : ℕ) :
    Real.exp (-(d / 16)) ≤ r.factorial * 16 ^ r / (d : ℝ) ^ r := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have h := Real.pow_div_factorial_le_exp (x := (d : ℝ) / 16) (by positivity) r
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  have hf : (0 : ℝ) < r.factorial := by positivity
  rw [div_le_iff₀ hf, div_pow] at h
  have : (d : ℝ) ^ r / 16 ^ r * (r.factorial * 16 ^ r / (d : ℝ) ^ r) = r.factorial := by
    field_simp
  calc (1 : ℝ) = (d : ℝ) ^ r / 16 ^ r * (r.factorial * 16 ^ r / (d : ℝ) ^ r) / r.factorial := by
        rw [this, div_self hf.ne']
    _ ≤ Real.exp (d / 16) * r.factorial * (r.factorial * 16 ^ r / (d : ℝ) ^ r) / r.factorial := by
        gcongr
    _ = _ := by field_simp

/-- **The SRW Fourier integrals.** For every `r, m` and every `d ≥ max(1, 8m)`,
`D̂^{2r} / (1 - D̂)^m` is integrable on the torus and
`∫_{(-π,π]^d} D̂(k)^{2r} / (1 - D̂(k))^m dk ≤ C_{r,m} (2π)^d / d^r`,
with the explicit `C_{r,m} = lsb_C r m` (independent of `d`). -/
theorem lsb_integral_Dhat_pow_div_le (hd : 0 < d) (r m : ℕ) (hm : 8 * m ≤ d) :
    Integrable (fun k => htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ m) (htc_torus d) ∧
      ∫ k, htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ m ∂htc_torus d ≤
        (2 * π) ^ d * lsb_C r m / (d : ℝ) ^ r := by
  have hpi := Real.pi_pos
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  set δ : ℝ := Real.exp (-(d / 16)) with hδ
  have hδ0 : 0 < δ := Real.exp_pos _
  set f : (Fin d → ℝ) → ℝ := fun k => htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ m
  set E : (Fin d → ℝ) → ℝ := fun k => Real.exp ((1 / 2) * lsb_S k) * Real.exp (-(d / 4))
  set g : (Fin d → ℝ) → ℝ := fun k =>
    2 ^ m * htc_Dhat k ^ (2 * r) + δ / 2 * lsb_M d m k + E k / (2 * δ)
  have hcD := lsb_continuous_Dhat (d := d)
  have hDpow : Integrable (fun k => htc_Dhat k ^ (2 * r)) (htc_torus d) := by
    refine Integrable.of_bound (hcD.pow _).aestronglyMeasurable 1
      (Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨htc_neg_one_le_Dhat hd k,
      htc_Dhat_le_one hd k⟩)
  have hEi : Integrable E (htc_torus d) := (lsb_integrable_exp_S (1 / 2)).mul_const _
  have hgi : Integrable g (htc_torus d) :=
    ((hDpow.const_mul _).add ((lsb_integrable_M hd hm).const_mul _)).add (hEi.div_const _)
  have hpt : ∀ᵐ k ∂htc_torus d, 0 ≤ f k ∧ f k ≤ g k := by
    filter_upwards [htc_ae_torus] with k hk
    obtain ⟨hA, hM⟩ := lsb_inv_pow_le_M hd m k (fun i => (hk i).1) (fun i => (hk i).2)
    have hD1 := htc_Dhat_le_one hd k
    have hD2 := htc_neg_one_le_Dhat hd k
    refine ⟨by simp only [f]; rw [pow_mul]; positivity, ?_⟩
    have hy : 1 / 2 < htc_Dhat k → 1 ≤ Real.exp ((lsb_S k - d / 2) / 4) := by
      intro h
      rw [lsb_Dhat_eq, lt_div_iff₀ hdR] at h
      exact Real.one_le_exp (by linarith)
    have hp := lsb_pointwise r m hD1 hD2 hA hM hδ0 hy
    have hsq : Real.exp ((lsb_S k - d / 2) / 4) ^ 2 = E k := by
      simp only [E]; rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [hsq] at hp
    exact hp
  have hfi : Integrable f (htc_torus d) := by
    refine Integrable.mono' hgi ?_ (hpt.mono fun k hk => ?_)
    · exact ((hcD.pow _).measurable.div ((continuous_const.sub hcD).pow _).measurable)
        |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg hk.1]; exact hk.2
  refine ⟨hfi, ?_⟩
  have hle := integral_mono_of_nonneg (hpt.mono fun k hk => hk.1) hgi (hpt.mono fun k hk => hk.2)
  refine hle.trans ?_
  simp only [g]
  have hi1 : Integrable (fun k => 2 ^ m * htc_Dhat k ^ (2 * r)) (htc_torus d) :=
    hDpow.const_mul _
  have hi2 : Integrable (fun k => δ / 2 * lsb_M d m k) (htc_torus d) :=
    (lsb_integrable_M hd hm).const_mul _
  have hi3 : Integrable (fun k => E k / (2 * δ)) (htc_torus d) := hEi.div_const _
  have hi12 : Integrable (fun k => 2 ^ m * htc_Dhat k ^ (2 * r) + δ / 2 * lsb_M d m k)
    (htc_torus d) := hi1.add hi2
  rw [integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_div]
  have h1 := lsb_integral_Dhat_pow_le hd r
  have h2 := lsb_integral_M_le hd hm
  have h3 : ∫ k, E k ∂htc_torus d ≤ (2 * π) ^ d * Real.exp (-(d / 8)) := by
    simp only [E]
    rw [integral_mul_const]
    have := lsb_integral_exp_S_le (d := d) (1 / 2)
    calc (∫ k, Real.exp (1 / 2 * lsb_S k) ∂htc_torus d) * Real.exp (-(d / 4))
        ≤ (2 * π) ^ d * Real.exp (d * (1 / 2) ^ 2 / 2) * Real.exp (-(d / 4)) :=
          mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp := lsb_exp_neg_le hd r
  have he8 : 1 ≤ Real.exp (8 * m) := Real.one_le_exp (by positivity)
  have h2π : 0 < (2 * π) ^ d := by positivity
  -- the two exponentially small terms
  have hsmall : δ / 2 * ∫ k, lsb_M d m k ∂htc_torus d + (∫ k, E k ∂htc_torus d) / (2 * δ) ≤
      (2 * π) ^ d * Real.exp (8 * m) * Real.exp (-(d / 16)) := by
    have hA : δ / 2 * ∫ k, lsb_M d m k ∂htc_torus d ≤
        (2 * π) ^ d * Real.exp (8 * m) * Real.exp (-(d / 16)) / 2 := by
      calc δ / 2 * ∫ k, lsb_M d m k ∂htc_torus d ≤ δ / 2 * ((2 * π) ^ d * Real.exp (8 * m)) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by rw [hδ]; ring
    have hB : (∫ k, E k ∂htc_torus d) / (2 * δ) ≤
        (2 * π) ^ d * Real.exp (-(d / 16)) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc ∫ k, E k ∂htc_torus d ≤ (2 * π) ^ d * Real.exp (-(d / 8)) := h3
        _ = (2 * π) ^ d * Real.exp (-(d / 16)) / 2 * (2 * δ) := by
            rw [hδ, show -((d : ℝ) / 8) = -(d / 16) + -(d / 16) by ring, Real.exp_add]; ring
    have : (2 * π) ^ d * Real.exp (-(d / 16)) / 2 ≤
        (2 * π) ^ d * Real.exp (8 * m) * Real.exp (-(d / 16)) / 2 := by
      have := Real.exp_pos (-(d / 16) : ℝ)
      gcongr
      exact le_mul_of_one_le_right h2π.le he8
    linarith
  have hD : 2 ^ m * ∫ k, htc_Dhat k ^ (2 * r) ∂htc_torus d ≤
      2 ^ m * ((2 * π) ^ d * (2 * Real.exp (1 / 2) * (2 * r).factorial) / (d : ℝ) ^ r) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsmall' : (2 * π) ^ d * Real.exp (8 * m) * Real.exp (-(d / 16)) ≤
      (2 * π) ^ d * Real.exp (8 * m) * (r.factorial * 16 ^ r / (d : ℝ) ^ r) :=
    mul_le_mul_of_nonneg_left hexp (by positivity)
  have hfin : 2 ^ m * ((2 * π) ^ d * (2 * Real.exp (1 / 2) * (2 * r).factorial) / (d : ℝ) ^ r) +
      (2 * π) ^ d * Real.exp (8 * m) * (r.factorial * 16 ^ r / (d : ℝ) ^ r) =
      (2 * π) ^ d * lsb_C r m / (d : ℝ) ^ r := by
    unfold lsb_C; field_simp
  linarith

/-- **Normalized form, `O(d^{-r})`.** `(2π)^{-d} ∫ D̂^{2r} / (1 - D̂)^m ≤ C_{r,m} / d^r`
for `d ≥ max(1, 8m)`; in particular for `m, r ∈ {1, 2, 3}` and every `d ≥ 24`. -/
theorem lsb_avg_Dhat_pow_div_le (hd : 0 < d) (r m : ℕ) (hm : 8 * m ≤ d) :
    ((2 * π) ^ d)⁻¹ * ∫ k, htc_Dhat k ^ (2 * r) / (1 - htc_Dhat k) ^ m ∂htc_torus d ≤
      lsb_C r m / (d : ℝ) ^ r := by
  have h2π : 0 < (2 * π) ^ d := by have := Real.pi_pos; positivity
  rw [inv_mul_le_iff₀ h2π]
  exact (lsb_integral_Dhat_pow_div_le hd r m hm).2.trans_eq (by ring)

/-! ## D. Cosine splitting -/

theorem lsb_abs_sin_add_le (a b : ℝ) : |Real.sin (a + b)| ≤ |Real.sin a| + |Real.sin b| := by
  rw [Real.sin_add]
  calc |Real.sin a * Real.cos b + Real.cos a * Real.sin b|
      ≤ |Real.sin a * Real.cos b| + |Real.cos a * Real.sin b| := abs_add_le _ _
    _ = |Real.sin a| * |Real.cos b| + |Real.cos a| * |Real.sin b| := by rw [abs_mul, abs_mul]
    _ ≤ |Real.sin a| * 1 + 1 * |Real.sin b| := by
        gcongr
        · exact Real.abs_cos_le_one b
        · exact Real.abs_cos_le_one a
    _ = _ := by ring

theorem lsb_abs_sin_sum_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) :
    |Real.sin (∑ j ∈ s, t j)| ≤ ∑ j ∈ s, |Real.sin (t j)| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (lsb_abs_sin_add_le _ _).trans (by linarith)

theorem lsb_one_sub_cos_eq (x : ℝ) : 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := by
  have h := Real.cos_two_mul (x / 2)
  have h2 := Real.sin_sq_add_cos_sq (x / 2)
  rw [show 2 * (x / 2) = x by ring] at h
  linarith

/-- **Cosine splitting.** `1 - cos(∑_{j ∈ s} t_j) ≤ |s| ∑_{j ∈ s} (1 - cos t_j)`. -/
theorem lsb_one_sub_cos_sum_le {ι : Type*} (s : Finset ι) (t : ι → ℝ) :
    1 - Real.cos (∑ j ∈ s, t j) ≤ s.card * ∑ j ∈ s, (1 - Real.cos (t j)) := by
  rw [lsb_one_sub_cos_eq, Finset.sum_div]
  simp_rw [lsb_one_sub_cos_eq]
  have h1 : Real.sin (∑ j ∈ s, t j / 2) ^ 2 ≤ (∑ j ∈ s, |Real.sin (t j / 2)|) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (lsb_abs_sin_sum_le s _) 2
  have h2 := sq_sum_le_card_mul_sum_sq (s := s) (f := fun j => |Real.sin (t j / 2)|)
  simp only [sq_abs] at h2
  rw [← Finset.mul_sum]
  nlinarith

/-- `k · (x + y) = k · x + k · y`, summed over a finset. -/
theorem lsb_dot_sum {ι : Type*} (s : Finset ι) (k : Fin d → ℝ) (x : ι → Site d) :
    htc_dot k (∑ j ∈ s, x j) = ∑ j ∈ s, htc_dot k (x j) := by
  unfold htc_dot
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_apply, Int.cast_sum, Finset.mul_sum]

/-- **Cosine splitting, lattice form** (Slade's (5.x)):
`1 - cos(k · ∑_{j ∈ s} x_j) ≤ |s| ∑_{j ∈ s} (1 - cos(k · x_j))`. -/
theorem lsb_one_sub_cos_dot_sum_le {ι : Type*} (s : Finset ι) (k : Fin d → ℝ)
    (x : ι → Site d) :
    1 - Real.cos (htc_dot k (∑ j ∈ s, x j)) ≤
      s.card * ∑ j ∈ s, (1 - Real.cos (htc_dot k (x j))) := by
  rw [lsb_dot_sum]
  exact lsb_one_sub_cos_sum_le s _

/-! ## E. The three bootstrap functions -/

/-- `f₁(p) = 2dp`. -/
def lsb_f1 (d : ℕ) (p : ℝ) : ℝ := 2 * d * p

/-- Slade's `μ_p`, defined by `χ(p) = Ĉ_{μ_p}(0) = 1/(1 - μ_p)`: `μ_p = 1 - 1/χ(p)`. -/
def lsb_mu (d : ℕ) (p : ℝ) : ℝ := 1 - 1 / tri_chi d p

/-- The massive SRW Green function `Ĉ_μ(k) = 1/(1 - μ D̂(k))`. -/
def lsb_Chat (μ : ℝ) (k : Fin d → ℝ) : ℝ := 1 / (1 - μ * htc_Dhat k)

/-- The discrete Laplacian `Δ_k f̂(l) = f̂(l + k) + f̂(l - k) - 2 f̂(l)`. -/
def lsb_lap (f : (Fin d → ℝ) → ℝ) (k l : Fin d → ℝ) : ℝ := f (l + k) + f (l - k) - 2 * f l

/-- Slade's weight `U_μ(k, l) = 16 Ĉ_μ(k)^{-1} [Ĉ_μ(l-k)Ĉ_μ(l) + Ĉ_μ(l)Ĉ_μ(l+k) +
Ĉ_μ(l-k)Ĉ_μ(l+k)]` (Saint-Flour notes, (5.x)). -/
def lsb_U (μ : ℝ) (k l : Fin d → ℝ) : ℝ :=
  16 * (1 - μ * htc_Dhat k) * (lsb_Chat μ (l - k) * lsb_Chat μ l + lsb_Chat μ l * lsb_Chat μ (l + k)
    + lsb_Chat μ (l - k) * lsb_Chat μ (l + k))

/-- The ratio `|Δ_k τ̂_p(l)| / U_{μ_p}(k, l)`. -/
def lsb_g3 (d : ℕ) (p : ℝ) (kl : (Fin d → ℝ) × (Fin d → ℝ)) : ℝ :=
  |lsb_lap (fun l => (htc_tauHat d p l).re) kl.1 kl.2| / lsb_U (lsb_mu d p) kl.1 kl.2

/-- `f₃(p) = sup_{k,l} |Δ_k τ̂_p(l)| / U_{μ_p}(k, l)`. -/
def lsb_f3 (d : ℕ) (p : ℝ) : ℝ := ⨆ kl, lsb_g3 d p kl

/-! ### Elementary bounds for the weight -/

theorem lsb_den_ge {μ D c : ℝ} (hc0 : 0 < c) (hμ : 0 ≤ μ) (hc : c ≤ 1 - μ) (hD1 : D ≤ 1)
    (hD2 : -1 ≤ D) : c ≤ 1 - μ * D ∧ 1 - μ * D ≤ 2 := by
  have hμ1 : μ ≤ 1 := by linarith
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hD1 hμ]
  · nlinarith [mul_le_mul_of_nonneg_left hD2 hμ]

theorem lsb_inv_sub_le {x y c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) :
    |1 / x - 1 / y| ≤ |x - y| / c ^ 2 := by
  have hx0 : 0 < x := hc.trans_le hx
  have hy0 : 0 < y := hc.trans_le hy
  rw [div_sub_div _ _ hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0), abs_sub_comm]
  simp only [one_mul, mul_one]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity)
    (by nlinarith [mul_le_mul hx hy hc.le hx0.le])

theorem lsb_mul_sub_le {x x' y y' B : ℝ} (hx : |x| ≤ B) (hy' : |y'| ≤ B) :
    |x * y - x' * y'| ≤ B * |x - x'| + B * |y - y'| := by
  have : x * y - x' * y' = x * (y - y') + (x - x') * y' := by ring
  rw [this]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  nlinarith [abs_nonneg (y - y'), abs_nonneg (x - x'), abs_nonneg x, abs_nonneg y']

/-- The weight as a function of `μ` and the four values `D̂(k), D̂(l-k), D̂(l), D̂(l+k)`. -/
def lsb_Uf (μ a b e f : ℝ) : ℝ :=
  16 * (1 - μ * a) * (1 / (1 - μ * b) * (1 / (1 - μ * e)) + 1 / (1 - μ * e) * (1 / (1 - μ * f))
    + 1 / (1 - μ * b) * (1 / (1 - μ * f)))

theorem lsb_U_eq (μ : ℝ) (k l : Fin d → ℝ) :
    lsb_U μ k l = lsb_Uf μ (htc_Dhat k) (htc_Dhat (l - k)) (htc_Dhat l) (htc_Dhat (l + k)) := rfl

/-- `U_μ ≥ 12c` when `1 - μ ≥ c > 0`. -/
theorem lsb_Uf_ge {μ a b e f c : ℝ} (hc0 : 0 < c) (hμ : 0 ≤ μ) (hc : c ≤ 1 - μ) (ha : |a| ≤ 1)
    (hb : |b| ≤ 1) (he : |e| ≤ 1) (hf : |f| ≤ 1) : 12 * c ≤ lsb_Uf μ a b e f := by
  have hC : ∀ D : ℝ, |D| ≤ 1 → 1 / 2 ≤ 1 / (1 - μ * D) := fun D hD => by
    obtain ⟨h1, h2⟩ := lsb_den_ge hc0 hμ hc (abs_le.mp hD).2 (abs_le.mp hD).1
    rw [div_le_div_iff₀ (by norm_num) (hc0.trans_le h1)]; linarith
  obtain ⟨ha1, _⟩ := lsb_den_ge hc0 hμ hc (abs_le.mp ha).2 (abs_le.mp ha).1
  have hb' := hC b hb
  have he' := hC e he
  have hf' := hC f hf
  have hS : 3 / 4 ≤ 1 / (1 - μ * b) * (1 / (1 - μ * e)) + 1 / (1 - μ * e) * (1 / (1 - μ * f))
      + 1 / (1 - μ * b) * (1 / (1 - μ * f)) := by nlinarith
  unfold lsb_Uf
  nlinarith

theorem lsb_C_bound {μ D c : ℝ} (hc0 : 0 < c) (hμ : 0 ≤ μ) (hc : c ≤ 1 - μ) (hD : |D| ≤ 1) :
    |1 / (1 - μ * D)| ≤ 1 / c := by
  obtain ⟨h1, _⟩ := lsb_den_ge hc0 hμ hc (abs_le.mp hD).2 (abs_le.mp hD).1
  rw [abs_of_pos (by have := hc0.trans_le h1; positivity)]
  exact one_div_le_one_div_of_le hc0 h1

theorem lsb_C_lip {μ ν D c : ℝ} (hc0 : 0 < c) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (hcμ : c ≤ 1 - μ)
    (hcν : c ≤ 1 - ν) (hD : |D| ≤ 1) :
    |1 / (1 - μ * D) - 1 / (1 - ν * D)| ≤ |μ - ν| / c ^ 2 := by
  obtain ⟨h1, _⟩ := lsb_den_ge hc0 hμ hcμ (abs_le.mp hD).2 (abs_le.mp hD).1
  obtain ⟨h2, _⟩ := lsb_den_ge hc0 hν hcν (abs_le.mp hD).2 (abs_le.mp hD).1
  refine (lsb_inv_sub_le hc0 h1 h2).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  rw [show 1 - μ * D - (1 - ν * D) = -((μ - ν) * D) by ring, abs_neg, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hD

/-- **`U` is Lipschitz in `μ`** on `{μ ≥ 0, 1 - μ ≥ c}`, uniformly in the `D̂` values. -/
theorem lsb_Uf_lip {μ ν a b e f c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (hcμ : c ≤ 1 - μ) (hcν : c ≤ 1 - ν) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (he : |e| ≤ 1)
    (hf : |f| ≤ 1) : |lsb_Uf μ a b e f - lsb_Uf ν a b e f| ≤ 240 / c ^ 3 * |μ - ν| := by
  set ε := |μ - ν| with hε
  have hε0 : 0 ≤ ε := abs_nonneg _
  have hB := fun D (hD : |D| ≤ 1) => lsb_C_bound hc0 hμ hcμ hD
  have hB' := fun D (hD : |D| ≤ 1) => lsb_C_bound hc0 hν hcν hD
  have hL := fun D (hD : |D| ≤ 1) => lsb_C_lip hc0 hμ hν hcμ hcν hD
  have hpair : ∀ D E : ℝ, |D| ≤ 1 → |E| ≤ 1 →
      |1 / (1 - μ * D) * (1 / (1 - μ * E)) - 1 / (1 - ν * D) * (1 / (1 - ν * E))| ≤
        2 * ε / c ^ 3 := by
    intro D E hD hE
    refine (lsb_mul_sub_le (hB D hD) (hB' E hE)).trans ?_
    have h1 := mul_le_mul_of_nonneg_left (hL D hD) (by positivity : (0 : ℝ) ≤ 1 / c)
    have h2 := mul_le_mul_of_nonneg_left (hL E hE) (by positivity : (0 : ℝ) ≤ 1 / c)
    rw [← hε] at h1 h2
    have : 1 / c * (ε / c ^ 2) = ε / c ^ 3 := by field_simp
    have : 2 * ε / c ^ 3 = ε / c ^ 3 + ε / c ^ 3 := by ring
    linarith
  have hpb : ∀ D E : ℝ, |D| ≤ 1 → |E| ≤ 1 →
      |1 / (1 - ν * D) * (1 / (1 - ν * E))| ≤ 1 / c ^ 2 := by
    intro D E hD hE
    rw [abs_mul, show (1 : ℝ) / c ^ 2 = 1 / c * (1 / c) by ring]
    exact mul_le_mul (hB' D hD) (hB' E hE) (abs_nonneg _) (by positivity)
  set S := 1 / (1 - μ * b) * (1 / (1 - μ * e)) + 1 / (1 - μ * e) * (1 / (1 - μ * f))
    + 1 / (1 - μ * b) * (1 / (1 - μ * f)) with hS
  set S' := 1 / (1 - ν * b) * (1 / (1 - ν * e)) + 1 / (1 - ν * e) * (1 / (1 - ν * f))
    + 1 / (1 - ν * b) * (1 / (1 - ν * f)) with hS'
  have hSd : |S - S'| ≤ 6 * ε / c ^ 3 := by
    have e1 := hpair b e hb he
    have e2 := hpair e f he hf
    have e3 := hpair b f hb hf
    have : S - S' = (1 / (1 - μ * b) * (1 / (1 - μ * e)) - 1 / (1 - ν * b) * (1 / (1 - ν * e)))
        + (1 / (1 - μ * e) * (1 / (1 - μ * f)) - 1 / (1 - ν * e) * (1 / (1 - ν * f)))
        + (1 / (1 - μ * b) * (1 / (1 - μ * f)) - 1 / (1 - ν * b) * (1 / (1 - ν * f))) := by
      rw [hS, hS']; ring
    rw [this]
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (1 / (1 - μ * b) * (1 / (1 - μ * e)) - 1 / (1 - ν * b) * (1 / (1 - ν * e)))
      (1 / (1 - μ * e) * (1 / (1 - μ * f)) - 1 / (1 - ν * e) * (1 / (1 - ν * f)))
    have : 6 * ε / c ^ 3 = 2 * ε / c ^ 3 + 2 * ε / c ^ 3 + 2 * ε / c ^ 3 := by ring
    linarith
  have hSb : |S'| ≤ 3 / c ^ 2 := by
    have e1 := hpb b e hb he
    have e2 := hpb e f he hf
    have e3 := hpb b f hb hf
    rw [hS']
    refine (abs_add_le _ _).trans ?_
    have := abs_add_le (1 / (1 - ν * b) * (1 / (1 - ν * e))) (1 / (1 - ν * e) * (1 / (1 - ν * f)))
    have : (3 : ℝ) / c ^ 2 = 1 / c ^ 2 + 1 / c ^ 2 + 1 / c ^ 2 := by ring
    linarith
  have hx : |16 * (1 - μ * a)| ≤ 32 := by
    obtain ⟨h1, h2⟩ := lsb_den_ge hc0 hμ hcμ (abs_le.mp ha).2 (abs_le.mp ha).1
    rw [abs_of_pos (by linarith)]; linarith
  have hxd : |16 * (1 - μ * a) - 16 * (1 - ν * a)| ≤ 16 * ε := by
    rw [show 16 * (1 - μ * a) - 16 * (1 - ν * a) = -(16 * ((μ - ν) * a)) by ring, abs_neg,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 16)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hε0 ha) (by norm_num)
  have hU : lsb_Uf μ a b e f - lsb_Uf ν a b e f =
      16 * (1 - μ * a) * (S - S') + (16 * (1 - μ * a) - 16 * (1 - ν * a)) * S' := by
    unfold lsb_Uf; rw [hS, hS']; ring
  rw [hU]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (16 * (1 - μ * a)) (S - S'), abs_mul (16 * (1 - μ * a) - 16 * (1 - ν * a)) S']
  have hc3 : 1 / c ^ 2 ≤ 1 / c ^ 3 := by
    apply one_div_le_one_div_of_le (by positivity)
    calc c ^ 3 = c ^ 2 * c := by ring
      _ ≤ c ^ 2 * 1 := by gcongr
      _ = c ^ 2 := by ring
  have t1 : |16 * (1 - μ * a)| * |S - S'| ≤ 32 * (6 * ε / c ^ 3) :=
    mul_le_mul hx hSd (abs_nonneg _) (by norm_num)
  have t2 : |16 * (1 - μ * a) - 16 * (1 - ν * a)| * |S'| ≤ 16 * ε * (3 / c ^ 2) :=
    mul_le_mul hxd hSb (abs_nonneg _) (by positivity)
  have t3 : 16 * ε * (3 / c ^ 2) ≤ 16 * ε * (3 / c ^ 3) := by
    have : 3 / c ^ 2 ≤ 3 / c ^ 3 := by
      rw [show (3 : ℝ) / c ^ 2 = 3 * (1 / c ^ 2) by ring,
        show (3 : ℝ) / c ^ 3 = 3 * (1 / c ^ 3) by ring]
      linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have : 32 * (6 * ε / c ^ 3) + 16 * ε * (3 / c ^ 3) = 240 / c ^ 3 * ε := by ring
  linarith

/-! ### `f₃` is finite, starts at `0`, and is continuous below `p_c` -/

theorem lsb_abs_Dhat_le (hd : 0 < d) (k : Fin d → ℝ) : |htc_Dhat k| ≤ 1 :=
  abs_le.mpr ⟨htc_neg_one_le_Dhat hd k, htc_Dhat_le_one hd k⟩

theorem lsb_abs_tauHat_re_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (k : Fin d → ℝ) : |(htc_tauHat d p k).re| ≤ tri_chi d p := by
  refine (Complex.abs_re_le_norm _).trans ((htc_norm_ft_le _
    (htc_summable_abs_conn hd hp0 hp) k).trans_eq ?_)
  exact tsum_congr fun x => abs_of_nonneg (tri_conn_nonneg d p _ x)

theorem lsb_abs_lap_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (k l : Fin d → ℝ) :
    |lsb_lap (fun l => (htc_tauHat d p l).re) k l| ≤ 4 * tri_chi d p := by
  unfold lsb_lap
  have h1 := lsb_abs_tauHat_re_le hd hp0 hp (l + k)
  have h2 := lsb_abs_tauHat_re_le hd hp0 hp (l - k)
  have h3 := lsb_abs_tauHat_re_le hd hp0 hp l
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem lsb_abs_lap_sub_le (hd : 0 < d) {p q : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hq : q < pc d)
    (k l : Fin d → ℝ) :
    |lsb_lap (fun l => (htc_tauHat d q l).re) k l - lsb_lap (fun l => (htc_tauHat d p l).re) k l|
      ≤ 4 * (tri_chi d q - tri_chi d p) := by
  unfold lsb_lap
  have h1 := htc_tauHat_re_sub_le hd hp0 hpq hq (l + k)
  have h2 := htc_tauHat_re_sub_le hd hp0 hpq hq (l - k)
  have h3 := htc_tauHat_re_sub_le hd hp0 hpq hq l
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith

theorem lsb_mu_facts (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    0 ≤ lsb_mu d p ∧ 1 - lsb_mu d p = 1 / tri_chi d p := by
  have h1 := tri_one_le_chi hd hp0 hp
  refine ⟨?_, by unfold lsb_mu; ring⟩
  unfold lsb_mu
  have : 1 / tri_chi d p ≤ 1 := by rw [div_le_one (by linarith)]; exact h1
  linarith

/-- `U_{μ_p}(k, l) ≥ 12 c` whenever `c ≤ 1/χ(p)`, `c > 0`. -/
theorem lsb_U_ge (hd : 0 < d) {p c : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) (hc0 : 0 < c)
    (hc : c ≤ 1 / tri_chi d p) (k l : Fin d → ℝ) : 12 * c ≤ lsb_U (lsb_mu d p) k l := by
  obtain ⟨hμ, hμ1⟩ := lsb_mu_facts hd hp0 hp
  rw [lsb_U_eq]
  exact lsb_Uf_ge hc0 hμ (hμ1 ▸ hc) (lsb_abs_Dhat_le hd _) (lsb_abs_Dhat_le hd _)
    (lsb_abs_Dhat_le hd _) (lsb_abs_Dhat_le hd _)

theorem lsb_g3_le (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (kl : (Fin d → ℝ) × (Fin d → ℝ)) : lsb_g3 d p kl ≤ tri_chi d p ^ 2 / 3 := by
  have hχ := tri_chi_pos hd hp0 hp
  have hU := lsb_U_ge hd hp0 hp (c := 1 / tri_chi d p) (by positivity) le_rfl kl.1 kl.2
  have hU0 : 0 < lsb_U (lsb_mu d p) kl.1 kl.2 := lt_of_lt_of_le (by positivity) hU
  unfold lsb_g3
  rw [div_le_iff₀ hU0]
  have hN := lsb_abs_lap_le hd hp0 hp kl.1 kl.2
  calc _ ≤ 4 * tri_chi d p := hN
    _ = tri_chi d p ^ 2 / 3 * (12 * (1 / tri_chi d p)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hU (by positivity)

theorem lsb_bddAbove_g3 (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d) :
    BddAbove (range (lsb_g3 d p)) :=
  ⟨_, by rintro _ ⟨kl, rfl⟩; exact lsb_g3_le hd hp0 hp kl⟩

theorem lsb_g3_le_f3 (hd : 0 < d) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc d)
    (kl : (Fin d → ℝ) × (Fin d → ℝ)) : lsb_g3 d p kl ≤ lsb_f3 d p :=
  le_ciSup (lsb_bddAbove_g3 hd hp0 hp) kl

/-- `f₃(0) = 0`, since `τ̂_0 ≡ 1`. -/
theorem lsb_f3_zero : lsb_f3 d 0 = 0 := by
  have : ∀ kl, lsb_g3 d 0 kl = 0 := fun kl => by
    simp [lsb_g3, lsb_lap, htc_tauHat_zero_p]; norm_num
  simp only [lsb_f3, this, ciSup_const]

/-- **Uniform Lipschitz bound in `χ`.** For `0 ≤ p ≤ q ≤ r < p_c` and every `(k, l)`,
`|g₃(q) - g₃(p)| ≤ L_r (χ(q) - χ(p))` with `L_r = χ(r) + 8 χ(r)^6`. -/
theorem lsb_abs_g3_sub_le (hd : 0 < d) {p q r : ℝ} (hp0 : 0 ≤ p) (hpq : p ≤ q) (hqr : q ≤ r)
    (hr : r < pc d) (kl : (Fin d → ℝ) × (Fin d → ℝ)) :
    |lsb_g3 d q kl - lsb_g3 d p kl| ≤
      (tri_chi d r + 8 * tri_chi d r ^ 6) * (tri_chi d q - tri_chi d p) := by
  have hq : q < pc d := lt_of_le_of_lt hqr hr
  have hp : p < pc d := lt_of_le_of_lt hpq hq
  have hq0 : 0 ≤ q := hp0.trans hpq
  have hr0 : 0 ≤ r := hq0.trans hqr
  have hmono := tri_chi_monotoneOn hd
  have hχpq : tri_chi d p ≤ tri_chi d q := hmono ⟨hp0, hp⟩ ⟨hq0, hq⟩ hpq
  have hχqr : tri_chi d q ≤ tri_chi d r := hmono ⟨hq0, hq⟩ ⟨hr0, hr⟩ hqr
  have hχp1 := tri_one_le_chi hd hp0 hp
  have hχq1 := tri_one_le_chi hd hq0 hq
  have hχr1 := tri_one_le_chi hd hr0 hr
  set R := tri_chi d r with hR
  set c : ℝ := 1 / R with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one (by linarith)]; exact hχr1
  have hcp : c ≤ 1 / tri_chi d p := one_div_le_one_div_of_le (by linarith) (hχpq.trans hχqr)
  have hcq : c ≤ 1 / tri_chi d q := one_div_le_one_div_of_le (by linarith) hχqr
  obtain ⟨hμp, hμp1⟩ := lsb_mu_facts hd hp0 hp
  obtain ⟨hμq, hμq1⟩ := lsb_mu_facts hd hq0 hq
  set Δ := tri_chi d q - tri_chi d p with hΔ
  have hΔ0 : 0 ≤ Δ := by linarith
  -- the μ increment
  have hμd : |lsb_mu d q - lsb_mu d p| ≤ Δ := by
    have : lsb_mu d q - lsb_mu d p = Δ / (tri_chi d p * tri_chi d q) := by
      unfold lsb_mu; rw [hΔ]; field_simp; ring
    rw [this, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ tri_chi d p * tri_chi d q := one_le_mul_of_one_le_of_one_le hχp1 hχq1
    nlinarith [mul_le_mul_of_nonneg_left h1 hΔ0]
  -- the weights
  obtain ⟨k, l⟩ := kl
  set Up := lsb_U (lsb_mu d p) k l
  set Uq := lsb_U (lsb_mu d q) k l
  have hUp : 12 * c ≤ Up := lsb_U_ge hd hp0 hp hc0 hcp k l
  have hUq : 12 * c ≤ Uq := lsb_U_ge hd hq0 hq hc0 hcq k l
  have hUd : |Uq - Up| ≤ 240 / c ^ 3 * Δ := by
    simp only [Uq, Up, lsb_U_eq]
    refine (lsb_Uf_lip hc0 hc1 hμq hμp (hμq1 ▸ hcq) (hμp1 ▸ hcp) (lsb_abs_Dhat_le hd _)
      (lsb_abs_Dhat_le hd _) (lsb_abs_Dhat_le hd _) (lsb_abs_Dhat_le hd _)).trans ?_
    exact mul_le_mul_of_nonneg_left hμd (by positivity)
  have h12c : 0 < 12 * c := by positivity
  have hinv : |1 / Uq - 1 / Up| ≤ 2 / c ^ 5 * Δ := by
    refine (lsb_inv_sub_le h12c hUq hUp).trans ?_
    rw [div_le_iff₀ (by positivity)]
    calc |Uq - Up| ≤ 240 / c ^ 3 * Δ := hUd
      _ ≤ 2 / c ^ 5 * Δ * (12 * c) ^ 2 := by
          have : 2 / c ^ 5 * Δ * (12 * c) ^ 2 = 288 / c ^ 3 * Δ := by field_simp; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num)
            (by positivity)) hΔ0
  set Np := lsb_lap (fun l => (htc_tauHat d p l).re) k l
  set Nq := lsb_lap (fun l => (htc_tauHat d q l).re) k l
  have hNd : |Nq - Np| ≤ 4 * Δ := lsb_abs_lap_sub_le hd hp0 hpq hq k l
  have hNp : |Np| ≤ 4 * R :=
    (lsb_abs_lap_le hd hp0 hp k l).trans (by linarith [hχpq.trans hχqr])
  have hsplit : lsb_g3 d q (k, l) - lsb_g3 d p (k, l) =
      (|Nq| - |Np|) * (1 / Uq) + |Np| * (1 / Uq - 1 / Up) := by
    simp only [lsb_g3, Np, Nq, Uq, Up]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_abs]
  have hUq0 : 0 < Uq := h12c.trans_le hUq
  have t1 : |(|Nq| - |Np|)| * |1 / Uq| ≤ 4 * Δ * (1 / (12 * c)) := by
    refine mul_le_mul ((abs_abs_sub_abs_le_abs_sub _ _).trans hNd) ?_ (abs_nonneg _)
      (by positivity)
    rw [abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le h12c hUq
  have t2 : |Np| * |1 / Uq - 1 / Up| ≤ 4 * R * (2 / c ^ 5 * Δ) :=
    mul_le_mul hNp hinv (abs_nonneg _) (by positivity)
  have hcR : c * R = 1 := by rw [hc]; field_simp
  have e1 : 4 * Δ * (1 / (12 * c)) ≤ R * Δ := by
    have : 4 * Δ * (1 / (12 * c)) = R * Δ / 3 := by
      field_simp; rw [hc]; field_simp; ring
    rw [this]; nlinarith
  have e2 : 4 * R * (2 / c ^ 5 * Δ) = 8 * R ^ 6 * Δ := by
    have : 1 / c ^ 5 = R ^ 5 := by rw [hc]; field_simp
    calc 4 * R * (2 / c ^ 5 * Δ) = 8 * R * (1 / c ^ 5) * Δ := by ring
      _ = _ := by rw [this]; ring
  nlinarith

/-- A supremum of uniformly-Lipschitz-in-`h` functions is continuous wherever `h` is. -/
theorem lsb_continuousOn_iSup {ι : Type*} {G : ℝ → ι → ℝ} {h : ℝ → ℝ} {s : Set ℝ}
    (hb : ∀ p ∈ s, BddAbove (range (G p)))
    (hL : ∀ p ∈ s, ∀ q ∈ s, ∀ i, |G q i - G p i| ≤ |h q - h p|) (hh : ContinuousOn h s) :
    ContinuousOn (fun p => ⨆ i, G p i) s := by
  have hS : ∀ p ∈ s, ∀ q ∈ s, |(⨆ i, G q i) - ⨆ i, G p i| ≤ |h q - h p| := by
    intro p hp q hq
    rcases isEmpty_or_nonempty ι with hι | hι
    · simp
    rw [abs_le]
    constructor
    · have : (⨆ i, G p i) ≤ (⨆ i, G q i) + |h q - h p| :=
        ciSup_le fun i => by
          have := (abs_le.mp (hL p hp q hq i)).1
          have := le_ciSup (hb q hq) i
          linarith
      linarith
    · have : (⨆ i, G q i) ≤ (⨆ i, G p i) + |h q - h p| :=
        ciSup_le fun i => by
          have := (abs_le.mp (hL p hp q hq i)).2
          have := le_ciSup (hb p hp) i
          linarith
      linarith
  intro p hp
  have hc := hh p hp
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at hc ⊢
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [Real.norm_eq_abs]
  exact hS p hp q hq

/-- **`f₃` is continuous on every `[0, r] ⊂ [0, p_c)`.** -/
theorem lsb_continuousOn_f3 (hd : 0 < d) {r : ℝ} (hr : r < pc d) :
    ContinuousOn (lsb_f3 d) (Icc 0 r) := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · rw [Icc_eq_empty (not_le.mpr hr0)]; exact continuousOn_empty _
  set L := tri_chi d r + 8 * tri_chi d r ^ 6 with hL
  have hL0 : 0 ≤ L := by have := tri_chi_pos hd hr0 hr; positivity
  refine lsb_continuousOn_iSup (h := fun p => L * tri_chi d p)
    (fun p hp => lsb_bddAbove_g3 hd hp.1 (lt_of_le_of_lt hp.2 hr)) ?_
    ((anT_continuousOn_chi hd le_rfl hr).const_smul L)
  intro p hp q hq kl
  rw [← mul_sub, abs_mul, abs_of_nonneg hL0]
  rcases le_total p q with h | h
  · exact (lsb_abs_g3_sub_le hd hp.1 h hq.2 hr kl).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hL0)
  · rw [abs_sub_comm, abs_sub_comm (tri_chi d q)]
    exact (lsb_abs_g3_sub_le hd hq.1 h hp.2 hr kl).trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) hL0)

theorem lsb_continuousOn_f1 (r : ℝ) : ContinuousOn (lsb_f1 d) (Icc 0 r) := by
  unfold lsb_f1; fun_prop

/-! ## F. The three-function bootstrap -/

/-- **Three-function forbidden-region lemma.** If `f₁, f₂, f₃` are continuous on every
`[0, r] ⊂ [0, q)`, start below `a₁, a₂, a₃`, and `fᵢ(p) ≤ bᵢ` for all `i` forces `fᵢ(p) ≤ aᵢ` for
all `i` (with `aᵢ < bᵢ`), then `fᵢ ≤ aᵢ` on all of `[0, q)`. Reduces to `htc_bootstrap` for
`max_i (fᵢ - aᵢ)/(bᵢ - aᵢ)`. -/
theorem lsb_bootstrap3 {f₁ f₂ f₃ : ℝ → ℝ} {q a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ < b₁)
    (h₂ : a₂ < b₂) (h₃ : a₃ < b₃)
    (hc : ∀ r, r < q → ContinuousOn f₁ (Icc 0 r) ∧ ContinuousOn f₂ (Icc 0 r) ∧
      ContinuousOn f₃ (Icc 0 r))
    (h0 : f₁ 0 ≤ a₁ ∧ f₂ 0 ≤ a₂ ∧ f₃ 0 ≤ a₃)
    (himp : ∀ p, 0 ≤ p → p < q → f₁ p ≤ b₁ → f₂ p ≤ b₂ → f₃ p ≤ b₃ →
      f₁ p ≤ a₁ ∧ f₂ p ≤ a₂ ∧ f₃ p ≤ a₃) :
    ∀ p, 0 ≤ p → p < q → f₁ p ≤ a₁ ∧ f₂ p ≤ a₂ ∧ f₃ p ≤ a₃ := by
  set g : ℝ → ℝ := fun p => max (max ((f₁ p - a₁) / (b₁ - a₁)) ((f₂ p - a₂) / (b₂ - a₂)))
    ((f₃ p - a₃) / (b₃ - a₃)) with hg
  have e₁ := sub_pos.mpr h₁
  have e₂ := sub_pos.mpr h₂
  have e₃ := sub_pos.mpr h₃
  have hle0 : ∀ p, g p ≤ 0 ↔ f₁ p ≤ a₁ ∧ f₂ p ≤ a₂ ∧ f₃ p ≤ a₃ := by
    intro p
    simp only [hg, max_le_iff, div_nonpos_iff, sub_nonpos]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨?_, ?_, ?_⟩
      · rcases h1 with h | h
        · linarith [h.2]
        · exact h.1
      · rcases h2 with h | h
        · linarith [h.2]
        · exact h.1
      · rcases h3 with h | h
        · linarith [h.2]
        · exact h.1
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨Or.inr ⟨h1, e₁.le⟩, Or.inr ⟨h2, e₂.le⟩⟩, Or.inr ⟨h3, e₃.le⟩⟩
  have hle1 : ∀ p, g p ≤ 1 → f₁ p ≤ b₁ ∧ f₂ p ≤ b₂ ∧ f₃ p ≤ b₃ := by
    intro p h
    simp only [hg, max_le_iff, div_le_one e₁, div_le_one e₂, div_le_one e₃] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    exact ⟨by linarith, by linarith, by linarith⟩
  have hgc : ∀ r, r < q → ContinuousOn g (Icc 0 r) := by
    intro r hr
    obtain ⟨c1, c2, c3⟩ := hc r hr
    have A : ContinuousOn (fun p => (f₁ p - a₁) / (b₁ - a₁)) (Icc 0 r) :=
      (c1.sub continuousOn_const).div_const _
    have B : ContinuousOn (fun p => (f₂ p - a₂) / (b₂ - a₂)) (Icc 0 r) :=
      (c2.sub continuousOn_const).div_const _
    have C : ContinuousOn (fun p => (f₃ p - a₃) / (b₃ - a₃)) (Icc 0 r) :=
      (c3.sub continuousOn_const).div_const _
    exact (A.sup B).sup C
  have hb := htc_bootstrap (f := g) (q := q) (a := 0) (b := 1) one_pos hgc
    ((hle0 0).mpr h0) fun p hp0 hpq hp1 => by
      obtain ⟨h1, h2, h3⟩ := hle1 p hp1
      exact (hle0 p).mpr (himp p hp0 hpq h1 h2 h3)
  exact fun p hp0 hpq => (hle0 p).mp (hb p hp0 hpq)

/-! ## G. The lace-expansion input, restated, and the assembly -/

/-- **The lace-expansion input under the three-function bootstrap hypothesis** (nearest-neighbour
bonds; Hara–Slade 1990, Slade's Saint-Flour notes Ch. 5 and 9). There is a real lace coefficient
`Π̂_p(k)` such that, for every `0 ≤ p < p_c` at which the bootstrap hypothesis
`f₁(p) = 2dp ≤ 2`, `f₂(p) = sup_k τ̂_p(k)(1 - D̂(k)) ≤ 8`, `f₃(p) ≤ K` holds,
* the expansion identity `τ̂_p(k) (1 - 2dp D̂(k) (1 + Π̂_p(k))) = 1 + Π̂_p(k)` holds for all `k`;
* the diagrammatic bounds `|Π̂_p(k)| ≤ 1/4` and `|Π̂_p(0) - Π̂_p(k)| ≤ (1/4)(1 - D̂(k))` hold;
* the `f₃` improvement `f₃(p) ≤ K/2` holds.

**Not proved here** (P37-B..E). This replaces `htc_LaceExpansionBounds`, whose only hypothesis
was `f₂ ≤ 8`: the `O(1/d)` smallness of `Π̂` needs `(2dp)^{2r} ∫ D̂^{2r} τ̂^2 = O(d^{-r})`, hence
`2dp ≤ 2`, and `|Π̂(0) - Π̂(k)|` needs the Laplacian bound `f₃ ≤ K`. In the literature the
bounds hold with `1/4` replaced by `O_K(1/d)` and `f₃ ≤ 1 + O_K(1/d)`; so we expect
`lsb_LaceInput d K` for a suitable fixed `K` and all `d ≥ d₀(K)`. That expectation is our
reading of the literature (the normalization of `f₂` here is Hara–Slade's `|k|²`-style one, not
Slade's `Ĉ_{μ_p}` one), not a checked fact. The identity is required only under the bootstrap
hypothesis, where the expansion converges. -/
def lsb_LaceInput (d : ℕ) (K : ℝ) : Prop :=
  ∃ Pi : ℝ → (Fin d → ℝ) → ℝ, ∀ p : ℝ, 0 ≤ p → p < pc d →
    lsb_f1 d p ≤ 2 → htc_bootF d p ≤ 8 → lsb_f3 d p ≤ K →
      (∀ k, (htc_tauHat d p k).re * (1 - 2 * d * p * htc_Dhat k * (1 + Pi p k)) = 1 + Pi p k) ∧
      (∀ k, |Pi p k| ≤ 1 / 4 ∧ |Pi p 0 - Pi p k| ≤ 1 / 4 * (1 - htc_Dhat k)) ∧
      lsb_f3 d p ≤ K / 2

/-- **The three-function bootstrap closes.** Under `lsb_LaceInput d K` (`K > 0`), for every
`0 ≤ p < p_c`: `2dp ≤ 4/3`, `τ̂_p(k)(1 - D̂(k)) ≤ 7` for all `k`, and `f₃(p) ≤ K/2`. -/
theorem lsb_bootstrap_closes (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : lsb_LaceInput d K) :
    ∀ p : ℝ, 0 ≤ p → p < pc d →
      lsb_f1 d p ≤ 4 / 3 ∧ htc_bootF d p ≤ 7 ∧ lsb_f3 d p ≤ K / 2 := by
  obtain ⟨Pi, hPi⟩ := h
  refine lsb_bootstrap3 (b₁ := 2) (b₂ := 8) (b₃ := K) (by norm_num) (by norm_num) (by linarith)
    (fun r hr => ⟨lsb_continuousOn_f1 r, htc_continuousOn_bootF hd hr,
      lsb_continuousOn_f3 hd hr⟩)
    ⟨by norm_num [lsb_f1], (htc_bootF_zero hd).trans (by norm_num),
      by rw [lsb_f3_zero]; linarith⟩ ?_
  intro p hp0 hp h1 h2 h3
  obtain ⟨hid, hb, hf3⟩ := hPi p hp0 hp h1 h2 h3
  have h0 := hb 0
  have hA0 : |(1 + Pi p 0) - 1| ≤ 1 / 4 := by simpa using h0.1
  have hA0pos : 3 / 4 ≤ 1 + Pi p 0 := by have := (abs_le.mp h0.1).1; linarith
  have hμ : 0 ≤ 2 * (d : ℝ) * p := by positivity
  have hμA0 : 2 * (d : ℝ) * p * (1 + Pi p 0) < 1 := by
    have hid0 := hid 0
    rw [htc_tauHat_zero_re, htc_Dhat_zero hd, mul_one] at hid0
    have hchi := tri_chi_pos hd hp0 hp
    by_contra hc
    push Not at hc
    have : tri_chi d p * (1 - 2 * d * p * (1 + Pi p 0)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hchi.le (by linarith)
    linarith
  refine ⟨?_, ?_, hf3⟩
  · -- `2dp (1 + Π̂(0)) < 1` and `1 + Π̂(0) ≥ 3/4`
    unfold lsb_f1
    nlinarith
  · refine ciSup_le fun k => ?_
    have hk := hb k
    have hAk : |(1 + Pi p k) - 1| ≤ 1 / 4 := by simpa using hk.1
    have hdiff : |(1 + Pi p 0) - (1 + Pi p k)| ≤ 1 / 4 * (1 - htc_Dhat k) := by
      simpa using hk.2
    exact htc_improve hμ (by norm_num) le_rfl (htc_Dhat_le_one hd k)
      (htc_neg_one_le_Dhat hd k) hAk hA0 hdiff hμA0 (hid k)

/-- **Restated lace input ⇒ Fourier infrared bound** (constant `7`). -/
theorem lsb_fourierIR_of_laceInput (hd : 0 < d) {K : ℝ} (hK : 0 < K) (h : lsb_LaceInput d K) :
    htc_FourierIRBound d :=
  ⟨7, by norm_num, fun p hp0 hp k => (htc_bootG_le_bootF hd hp0 hp k).trans
    (lsb_bootstrap_closes hd hK h p hp0 hp).2.1⟩

/-- **Restated lace input ⇒ triangle condition**, nearest-neighbour bonds, `d > 6`. -/
theorem lsb_triangleCondition_of_laceInput (hd : 6 < d) {K : ℝ} (hK : 0 < K)
    (h : lsb_LaceInput d K) : tri_TriangleCondition d :=
  htc_triangleCondition_of_fourierIR hd (lsb_fourierIR_of_laceInput (by omega) hK h)

/-- **The P37 target from the lace input.** If the restated lace input holds for all large `d`
(with some `K > 0` for each `d`), then `∃ d₀, ∀ d ≥ d₀, tri_TriangleCondition d`. -/
theorem lsb_eventually_triangleCondition
    (h : ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ K : ℝ, 0 < K ∧ lsb_LaceInput d K) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, tri_TriangleCondition d := by
  obtain ⟨d₀, hd₀⟩ := h
  refine ⟨max d₀ 7, fun d hd => ?_⟩
  obtain ⟨K, hK, hL⟩ := hd₀ d (le_of_max_le_left hd)
  exact lsb_triangleCondition_of_laceInput (by omega) hK hL

end StatMech.Percolation
