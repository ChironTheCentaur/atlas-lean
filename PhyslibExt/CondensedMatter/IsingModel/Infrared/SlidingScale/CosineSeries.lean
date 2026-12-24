/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.CondensedMatter.IsingModel.Infrared.SlidingScale.HankelMoments
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Monotonicity of the cosine series of a summable moment sequence

For a summable `f : ℕ → ℝ` put `cosSum f k = f 0 + 2 ∑_{n ≥ 1} f n cos (n k)`, the Fourier series of
the even extension of `f` to `ℤ`. If `f` has nonnegative Hankel forms `f (i + j)` and
`f (i + j + 1)`, then `f n = ∫ x ^ n dμ` and

`cosSum f k = ∫ (1 - x²) / (1 - 2 x cos k + x²) dμ(x)`,

so (Aizenman–Duminil-Copin, arXiv:1912.07973, Proposition 5.4, parts 1 and 2)

* `cosSum_nonneg`: `cosSum f k ≥ 0`;
* `cosSum_anti`: `cosSum f k` increases with `cos k`;
* `cosSum_mul_mono`: `(1 - cos k) cosSum f k` decreases with `cos k`.

The integral formula is used only for the damped sequence `r ^ n f n`, `r < 1`; then `r → 1`.
-/

@[expose] public section

namespace StatMech.Ising.Infrared.SlidingScale

open Finset MeasureTheory unitInterval Filter Topology

/-- `f 0 + 2 ∑_{n ≥ 1} f n cos (n k)`. -/
noncomputable def cosSum (f : ℕ → ℝ) (k : ℝ) : ℝ :=
  f 0 + 2 * ∑' n : ℕ, f (n + 1) * Real.cos ((n + 1) * k)

/-- The Poisson kernel as a function of `s` and `c = cos k`. -/
noncomputable def poissonC (s c : ℝ) : ℝ := (1 - s ^ 2) / ((1 - s) ^ 2 + 2 * s * (1 - c))

lemma poissonC_den_pos {s c : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hc : c ≤ 1) :
    0 < (1 - s) ^ 2 + 2 * s * (1 - c) :=
  add_pos_of_pos_of_nonneg (pow_pos (by linarith) 2)
    (mul_nonneg (by linarith) (by linarith))

lemma poissonC_nonneg {s c : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hc : c ≤ 1) : 0 ≤ poissonC s c :=
  div_nonneg (by nlinarith) (poissonC_den_pos h0 h1 hc).le

lemma poissonC_mono {s c c' : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hc : c ≤ 1) (h : c' ≤ c) :
    poissonC s c' ≤ poissonC s c :=
  div_le_div_of_nonneg_left (by nlinarith) (poissonC_den_pos h0 h1 hc) (by nlinarith)

lemma poissonC_mul_anti {s c c' : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (hc : c ≤ 1) (h : c' ≤ c) :
    (1 - c) * poissonC s c ≤ (1 - c') * poissonC s c' := by
  have hs : 0 ≤ 1 - s ^ 2 := by nlinarith
  unfold poissonC
  rw [← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff₀ (poissonC_den_pos h0 h1 hc) (poissonC_den_pos h0 h1 (h.trans hc))]
  have : 0 ≤ (1 - s ^ 2) * ((1 - s) ^ 2 * (c - c')) :=
    mul_nonneg hs (mul_nonneg (sq_nonneg _) (by linarith))
  nlinarith

/-- `1 + 2 ∑_{n ≥ 1} s ^ n cos (n k)` is the Poisson kernel. -/
lemma hasSum_poisson {s : ℝ} (h0 : 0 ≤ s) (h1 : s < 1) (k : ℝ) :
    HasSum (fun n : ℕ => s ^ (n + 1) * Real.cos ((n + 1) * k))
      ((poissonC s (Real.cos k) - 1) / 2) := by
  set z : ℂ := s * Complex.exp (k * Complex.I) with hz
  have hn : ‖z‖ < 1 := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h0]
    exact h1
  have h := (hasSum_geometric_of_norm_lt_one hn).mul_left z
  have h2 := Complex.hasSum_re h
  have hterm : ∀ n : ℕ, (z * z ^ n).re = s ^ (n + 1) * Real.cos ((n + 1) * k) := fun n => by
    rw [← pow_succ', hz, mul_pow, ← Complex.exp_nat_mul,
      show ((n + 1 : ℕ) : ℂ) * (k * Complex.I) = (((n + 1) * k : ℝ) : ℂ) * Complex.I by
        push_cast; ring, ← Complex.ofReal_pow, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  simp_rw [hterm] at h2
  convert h2 using 1
  have hre : z.re = s * Real.cos k := by
    rw [hz, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : z.im = s * Real.sin k := by
    rw [hz, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hd := poissonC_den_pos h0 h1 (Real.cos_le_one k)
  have hN : Complex.normSq (1 - z) = (1 - s) ^ 2 + 2 * s * (1 - Real.cos k) := by
    rw [Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
    nlinarith [Real.sin_sq_add_cos_sq k]
  rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hN]
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, hre, him]
  unfold poissonC
  set A := (1 - s) ^ 2 + 2 * s * (1 - Real.cos k) with hA
  rw [show s * Real.cos k * ((1 - s * Real.cos k) / A) -
      s * Real.sin k * (-(0 - s * Real.sin k) / A) =
      (s * Real.cos k * (1 - s * Real.cos k) - s * Real.sin k * (s * Real.sin k)) / A by ring,
    div_sub_one hd.ne', div_div, div_eq_div_iff (by positivity) hd.ne']
  linear_combination (2 * s ^ 2 * A) * Real.sin_sq_add_cos_sq k - A * hA

/-- The integral formula for the damped series. -/
lemma cosSum_damped {f : ℕ → ℝ} {μ : Measure I} [IsFiniteMeasure μ]
    (hμ : ∀ n, f n = ∫ x, (x : ℝ) ^ n ∂μ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (k : ℝ) :
    cosSum (fun n => r ^ n * f n) k = ∫ x : I, poissonC (r * x) (Real.cos k) ∂μ := by
  have hs0 : ∀ x : I, 0 ≤ r * (x : ℝ) := fun x => mul_nonneg h0 x.2.1
  have hsr : ∀ x : I, r * (x : ℝ) ≤ r := fun x => mul_le_of_le_one_right h0 x.2.2
  have hs1 : ∀ x : I, r * (x : ℝ) < 1 := fun x => (hsr x).trans_lt h1
  let F : ℕ → I → ℝ := fun n x => (r * (x : ℝ)) ^ (n + 1) * Real.cos ((n + 1) * k)
  have hFc : ∀ n, Continuous (F n) := fun n => by fun_prop
  have hFi : ∀ n, Integrable (F n) μ := fun n =>
    (hFc n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hFn : ∀ n x, ‖F n x‖ ≤ r ^ (n + 1) := fun n x => by
    rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (hs0 x) _)]
    exact (mul_le_of_le_one_right (pow_nonneg (hs0 x) _) (Real.abs_cos_le_one _)).trans
      (pow_le_pow_left₀ (hs0 x) (hsr x) _)
  have hsum : Summable fun n => ∫ x, ‖F n x‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun x => norm_nonneg _)
      (fun n => ?_) (((summable_geometric_of_lt_one h0 h1).mul_left r).mul_right (μ.real Set.univ))
    calc ∫ x, ‖F n x‖ ∂μ ≤ ∫ _, r ^ (n + 1) ∂μ :=
          integral_mono (hFi n).norm (integrable_const _) (hFn n)
      _ = r * r ^ n * μ.real Set.univ := by rw [integral_const, smul_eq_mul, pow_succ]; ring
  have hH := hasSum_integral_of_summable_integral_norm hFi hsum
  have hval : ∀ x : I, ∑' n, F n x = (poissonC (r * x) (Real.cos k) - 1) / 2 := fun x =>
    (hasSum_poisson (hs0 x) (hs1 x) k).tsum_eq
  simp_rw [hval] at hH
  have hint : ∀ n, ∫ x, F n x ∂μ = r ^ (n + 1) * f (n + 1) * Real.cos ((n + 1) * k) := fun n => by
    simp only [F, mul_pow]
    rw [integral_mul_const, integral_const_mul, hμ]
  simp_rw [hint] at hH
  have hPc : Continuous fun x : I => poissonC (r * x) (Real.cos k) := by
    unfold poissonC
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    exact (poissonC_den_pos (hs0 x) (hs1 x) (Real.cos_le_one k)).ne'
  have hPi : Integrable (fun x : I => poissonC (r * x) (Real.cos k)) μ :=
    hPc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold cosSum
  rw [hH.tsum_eq, integral_div, integral_sub hPi (integrable_const _)]
  change r ^ 0 * f 0 + _ = _
  rw [hμ 0]
  simp only [pow_zero]
  ring

/-- Removing the damping. -/
lemma tendsto_cosSum_damped {f : ℕ → ℝ} (hf : Summable f) (k : ℝ) :
    Tendsto (fun r : ℝ => cosSum (fun n => r ^ n * f n) k) (𝓝[<] 1) (𝓝 (cosSum f k)) := by
  have hpow : ∀ n : ℕ, Tendsto (fun r : ℝ => r ^ n) (𝓝[<] 1) (𝓝 1) := fun n => by
    have : Tendsto (fun r : ℝ => r ^ n) (𝓝 1) (𝓝 (1 ^ n)) := (continuous_pow n).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  unfold cosSum
  refine Tendsto.add (by simp) (Tendsto.const_mul 2 ?_)
  refine tendsto_tsum_of_dominated_convergence (bound := fun n => |f (n + 1)|)
    ((summable_nat_add_iff 1).mpr hf.abs) (fun n => ?_) ?_
  · simpa using ((hpow (n + 1)).mul_const (f (n + 1))).mul_const (Real.cos ((n + 1) * k))
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr n
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg hr.1.le]
    have h1 : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
    have h2 := Real.abs_cos_le_one ((n + 1) * k)
    calc r ^ (n + 1) * ‖f (n + 1)‖ * ‖Real.cos ((n + 1) * k)‖ ≤ 1 * ‖f (n + 1)‖ * 1 := by
          gcongr; exact h2
      _ = |f (n + 1)| := by rw [one_mul, mul_one, Real.norm_eq_abs]

section

variable {f : ℕ → ℝ} (hf : Summable f) (h0 : HankelNonneg f)
  (h1 : HankelNonneg fun n => f (n + 1))
include hf h0 h1

/-- A pointwise comparison of Poisson kernels gives a comparison of cosine series. -/
lemma cosSum_le_of_poisson {a b k k' : ℝ}
    (h : ∀ s, 0 ≤ s → s < 1 → a * poissonC s (Real.cos k) ≤ b * poissonC s (Real.cos k')) :
    a * cosSum f k ≤ b * cosSum f k' := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, |f n| ≤ C := by
    refine ⟨∑' n, |f n|, fun n => ?_⟩
    exact hf.abs.le_tsum n fun _ _ => abs_nonneg _
  obtain ⟨μ, hfin, hμ⟩ := exists_measure_of_hankel hC h0 h1
  refine le_of_tendsto_of_tendsto ((tendsto_cosSum_damped hf k).const_mul a)
    ((tendsto_cosSum_damped hf k').const_mul b) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  rw [cosSum_damped hμ hr.1.le hr.2, cosSum_damped hμ hr.1.le hr.2, ← integral_const_mul,
    ← integral_const_mul]
  have hs0 : ∀ x : I, 0 ≤ r * (x : ℝ) := fun x => mul_nonneg hr.1.le x.2.1
  have hs1 : ∀ x : I, r * (x : ℝ) < 1 := fun x =>
    (mul_le_of_le_one_right hr.1.le x.2.2).trans_lt hr.2
  have hPi : ∀ (c k : ℝ), Integrable (fun x : I => c * poissonC (r * x) (Real.cos k)) μ :=
    fun c k => by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      unfold poissonC
      refine continuous_const.mul (Continuous.div (by fun_prop) (by fun_prop) fun x => ?_)
      exact (poissonC_den_pos (hs0 x) (hs1 x) (Real.cos_le_one k)).ne'
  exact integral_mono (hPi _ _) (hPi _ _) fun x => h _ (hs0 x) (hs1 x)

theorem cosSum_nonneg (k : ℝ) : 0 ≤ cosSum f k := by
  have := cosSum_le_of_poisson hf h0 h1 (a := 0) (b := 1) (k := k) (k' := k) fun s hs hs1 => by
    rw [zero_mul, one_mul]; exact poissonC_nonneg hs hs1 (Real.cos_le_one k)
  simpa using this

/-- **Monotonicity in the momentum.** -/
theorem cosSum_anti {k k' : ℝ} (h : Real.cos k' ≤ Real.cos k) : cosSum f k' ≤ cosSum f k := by
  have := cosSum_le_of_poisson hf h0 h1 (a := 1) (b := 1) (k := k') (k' := k) fun s hs hs1 => by
    rw [one_mul, one_mul]; exact poissonC_mono hs hs1 (Real.cos_le_one k) h
  simpa using this

/-- **Monotonicity of the momentum energy times the series.** -/
theorem cosSum_mul_mono {k k' : ℝ} (h : Real.cos k' ≤ Real.cos k) :
    (1 - Real.cos k) * cosSum f k ≤ (1 - Real.cos k') * cosSum f k' :=
  cosSum_le_of_poisson hf h0 h1 fun _ hs hs1 => poissonC_mul_anti hs hs1 (Real.cos_le_one k) h

end

end StatMech.Ising.Infrared.SlidingScale
