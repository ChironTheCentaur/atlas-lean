/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.Series
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The Mellin transform of `G(y) = ∫₀^∞ e^{-t} t^m F(y t) dt`

If `x ↦ x^{s-1} F(x)` is integrable on `(0, ∞)` and `Re s < m + 1`, then by Fubini–Tonelli and the
substitution `x = y t`,

`∫₀^∞ y^{s-1} G(y) dy = Γ(m + 1 - s) ∫₀^∞ x^{s-1} F(x) dx`   (`integral_cpow_mul_Gfun`).

`F` is continuous on `(0, ∞)` (`continuousOn_of_hasSum`), being the sum of a power series with
bounded coefficients `φ(k)/k!`; this gives the joint measurability needed for Fubini.
-/

open Complex Set Real MeasureTheory Filter
open scoped Topology

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

variable {φ : ℂ → ℂ} {F : ℝ → ℂ} {m : ℕ}

/-- `F(x) = ∑ φ(k) (-x)^k / k!` with bounded `φ(k)` is continuous on `x > 0`. -/
theorem continuousOn_of_hasSum
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    {Cφ : ℝ} (hφ : ∀ k : ℕ, ‖φ k‖ ≤ Cφ) : ContinuousOn F (Ioi 0) := by
  set Fs : ℝ → ℂ := fun x => ∑' k : ℕ, φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)
  have hloc : ∀ R : ℝ, ContinuousOn Fs (Ioo (-R) R) := by
    intro R
    refine continuousOn_tsum (u := fun k => Cφ * (|R| ^ k / k.factorial))
      (fun k => (by fun_prop : Continuous fun x : ℝ =>
        φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)).continuousOn)
      ((Real.summable_pow_div_factorial |R|).mul_left Cφ) (fun k x hx => ?_)
    have hxR : |x| ≤ |R| := by
      rw [mem_Ioo] at hx
      rw [abs_le]; constructor <;> linarith [le_abs_self R, neg_abs_le R]
    rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs]
    rw [mul_div_assoc]
    gcongr
    · exact (norm_nonneg _).trans (hφ k)
    · exact hφ k
  have hc : Continuous Fs := by
    rw [continuous_iff_continuousAt]
    intro x
    exact (hloc (|x| + 1)).continuousAt (Ioo_mem_nhds (by linarith [neg_abs_le x])
      (by linarith [le_abs_self x]))
  exact hc.continuousOn.congr fun x hx => (hF x hx).tsum_eq.symm

lemma cpow_ne_zero_of_pos {t : ℝ} (ht : 0 < t) (w : ℂ) : (t : ℂ) ^ w ≠ 0 := by
  rw [Ne, Complex.cpow_eq_zero_iff]
  exact fun h => ht.ne' (by exact_mod_cast h.1)

/-- `y^w = (t^w)⁻¹ (t y)^w` for `t > 0`, `y ≥ 0`. -/
lemma cpow_eq_inv_mul {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (w : ℂ) :
    (y : ℂ) ^ w = ((t : ℂ) ^ w)⁻¹ * ((t * y : ℝ) : ℂ) ^ w := by
  rw [Complex.ofReal_mul, mul_cpow_ofReal_nonneg ht.le hy, ← mul_assoc,
    inv_mul_cancel₀ (cpow_ne_zero_of_pos ht w), one_mul]

/-- `t^m (t^{s-1})⁻¹ t⁻¹ = t^{(m + 1 - s) - 1}` for `t > 0`. -/
lemma cpow_shift {t : ℝ} (ht : 0 < t) (s : ℂ) (m : ℕ) :
    ((t ^ m : ℝ) : ℂ) * ((t : ℂ) ^ (s - 1))⁻¹ * ((t : ℂ))⁻¹ = (t : ℂ) ^ ((m : ℂ) + 1 - s - 1) := by
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [show (m : ℂ) + 1 - s - 1 = (m : ℂ) - (s - 1) - 1 by ring,
    Complex.cpow_sub ((m : ℂ) - (s - 1)) 1 ht', Complex.cpow_sub (m : ℂ) (s - 1) ht',
    Complex.cpow_natCast, Complex.cpow_one]
  push_cast
  field_simp

/-- **Mellin transform of `G`** (R5a). -/
theorem integral_cpow_mul_Gfun (hFc : ContinuousOn F (Ioi 0)) {s : ℂ}
    (hsm : s.re < m + 1)
    (hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) * F x) (Ioi 0)) :
    ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Gfun F m y =
      Complex.Gamma ((m : ℂ) + 1 - s) * ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * F x := by
  set μ := volume.restrict (Ioi (0 : ℝ))
  set w := s - 1
  set g : ℝ → ℂ := fun x => (x : ℂ) ^ w * F x
  set M := ∫ x in Ioi (0 : ℝ), g x
  set N := ∫ x in Ioi (0 : ℝ), ‖g x‖
  set c : ℝ → ℂ := fun t => ((Real.exp (-t) * t ^ m : ℝ) : ℂ) * ((t : ℂ) ^ w)⁻¹
  set f : ℝ → ℝ → ℂ := fun y t => (y : ℂ) ^ w * (((Real.exp (-t) * t ^ m : ℝ) : ℂ) * F (y * t))
  have hfe : ∀ y t : ℝ, 0 < t → 0 ≤ y → f y t = c t * g (t * y) := by
    intro y t ht hy
    simp only [f, c, g]
    rw [cpow_eq_inv_mul ht hy w, mul_comm y t]
    ring
  have hgi : Integrable g μ := hint
  -- integrability on the product
  have hmeas : AEStronglyMeasurable (Function.uncurry f) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioi)
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    have h1 : 0 < p.1 := h1
    have h2 : 0 < p.2 := h2
    refine ContinuousAt.continuousWithinAt ?_ |>.mul ?_
    · exact ContinuousAt.cpow (by fun_prop) continuousAt_const
        (by simpa using Complex.ofReal_mem_slitPlane.mpr h1)
    · refine ContinuousWithinAt.mul (by fun_prop) ?_
      exact (hFc.comp (continuous_fst.mul continuous_snd).continuousOn
        (show MapsTo (fun q : ℝ × ℝ => q.1 * q.2) (Ioi 0 ×ˢ Ioi 0) (Ioi 0) from
          fun q hq => mul_pos hq.1 hq.2) p ⟨h1, h2⟩)
  have hnorm : ∀ t : ℝ, 0 < t → ∫ y, ‖f y t‖ ∂μ = ‖c t‖ * (t⁻¹ * N) := by
    intro t ht
    have h1 : ∫ y, ‖f y t‖ ∂μ = ∫ y in Ioi (0 : ℝ), ‖c t‖ * ‖g (t * y)‖ := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      rw [hfe y t ht (le_of_lt hy), norm_mul]
    rw [h1, integral_const_mul, integral_comp_mul_left_Ioi (fun x => ‖g x‖) 0 ht, mul_zero,
      smul_eq_mul]
  have hfi : Integrable (Function.uncurry f) (μ.prod μ) := by
    rw [integrable_prod_iff' hmeas]
    constructor
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht : 0 < t := ht
      have hgt : IntegrableOn (fun y => g (t * y)) (Ioi 0) := by
        rw [integrableOn_Ioi_comp_mul_left_iff g 0 ht, mul_zero]; exact hint
      refine IntegrableOn.congr_fun (Integrable.const_mul hgt (c t)) (fun y hy => ?_)
        measurableSet_Ioi
      simp only [Function.uncurry_apply_pair]
      rw [hfe y t ht (le_of_lt hy)]
    · have hΓ := Real.GammaIntegral_convergent (s := (m : ℝ) + 1 - s.re) (by linarith)
      have hΓ' : Integrable (fun t : ℝ => N * (Real.exp (-t) * t ^ ((m : ℝ) + 1 - s.re - 1))) μ :=
        hΓ.const_mul N
      refine hΓ'.congr ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall
        fun t ht => ?_))
      have ht : 0 < t := ht
      simp only [Function.uncurry_apply_pair]
      rw [hnorm t ht]
      simp only [c, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        norm_cpow_eq_rpow_re_of_pos ht, w, sub_re, one_re, Real.abs_exp, abs_pow,
        abs_of_pos ht]
      rw [show (m : ℝ) + 1 - s.re - 1 = (m : ℝ) - (s.re - 1) - 1 by ring,
        Real.rpow_sub ht, Real.rpow_sub ht, Real.rpow_natCast, Real.rpow_one]
      field_simp
  -- the computation
  have hL : ∫ y in Ioi (0 : ℝ), (y : ℂ) ^ (s - 1) * Gfun F m y = ∫ y, ∫ t, f y t ∂μ ∂μ := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
    unfold Gfun
    rw [← integral_const_mul]
  rw [hL, integral_integral_swap hfi]
  have hin : ∀ t : ℝ, 0 < t → ∫ y, f y t ∂μ = c t * (t⁻¹ * M) := by
    intro t ht
    have h1 : ∫ y, f y t ∂μ = ∫ y in Ioi (0 : ℝ), c t * g (t * y) :=
      setIntegral_congr_fun measurableSet_Ioi fun y hy => hfe y t ht (le_of_lt hy)
    rw [h1, integral_const_mul, integral_comp_mul_left_Ioi g 0 ht, mul_zero, Complex.real_smul,
      Complex.ofReal_inv]
  have hout : ∫ t, ∫ y, f y t ∂μ ∂μ =
      ∫ t in Ioi (0 : ℝ), M * (((Real.exp (-t)) : ℝ) * (t : ℂ) ^ ((m : ℂ) + 1 - s - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht : 0 < t := ht
    rw [hin t ht, ← cpow_shift ht s m]
    simp only [c, w]
    push_cast
    ring
  rw [hout, integral_const_mul, Complex.Gamma_eq_integral (by simp; linarith), mul_comm]
  rfl

end MetaMathlibExt.RamanujanMaster
