/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.SpecialFunctions.RamanujanMaster.Residues
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The smoothed function `G(y) = ∫₀^∞ e^{-t} t^m F(y t) dt` and its power series

If `F(x) = ∑ φ(k) (-x)^k / k!` for `x > 0` with `‖φ(k)‖ ≤ C`, then for `0 < y < 1` we may
integrate term by term (`hasSum_integral_of_summable_integral_norm`; the norms sum to
`C ∑ (m + k)!/k! y^k < ∞`):

`G(y) = ∑_k (-1)^k (m + k)!/k! φ(k) y^k`,

which is the residue series of `RamanujanMaster.Residues` at `u = log y`. Hence
(`Hyp.lineInt_log_eq_Gfun`) `lineInt φ m c (log y) = 2π G(y)` for `0 < y < 1`.
-/

open Complex Set Real MeasureTheory Filter Finset
open scoped Topology

@[expose] public section

noncomputable section

namespace MetaMathlibExt.RamanujanMaster

/-- `G(y) = ∫₀^∞ e^{-t} t^m F(y t) dt`. -/
def Gfun (F : ℝ → ℂ) (m : ℕ) (y : ℝ) : ℂ :=
  ∫ t in Ioi (0 : ℝ), ((Real.exp (-t) * t ^ m : ℝ) : ℂ) * F (y * t)

lemma integrableOn_exp_neg_mul_pow (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma integral_exp_neg_mul_pow (n : ℕ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n = n.factorial := by
  rw [← Real.Gamma_nat_eq_factorial, Real.Gamma_eq_integral (by positivity)]
  refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
  simp only [add_sub_cancel_right, Real.rpow_natCast]

lemma factorial_add_div_le (m k : ℕ) :
    ((m + k).factorial : ℝ) / k.factorial = m.factorial * ((k + m).choose m : ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial (n := k + m) (k := m) (by omega)
  rw [show k + m - m = k by omega, add_comm k m] at h
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
  rw [div_eq_iff hk, ← h, add_comm m k]
  push_cast
  ring

variable {φ : ℂ → ℂ} {F : ℝ → ℂ} {m : ℕ}

/-- **Term-by-term integration** (R3): for `0 < y < 1`,
`G(y) = ∑_k (-1)^k (m + k)!/k! φ(k) e^{k log y}`. -/
theorem hasSum_Gfun
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    {Cφ : ℝ} (hφ : ∀ k : ℕ, ‖φ k‖ ≤ Cφ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasSum (fun k => term φ m (Real.log y) k) (Gfun F m y) := by
  set f : ℕ → ℝ → ℂ := fun k t =>
    (φ k * (-(y : ℂ)) ^ k / k.factorial) * ((Real.exp (-t) * t ^ (m + k) : ℝ) : ℂ)
  have hint : ∀ k, Integrable (f k) (volume.restrict (Ioi 0)) := fun k =>
    ((integrableOn_exp_neg_mul_pow (m + k)).ofReal).const_mul _
  have hval : ∀ k, ∫ t in Ioi (0 : ℝ), f k t = term φ m (Real.log y) k := by
    intro k
    simp only [f]
    rw [integral_const_mul, integral_complex_ofReal, integral_exp_neg_mul_pow]
    have he : Complex.exp (k * (Real.log y : ℂ)) = (y : ℂ) ^ k := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Real.exp_nat_mul,
        Real.exp_log hy0]
      push_cast; rfl
    unfold term
    rw [he, neg_pow]
    have hf : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    field_simp
    push_cast
    ring
  have hnorm : ∀ k, ∫ t in Ioi (0 : ℝ), ‖f k t‖ =
      ‖φ k‖ * y ^ k / k.factorial * (m + k).factorial := by
    intro k
    rw [← integral_exp_neg_mul_pow (m + k), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [f, norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast,
      Real.norm_eq_abs, abs_of_pos hy0]
    rw [abs_of_pos (mem_Ioi.mp ht), abs_of_pos (Real.exp_pos _)]
  have hsum : Summable fun k => ∫ t in Ioi (0 : ℝ), ‖f k t‖ := by
    rw [funext hnorm]
    have hg := (summable_choose_mul_geometric_of_norm_lt_one (R := ℝ) m (r := y)
      (by rw [Real.norm_eq_abs, abs_of_pos hy0]; exact hy1)).mul_left (Cφ * m.factorial)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) hg
    have h1 : ‖φ k‖ * y ^ k / k.factorial * (m + k).factorial =
        ‖φ k‖ * (((m + k).factorial : ℝ) / k.factorial) * y ^ k := by ring
    rw [h1, factorial_add_div_le]
    have hy : 0 ≤ y ^ k := by positivity
    have hc : (0 : ℝ) ≤ m.factorial * ((k + m).choose m : ℝ) := by positivity
    calc ‖φ k‖ * (m.factorial * ((k + m).choose m : ℝ)) * y ^ k
        ≤ Cφ * (m.factorial * ((k + m).choose m : ℝ)) * y ^ k := by gcongr; exact hφ k
      _ = _ := by ring
  have hpt : ∀ t ∈ Ioi (0 : ℝ), ∑' k, f k t = ((Real.exp (-t) * t ^ m : ℝ) : ℂ) * F (y * t) := by
    intro t ht
    have h := (hF (y * t) (mul_pos hy0 ht)).mul_left ((Real.exp (-t) * t ^ m : ℝ) : ℂ)
    refine (HasSum.tsum_eq ?_)
    convert h using 1
    funext k
    simp only [f]
    push_cast
    ring
  have h := hasSum_integral_of_summable_integral_norm hint hsum
  rw [setIntegral_congr_fun measurableSet_Ioi hpt] at h
  simp only [hval] at h
  unfold Gfun
  exact h

/-- **R2 + R3**: for `0 < y < 1`, `lineInt φ m c (log y) = 2π G(y)`. -/
theorem Hyp.lineInt_log_eq_Gfun {b C P : ℝ} (H : Hyp φ b C P) (hm : b ≤ m)
    (hF : ∀ x : ℝ, 0 < x →
      HasSum (fun k : ℕ => φ (k : ℂ) * (-(x : ℂ)) ^ k / (k.factorial : ℂ)) (F x))
    {c : ℝ} (hc : 0 < c) (hcb : c < b) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    lineInt φ m c (Real.log y) = 2 * π * Gfun F m y := by
  have hφ : ∀ k : ℕ, ‖φ k‖ ≤ C := fun k => by
    have := H.hbound k (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      simp; linarith [H.hb])
    simpa using this
  have h1 := ((hasSum_Gfun (m := m) hF hφ hy0 hy1).tendsto_sum_nat).const_mul (2 * (π : ℂ))
  have h2 := H.tendsto_lineInt_residues hm (Real.log_neg hy0 hy1) hc hcb
  exact tendsto_nhds_unique h2 h1

end MetaMathlibExt.RamanujanMaster
