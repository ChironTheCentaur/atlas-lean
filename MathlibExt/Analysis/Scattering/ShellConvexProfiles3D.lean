/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Radial profiles for the convex extension (NOTE_CONVEX_EXTENSION §2, fixes 22:30Z)

All profiles are functions of `s = ‖z‖²`.

* `ramp p q`: smooth, `0` on `s ≤ p`, `1` on `q ≤ s`, values in `[0, 1]`.
* `pumpRate s0 sA sB s3 = ramp s0 sA · (1 - ramp sB s3)`: `0` off `(s0, s3)`, `1` on `[sA, sB]`.
* `pumpInt = ∫₀ˢ pumpRate`: smooth, monotone, `0` on `[0, s0]`, constant on `[s3, ∞)`.
* `tail ℓ L s = 1 - smoothTransition ((log (1 + s) - ℓ) / L)`: `1` while `log (1+s) < ℓ`, `0` once
  `log (1 + s) ≥ ℓ + L`, and `|tail'(s)| ≤ B / (L (1 + s))` (the Herglotz bound, `B` a bound
  of `smoothTransition'`).

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.ShellConvexProfiles3D

open Set Filter Topology Real
open scoped ContDiff

/-! ## Ramps -/

/-- `0` on `s ≤ p`, `1` on `q ≤ s`. -/
def ramp (p q s : ℝ) : ℝ := smoothTransition ((s - p) / (q - p))

lemma contDiff_ramp (p q : ℝ) {n : ℕ∞} : ContDiff ℝ n (ramp p q) :=
  smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

lemma ramp_of_le {p q s : ℝ} (hpq : p < q) (h : s ≤ p) : ramp p q s = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

lemma ramp_of_ge {p q s : ℝ} (hpq : p < q) (h : q ≤ s) : ramp p q s = 1 :=
  smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hpq)).2 (by linarith))

lemma ramp_nonneg (p q s : ℝ) : 0 ≤ ramp p q s := smoothTransition.nonneg _
lemma ramp_le_one (p q s : ℝ) : ramp p q s ≤ 1 := smoothTransition.le_one _

/-- A bound for the derivative of `smoothTransition`. -/
theorem exists_bound_deriv_smoothTransition :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv smoothTransition x| ≤ B := by
  have hc : Continuous (deriv smoothTransition) :=
    (smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x => ?_⟩
  by_cases h0 : x < 0
  · have hev : smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h0] with y hy
      exact smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]; simp
  by_cases h1 : 1 < x
  · have hev : smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with y hy
      exact smoothTransition.one_of_one_le (le_of_lt hy)
    rw [hev.deriv_eq, deriv_const]; simp
  push_neg at h0 h1
  have := hB x ⟨h0, h1⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-! ## The pump -/

/-- The pump rate: `0` off `(s0, s3)`, `1` on `[sA, sB]`. -/
def pumpRate (s0 sA sB s3 s : ℝ) : ℝ := ramp s0 sA s * (1 - ramp sB s3 s)

lemma contDiff_pumpRate (s0 sA sB s3 : ℝ) {n : ℕ∞} : ContDiff ℝ n (pumpRate s0 sA sB s3) :=
  (contDiff_ramp s0 sA).mul (contDiff_const.sub (contDiff_ramp sB s3))

lemma pumpRate_nonneg (s0 sA sB s3 s : ℝ) : 0 ≤ pumpRate s0 sA sB s3 s :=
  mul_nonneg (ramp_nonneg _ _ _) (sub_nonneg.2 (ramp_le_one _ _ _))

lemma pumpRate_of_le {s0 sA sB s3 s : ℝ} (h0 : s0 < sA) (h : s ≤ s0) :
    pumpRate s0 sA sB s3 s = 0 := by
  simp [pumpRate, ramp_of_le h0 h]

lemma pumpRate_of_ge {s0 sA sB s3 s : ℝ} (h3 : sB < s3) (h : s3 ≤ s) :
    pumpRate s0 sA sB s3 s = 0 := by
  simp [pumpRate, ramp_of_ge h3 h]

lemma pumpRate_eq_one {s0 sA sB s3 s : ℝ} (h0 : s0 < sA) (h3 : sB < s3) (hA : sA ≤ s)
    (hB : s ≤ sB) : pumpRate s0 sA sB s3 s = 1 := by
  simp [pumpRate, ramp_of_ge h0 hA, ramp_of_le h3 hB]

/-- The integrated pump `∫₀ˢ pumpRate`. -/
def pumpInt (s0 sA sB s3 s : ℝ) : ℝ := ∫ t in (0 : ℝ)..s, pumpRate s0 sA sB s3 t

lemma hasDerivAt_pumpInt (s0 sA sB s3 s : ℝ) :
    HasDerivAt (pumpInt s0 sA sB s3) (pumpRate s0 sA sB s3 s) s :=
  ((contDiff_pumpRate (n := 0) s0 sA sB s3).continuous.integral_hasStrictDerivAt 0 s).hasDerivAt

lemma deriv_pumpInt (s0 sA sB s3 : ℝ) : deriv (pumpInt s0 sA sB s3) = pumpRate s0 sA sB s3 :=
  funext fun s => (hasDerivAt_pumpInt s0 sA sB s3 s).deriv

lemma contDiff_pumpInt (s0 sA sB s3 : ℝ) : ContDiff ℝ ∞ (pumpInt s0 sA sB s3) :=
  contDiff_infty_iff_deriv.2 ⟨fun s => (hasDerivAt_pumpInt s0 sA sB s3 s).differentiableAt,
    by rw [deriv_pumpInt]; exact contDiff_pumpRate s0 sA sB s3⟩

lemma monotone_pumpInt (s0 sA sB s3 : ℝ) : Monotone (pumpInt s0 sA sB s3) :=
  monotone_of_deriv_nonneg (fun s => (hasDerivAt_pumpInt s0 sA sB s3 s).differentiableAt)
    fun s => by rw [deriv_pumpInt]; exact pumpRate_nonneg _ _ _ _ _

lemma pumpInt_zero (s0 sA sB s3 : ℝ) : pumpInt s0 sA sB s3 0 = 0 := by simp [pumpInt]

lemma pumpInt_nonneg (s0 sA sB s3 : ℝ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ pumpInt s0 sA sB s3 s := by
  have := monotone_pumpInt s0 sA sB s3 hs
  rwa [pumpInt_zero] at this

lemma pumpInt_of_le {s0 sA sB s3 s : ℝ} (h0 : s0 < sA) (hs : 0 ≤ s)
    (h : s ≤ s0) : pumpInt s0 sA sB s3 s = 0 := by
  rw [pumpInt]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
  · simp
  rw [uIcc_of_le hs] at ht
  exact pumpRate_of_le h0 (ht.2.trans h)

lemma pumpInt_le {s0 sA sB s3 : ℝ} (h3 : sB < s3) (s : ℝ) :
    pumpInt s0 sA sB s3 s ≤ pumpInt s0 sA sB s3 s3 := by
  rcases le_total s s3 with h | h
  · exact monotone_pumpInt _ _ _ _ h
  · have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (μ := MeasureTheory.volume) (a := 0) (b := s3) (c := s)
      ((contDiff_pumpRate (n := 0) s0 sA sB s3).continuous.intervalIntegrable _ _)
      ((contDiff_pumpRate (n := 0) s0 sA sB s3).continuous.intervalIntegrable _ _)
    have hz : ∫ t in s3..s, pumpRate s0 sA sB s3 t = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun t ht => ?_]
      · simp
      rw [uIcc_of_le h] at ht
      exact pumpRate_of_ge h3 ht.1
    simp only [pumpInt]
    rw [← hsplit, hz, add_zero]

/-! ## The Herglotz tail -/

/-- `1` while `log (1 + s) ≤ ℓ`, `0` once `log (1 + s) ≥ ℓ + L`. -/
def tail (ℓ L s : ℝ) : ℝ := 1 - smoothTransition ((Real.log (1 + s) - ℓ) / L)

lemma contDiffAt_tail {ℓ L s : ℝ} (hs : -1 < s) {n : ℕ∞} : ContDiffAt ℝ n (tail ℓ L) s := by
  have hlog : ContDiffAt ℝ n (fun s : ℝ => Real.log (1 + s)) s :=
    (Real.contDiffAt_log.2 (by linarith)).comp s (contDiffAt_const.add contDiffAt_id)
  exact contDiffAt_const.sub (smoothTransition.contDiffAt.comp s ((hlog.sub contDiffAt_const).div_const _))

lemma tail_nonneg (ℓ L s : ℝ) : 0 ≤ tail ℓ L s := sub_nonneg.2 (smoothTransition.le_one _)
lemma tail_le_one (ℓ L s : ℝ) : tail ℓ L s ≤ 1 := sub_le_self _ (smoothTransition.nonneg _)

lemma tail_of_log_le {ℓ L s : ℝ} (hL : 0 < L) (h : Real.log (1 + s) ≤ ℓ) : tail ℓ L s = 1 := by
  have h' : (Real.log (1 + s) - ℓ) / L ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  simp [tail, smoothTransition.zero_of_nonpos h']

lemma tail_of_ge_log {ℓ L s : ℝ} (hL : 0 < L) (h : ℓ + L ≤ Real.log (1 + s)) : tail ℓ L s = 0 := by
  have h' : 1 ≤ (Real.log (1 + s) - ℓ) / L := (one_le_div hL).2 (by linarith)
  simp [tail, smoothTransition.one_of_one_le h']

/-- The tail is locally `1` where `log (1 + s) < ℓ`; so its derivative vanishes there. -/
lemma deriv_tail_of_log_lt {ℓ L s : ℝ} (hL : 0 < L) (hs : -1 < s) (h : Real.log (1 + s) < ℓ) :
    deriv (tail ℓ L) s = 0 := by
  have hcont : ContinuousAt (fun s : ℝ => Real.log (1 + s)) s :=
    (Real.continuousAt_log (by linarith)).comp (continuousAt_const.add continuousAt_id)
  have hev : tail ℓ L =ᶠ[𝓝 s] fun _ => 1 := by
    filter_upwards [hcont.eventually (Iio_mem_nhds h)] with y hy
    exact tail_of_log_le hL (le_of_lt hy)
  rw [hev.deriv_eq, deriv_const]

/-- **The Herglotz bound** `|tail'(s)| ≤ B / (L (1 + s))`. -/
lemma abs_deriv_tail_le {ℓ L s B : ℝ} (hL : 0 < L) (hs : -1 < s)
    (hB : ∀ x, |deriv smoothTransition x| ≤ B) :
    |deriv (tail ℓ L) s| ≤ B / (L * (1 + s)) := by
  have h1 : 0 < 1 + s := by linarith
  have hlog : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + s)) s := by
    have := ((hasDerivAt_id s).const_add 1).log h1.ne'
    simpa using this
  have hin : HasDerivAt (fun s : ℝ => (Real.log (1 + s) - ℓ) / L) (1 / (1 + s) / L) s :=
    (hlog.sub_const ℓ).div_const L
  have hst : HasDerivAt smoothTransition (deriv smoothTransition ((Real.log (1 + s) - ℓ) / L))
      ((Real.log (1 + s) - ℓ) / L) :=
    (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _ |>.hasDerivAt
  have htail : HasDerivAt (tail ℓ L)
      (-(deriv smoothTransition ((Real.log (1 + s) - ℓ) / L) * (1 / (1 + s) / L))) s := by
    have := (hst.comp s hin).const_sub 1
    convert this using 1
    funext x; rfl
  rw [htail.deriv, abs_neg, abs_mul]
  have hpos : 0 < 1 / (1 + s) / L := by positivity
  rw [abs_of_pos hpos]
  calc |deriv smoothTransition ((Real.log (1 + s) - ℓ) / L)| * (1 / (1 + s) / L)
      ≤ B * (1 / (1 + s) / L) := mul_le_mul_of_nonneg_right (hB _) hpos.le
    _ = B / (L * (1 + s)) := by field_simp

end MathlibExt.Analysis.Scattering.ShellConvexProfiles3D
