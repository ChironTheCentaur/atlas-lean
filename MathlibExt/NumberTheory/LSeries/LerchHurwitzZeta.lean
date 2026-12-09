/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-! # Lerch's formulas for the Hurwitz zeta function

For every real `a > 0` the Hurwitz zeta function `ζ(s, a) = ∑_{n ≥ 0} (n + a)^{-s}` has value
`1/2 - a` and derivative `log Γ(a) - log(2π)/2` at `s = 0` (Lerch; DLMF 25.11.13, 25.11.18).

## Route

Take `0 < a ≤ 1` first. On `re s > 1` the series give
`ζ(s, a) = ζ(s) + (1 - a) s ζ(s + 1) + R(s)`, where
`R(s) = ∑_n [(n + a)^{-s} - (n + 1)^{-s} - (1 - a) s (n + 1)^{-s-1}]` is a second-order Taylor
remainder of `x ↦ x^{-s}` at `n + 1`, so its terms are `O((n + a)^{-3/2})` locally uniformly on
`re s > -1/2` (`norm_term_le`) and `R` is holomorphic there. Writing `s ζ(s + 1)` as Mathlib's
entire `riemannZeta₁ (s + 1)`, the right side is holomorphic on the convex set
`{-1/2 < re s, re s - 1 < im s}` (which avoids `1`), so the identity theorem extends the equation
to a neighbourhood of `0`. There `ζ(0) = -1/2`, `ζ'(0) = -log(2π)/2` and `riemannZeta₁' 1 = γ`
(Mathlib), and `R'(0) = ∑_n [log(n + 1) - log(n + a) - (1 - a)/(n + 1)]`. The partial sums of that
series differ from the Bohr–Mollerup sequence `logGammaSeq a N` by
`-(1 - a)(H_N - log N) + log((N + a)/N)`, so it sums to `log Γ(a) - (1 - a)γ` by Mathlib's
`Real.BohrMollerup.tendsto_log_gamma` and `Real.tendsto_harmonic_sub_log`. For general `a > 0`,
`a = b + k` with `0 < b ≤ 1`, and `log Γ(b + k) = log Γ(b) + ∑_{j<k} log(b + j)`.

The derivative of `R` is taken termwise (`hasSum_deriv_of_summable_norm`), which also gives the
summability of the logarithmic series for free.
-/

namespace MetaMathlibExt

@[expose] public section

open Complex HurwitzZeta Filter Topology Set

local notation "γ" => Real.eulerMascheroniConstant

namespace LerchHurwitz

/-- Derivative of `y ↦ (y : ℂ) ^ c` at a positive real point. -/
lemma hasDerivAt_ofReal_cpow' {x : ℝ} (hx : 0 < x) (c : ℂ) :
    HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ c) (c * (x : ℂ) ^ (c - 1)) x :=
  (hasStrictDerivAt_cpow_const (ofReal_mem_slitPlane.2 hx)).hasDerivAt.comp_ofReal

/-- A uniform bound for `y ^ (-σ - 2)` on `[n + a, ∞)`. -/
lemma rpow_le_aux {a y σ M : ℝ} (ha : 0 < a) (n : ℕ) (hy : (n : ℝ) + a ≤ y)
    (hσ : -1 / 2 < σ) (hσM : σ ≤ M) :
    y ^ (-σ - 2) ≤ max 1 (a ^ (-(M + 1 / 2))) * ((n : ℝ) + a) ^ (-(3 / 2 : ℝ)) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hna : 0 < (n : ℝ) + a := by positivity
  have hy0 : 0 < y := hna.trans_le hy
  have hay : a ≤ y := by linarith
  have hsplit : y ^ (-σ - 2) = y ^ (-(σ + 1 / 2)) * y ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_add hy0]; ring_nf
  rw [hsplit]
  have h1 : y ^ (-(3 / 2 : ℝ)) ≤ ((n : ℝ) + a) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hna hy (by norm_num)
  have h2 : y ^ (-(σ + 1 / 2)) ≤ max 1 (a ^ (-(M + 1 / 2))) := by
    rcases le_or_gt 1 y with h | h
    · exact (Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)).trans (le_max_left _ _)
    · refine le_trans ?_ (le_max_right _ _)
      calc y ^ (-(σ + 1 / 2)) ≤ y ^ (-(M + 1 / 2)) :=
            Real.rpow_le_rpow_of_exponent_ge hy0 h.le (by linarith)
        _ ≤ a ^ (-(M + 1 / 2)) := Real.rpow_le_rpow_of_nonpos ha hay (by linarith)
  exact mul_le_mul h2 h1 (by positivity) (by positivity)

/-- The `n`-th term of the second-order difference series. -/
noncomputable def term (a : ℝ) (n : ℕ) (s : ℂ) : ℂ :=
  ((n : ℂ) + a) ^ (-s) - ((n : ℂ) + 1) ^ (-s) - (1 - a) * s * ((n : ℂ) + 1) ^ (-s - 1)

/-- Taylor bound for the terms `term a n s`. -/
lemma norm_term_le {a M : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (n : ℕ) {s : ℂ} (hs : -1 / 2 < s.re)
    (hsM : ‖s‖ ≤ M) :
    ‖term a n s‖ ≤
      M * (M + 1) * max 1 (a ^ (-(M + 1 / 2))) * ((n : ℝ) + a) ^ (-(3 / 2 : ℝ)) := by
  set K := max 1 (a ^ (-(M + 1 / 2)))
  set x0 : ℝ := n + a
  set x1 : ℝ := n + 1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hx0 : 0 < x0 := by positivity
  have hx01 : x0 ≤ x1 := by simp only [x0, x1]; linarith
  have hσM : s.re ≤ M := (re_le_norm s).trans hsM
  have hM : 0 ≤ M := (norm_nonneg s).trans hsM
  set B : ℝ := M * (M + 1) * K * x0 ^ (-(3 / 2 : ℝ))
  have hB : 0 ≤ B := by positivity
  set f' : ℝ → ℂ := fun y ↦ -s * (y : ℂ) ^ (-s - 1)
  set f'' : ℝ → ℂ := fun y ↦ -s * ((-s - 1) * (y : ℂ) ^ (-s - 1 - 1))
  -- second derivative bound on `[x0, ∞)`
  have hf''le : ∀ t, x0 ≤ t → ‖f'' t‖ ≤ B := by
    intro t ht
    have ht0 : 0 < t := hx0.trans_le ht
    simp only [f'', norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos ht0]
    have hs1 : ‖-s - 1‖ ≤ M + 1 := by
      calc ‖-s - 1‖ ≤ ‖-s‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ ≤ M + 1 := by simp [hsM]
    have hre : (-s - 1 - 1).re = -s.re - 2 := by simp; ring
    rw [hre]
    have := rpow_le_aux ha n ht hs hσM
    calc ‖s‖ * (‖-s - 1‖ * t ^ (-s.re - 2))
        ≤ M * ((M + 1) * (K * x0 ^ (-(3 / 2 : ℝ)))) := by
          gcongr
      _ = B := by ring
  -- first derivative is controlled on `[x0, x1]`
  have hf'le : ∀ y ∈ Icc x0 x1, ‖f' x1 - f' y‖ ≤ B := by
    intro y hy
    have hy0 : 0 < y := hx0.trans_le hy.1
    have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := f') (f' := f'') (C := B)
      (a := y) (b := x1) (fun t ht ↦ ?_) (fun t ht ↦ hf''le t (hy.1.trans ht.1)) x1
      (right_mem_Icc.2 hy.2)
    · calc ‖f' x1 - f' y‖ ≤ B * (x1 - y) := key
        _ ≤ B * 1 := by
          gcongr
          simp only [x1, x0] at hy ⊢; linarith [hy.1]
        _ = B := mul_one B
    · have ht0 : 0 < t := hy0.trans_le ht.1
      exact ((hasDerivAt_ofReal_cpow' ht0 (-s - 1)).const_mul (-s)).hasDerivWithinAt
  -- the Taylor remainder
  set h : ℝ → ℂ := fun y ↦ (y : ℂ) ^ (-s) - (x1 : ℂ) ^ (-s) - f' x1 * ((y : ℂ) - x1)
  have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := h)
    (f' := fun y ↦ f' y - f' x1) (C := B) (a := x0) (b := x1) (fun t ht ↦ ?_)
    (fun t ht ↦ by rw [norm_sub_rev]; exact hf'le t (Ico_subset_Icc_self ht)) x1
    (right_mem_Icc.2 hx01)
  · have hh1 : h x1 = 0 := by simp [h]
    have hh0 : h x0 = term a n s := by
      simp only [h, f', term, x0, x1]
      push_cast
      have : (-s - 1) = -s - 1 := rfl
      ring
    rw [hh1, zero_sub, norm_neg, hh0] at key
    calc ‖term a n s‖ ≤ B * (x1 - x0) := key
      _ ≤ B * 1 := by gcongr; simp only [x1, x0]; linarith
      _ = _ := by rw [mul_one]
  · have ht0 : 0 < t := hx0.trans_le ht.1
    have h1 := hasDerivAt_ofReal_cpow' ht0 (-s)
    have h2 : HasDerivAt (fun y : ℝ ↦ f' x1 * ((y : ℂ) - x1)) (f' x1 * 1) t :=
      ((hasDerivAt_id (t : ℂ)).sub_const (x1 : ℂ)).comp_ofReal.const_mul (f' x1)
    have := (h1.sub_const ((x1 : ℂ) ^ (-s))).sub h2
    convert this.hasDerivWithinAt using 1
    simp [f']

/-- Summability of the majorant. -/
lemma summable_majorant {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + a) ^ (-(3 / 2 : ℝ))) := by
  have := (Real.summable_one_div_nat_add_rpow a (3 / 2)).2 (by norm_num)
  refine this.congr fun n ↦ ?_
  have hna : 0 < (n : ℝ) + a := by positivity
  rw [abs_of_pos hna, Real.rpow_neg hna.le, one_div]


/-- The second-order difference series `ζ(s, a) - ζ(s) - (1 - a) s ζ(s + 1)`. -/
noncomputable def termSum (a : ℝ) (s : ℂ) : ℂ := ∑' n, term a n s

/-- The real numbers `log (n + 1) - log (n + a) - (1 - a) / (n + 1)`. -/
noncomputable def logTerm (a : ℝ) (n : ℕ) : ℝ :=
  Real.log (n + 1) - Real.log (n + a) - (1 - a) / (n + 1)

lemma natCast_add_ne_zero {a : ℝ} (ha : 0 < a) (n : ℕ) : (n : ℂ) + a ≠ 0 := by
  exact_mod_cast (show (n : ℝ) + a ≠ 0 by positivity)

lemma hasDerivAt_term_aux (a : ℝ) {s : ℂ} (c1 c2 : ℂ) (h1 : c1 ≠ 0) (h2 : c2 ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ c1 ^ (-w) - c2 ^ (-w) - (1 - a) * w * c2 ^ (-w - 1))
      (c1 ^ (-s) * Complex.log c1 * (-1) - c2 ^ (-s) * Complex.log c2 * (-1) -
        ((1 - a) * 1 * c2 ^ (-s - 1) + (1 - a) * s * (c2 ^ (-s - 1) * Complex.log c2 * (-1)))) s :=
  (((hasDerivAt_neg s).const_cpow (Or.inl h1)).sub ((hasDerivAt_neg s).const_cpow (Or.inl h2))).sub
    (((hasDerivAt_id s).const_mul (1 - (a : ℂ))).mul
      (((hasDerivAt_neg s).sub_const 1).const_cpow (Or.inl h2)))

lemma differentiable_term {a : ℝ} (ha : 0 < a) (n : ℕ) : Differentiable ℂ (term a n) :=
  fun s ↦
  (hasDerivAt_term_aux a (s := s) _ _ (natCast_add_ne_zero ha n)
    (by exact_mod_cast natCast_add_ne_zero one_pos n)).differentiableAt

lemma hasDerivAt_term_zero {a : ℝ} (ha : 0 < a) (n : ℕ) :
    HasDerivAt (term a n) (logTerm a n : ℂ) 0 := by
  have h2 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast natCast_add_ne_zero one_pos n
  change HasDerivAt (fun w : ℂ ↦ ((n : ℂ) + a) ^ (-w) - ((n : ℂ) + 1) ^ (-w) -
    (1 - a) * w * ((n : ℂ) + 1) ^ (-w - 1)) _ 0
  convert hasDerivAt_term_aux a (s := 0) _ _ (natCast_add_ne_zero ha n) h2 using 1
  have hl1 : Complex.log ((n : ℂ) + a) = (Real.log (n + a) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  have hl2 : Complex.log ((n : ℂ) + 1) = (Real.log (n + 1) : ℂ) := by
    rw [ofReal_log (by positivity)]; push_cast; rfl
  rw [hl1, hl2]
  simp only [neg_zero, cpow_zero, zero_sub, cpow_neg_one, logTerm]
  push_cast
  ring

lemma term_zero (a : ℝ) (n : ℕ) : term a n 0 = 0 := by simp [term]

lemma termSum_zero (a : ℝ) : termSum a 0 = 0 := by simp [termSum, term_zero]

lemma isOpen_ball_halfPlane (M : ℝ) : IsOpen {w : ℂ | -1 / 2 < w.re ∧ ‖w‖ < M} :=
  show IsOpen ({w : ℂ | -1 / 2 < w.re} ∩ {w : ℂ | ‖w‖ < M}) from
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)

lemma norm_term_le_on {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (M : ℝ) (n : ℕ) (w : ℂ)
    (hw : w ∈ {w : ℂ | -1 / 2 < w.re ∧ ‖w‖ < M}) :
    ‖term a n w‖ ≤
      M * (M + 1) * max 1 (a ^ (-(M + 1 / 2))) * ((n : ℝ) + a) ^ (-(3 / 2 : ℝ)) :=
  norm_term_le ha ha1 n hw.1 hw.2.le

lemma differentiableAt_termSum {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {s : ℂ}
    (hs : -1 / 2 < s.re) :
    DifferentiableAt ℂ (termSum a) s := by
  have := differentiableOn_tsum_of_summable_norm
    ((summable_majorant ha).mul_left
      ((‖s‖ + 1) * (‖s‖ + 1 + 1) * max 1 (a ^ (-(‖s‖ + 1 + 1 / 2)))))
    (fun n ↦ (differentiable_term ha n).differentiableOn) (isOpen_ball_halfPlane (‖s‖ + 1))
    (norm_term_le_on ha ha1 _)
  exact this.differentiableAt ((isOpen_ball_halfPlane _).mem_nhds ⟨hs, by simp⟩)

lemma hasSum_deriv_termSum {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    HasSum (fun n ↦ (logTerm a n : ℂ)) (deriv (termSum a) 0) := by
  have := hasSum_deriv_of_summable_norm
    ((summable_majorant ha).mul_left ((1 : ℝ) * (1 + 1) * max 1 (a ^ (-(1 + 1 / 2)))))
    (fun n ↦ (differentiable_term ha n).differentiableOn) (isOpen_ball_halfPlane 1)
    (norm_term_le_on ha ha1 _)
    (z := 0) ⟨by norm_num, by simp⟩
  simp only [(hasDerivAt_term_zero ha _).deriv] at this
  exact this



lemma hasSum_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
  have := hasSum_hurwitzZeta_of_one_lt_re (a := 1) ⟨zero_le_one, le_rfl⟩ hs
  have h1 : ((1 : ℝ) : UnitAddCircle) = 0 := AddCircle.coe_period (p := (1 : ℝ))
  rw [h1, hurwitzZeta_zero] at this
  simpa using this

/-- The second-order continuation identity, on `1 < re s`. -/
lemma hurwitzZeta_eq_of_one_lt_re {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) {s : ℂ} (hs : 1 < s.re) :
    hurwitzZeta a s = riemannZeta s + (1 - a) * (s * riemannZeta (s + 1)) + termSum a s := by
  have hH := hasSum_hurwitzZeta_of_one_lt_re ⟨ha.le, ha1⟩ hs
  have hZ := hasSum_riemannZeta hs
  have hZ1 := hasSum_riemannZeta (s := s + 1) (by simp; linarith)
  have hg := (hH.sub hZ).sub (hZ1.mul_left ((1 - a) * s))
  have hR : HasSum (fun n ↦ term a n s) (hurwitzZeta a s - riemannZeta s -
      (1 - a) * s * riemannZeta (s + 1)) := by
    convert hg using 1
    funext n
    simp only [term, one_div, ← cpow_neg]
    rw [show -s - 1 = -(s + 1) by ring]
  rw [termSum, hR.tsum_eq]
  ring

/-- The continuation, with `riemannZeta₁` in place of `s ζ(s + 1)`. -/
noncomputable def continuation (a : ℝ) (s : ℂ) : ℂ :=
  riemannZeta s + (1 - a) * riemannZeta₁ (s + 1) + termSum a s

lemma riemannZeta₁_add_one {s : ℂ} (hs : s ≠ 0) :
    riemannZeta₁ (s + 1) = s * riemannZeta (s + 1) := by
  rw [riemannZeta_eq_inv_sub_mul (by simpa using hs), add_sub_cancel_right, ← mul_assoc,
    mul_inv_cancel₀ hs, one_mul]

/-- The domain of the identity theorem: convex, open, avoids `1`, contains `0` and `2 + 2i`. -/
def domain : Set ℂ := {s | -1 / 2 < s.re ∧ s.re - 1 < s.im}

lemma isOpen_domain : IsOpen domain :=
  show IsOpen ({s : ℂ | -1 / 2 < s.re} ∩ {s : ℂ | s.re - 1 < s.im}) from
    (isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt (continuous_re.sub continuous_const) continuous_im)

lemma convex_domain : Convex ℝ domain := by
  intro x hx y hy p q hp hq hpq
  simp only [domain, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul] at hx hy ⊢
  have key : ∀ u v : ℝ, 0 < u → 0 < v → 0 < p * u + q * v := by
    intro u v hu hv
    rcases hp.eq_or_lt with h | h
    · have hq1 : q = 1 := by linarith
      subst h hq1; simpa using hv
    · nlinarith [mul_pos h hu, mul_nonneg hq hv.le]
  constructor
  · linarith [key (x.re + 1 / 2) (y.re + 1 / 2) (by linarith [hx.1]) (by linarith [hy.1])]
  · linarith [key (x.im - x.re + 1) (y.im - y.re + 1) (by linarith [hx.2]) (by linarith [hy.2])]

lemma one_notMem_domain : (1 : ℂ) ∉ domain := by simp [domain]

lemma hurwitzZeta_eqOn_continuation {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    EqOn (hurwitzZeta a) (continuation a) domain := by
  have hne : ∀ s ∈ domain, s ≠ 1 := fun s hs h ↦ one_notMem_domain (h ▸ hs)
  refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (𝕜 := ℂ) (z₀ := 2 + 2 * I) ?_ ?_
    convex_domain.isPreconnected (by simp [domain]; norm_num) ?_
  · exact DifferentiableOn.analyticOnNhd
      (fun s hs ↦ (differentiableAt_hurwitzZeta a (hne s hs)).differentiableWithinAt)
      isOpen_domain
  · refine DifferentiableOn.analyticOnNhd (fun s hs ↦ ?_) isOpen_domain
    have h1 := differentiableAt_riemannZeta (hne s hs)
    have h2 : DifferentiableAt ℂ (fun w ↦ riemannZeta₁ (w + 1)) s :=
      differentiable_riemannZeta₁.differentiableAt.comp s (differentiableAt_id.add_const 1)
    exact ((h1.add (h2.const_mul _)).add
      (differentiableAt_termSum ha ha1 hs.1)).differentiableWithinAt
  · filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (2 + 2 * I : ℂ) ∈ {b : ℂ | (1 : ℝ) < b.re} by norm_num)] with s hs
    have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    rw [hurwitzZeta_eq_of_one_lt_re ha ha1 hs, continuation, riemannZeta₁_add_one hs0]


lemma log_factorial (N : ℕ) :
    Real.log (Nat.factorial N : ℝ) = ∑ n ∈ Finset.range N, Real.log (n + 1) := by
  rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, Real.log_prod]
  · push_cast; rfl
  · intro n _; positivity

lemma sum_logTerm_eq {a : ℝ} (N : ℕ) :
    ∑ n ∈ Finset.range N, logTerm a n = Real.BohrMollerup.logGammaSeq a N - (1 - a) * γ +
      (Real.log (N + a) - Real.log N) - (1 - a) * ((harmonic N : ℝ) - Real.log N - γ) := by
  have e2 : ∑ m ∈ Finset.range (N + 1), Real.log (a + m) =
      ∑ n ∈ Finset.range N, Real.log (n + a) + Real.log (N + a) := by
    rw [Finset.sum_range_succ]; simp only [add_comm a]
  have e3 : (harmonic N : ℝ) = ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
    simp [harmonic]
  have e4 : ∑ n ∈ Finset.range N, (1 - a) / ((n : ℝ) + 1) =
      (1 - a) * ∑ n ∈ Finset.range N, ((n : ℝ) + 1)⁻¹ := by
    rw [Finset.mul_sum]; rfl
  simp only [logTerm, Finset.sum_sub_distrib, Real.BohrMollerup.logGammaSeq, log_factorial, e2, e3,
    e4]
  ring

lemma hasSum_logTerm {a : ℝ} (ha : 0 < a) (hs : Summable (logTerm a)) :
    HasSum (logTerm a) (Real.log (Real.Gamma a) - (1 - a) * γ) := by
  convert hs.hasSum using 1
  refine tendsto_nhds_unique ?_ hs.hasSum.tendsto_sum_nat
  have h1 := Real.BohrMollerup.tendsto_log_gamma ha
  have h2 := (Real.tendsto_log_comp_add_sub_log a).comp tendsto_natCast_atTop_atTop
  have h3 := (Real.tendsto_harmonic_sub_log.sub_const γ).const_mul (1 - a)
  have := ((h1.sub_const ((1 - a) * γ)).add h2).sub h3
  simp only [sub_self, mul_zero, add_zero, sub_zero] at this
  refine this.congr fun N ↦ ?_
  simp only [Function.comp_apply, sum_logTerm_eq]

lemma log_Gamma_add_nat {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.log (Real.Gamma (b + k)) = Real.log (Real.Gamma b) +
      ∑ j ∈ Finset.range k, Real.log (b + j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hbk : 0 < b + k := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hbk.ne',
      Real.log_mul hbk.ne' (Real.Gamma_pos_of_pos hbk).ne', ih, Finset.sum_range_succ]
    ring

end LerchHurwitz

open LerchHurwitz

/-- Lerch's formulas for `0 < a ≤ 1`. -/
theorem hurwitzZeta_zero_and_deriv_of_le_one {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) :
    hurwitzZeta a 0 = 1 / 2 - a ∧
      HasDerivAt (hurwitzZeta a)
        ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
  have hU : domain ∈ 𝓝 (0 : ℂ) := isOpen_domain.mem_nhds (by simp [domain]; norm_num)
  have hEq : hurwitzZeta a =ᶠ[𝓝 0] continuation a :=
    Filter.mem_of_superset hU fun s hs ↦ hurwitzZeta_eqOn_continuation ha ha1 hs
  constructor
  · rw [hEq.eq_of_nhds, continuation, riemannZeta_zero, zero_add, riemannZeta₁_one, termSum_zero]
    ring
  · have hd1 : HasDerivAt riemannZeta (deriv riemannZeta 0) 0 :=
      (differentiableAt_riemannZeta zero_ne_one).hasDerivAt
    have hd2 : HasDerivAt (fun w ↦ riemannZeta₁ (w + 1)) (deriv riemannZeta₁ (0 + 1) * 1) 0 :=
      differentiable_riemannZeta₁.differentiableAt.hasDerivAt.comp 0
        ((hasDerivAt_id 0).add_const 1)
    have hd3 : HasDerivAt (termSum a) (deriv (termSum a) 0) 0 :=
      (differentiableAt_termSum ha ha1 (by norm_num)).hasDerivAt
    have hG : HasDerivAt (continuation a) _ 0 := (hd1.add (hd2.const_mul (1 - (a : ℂ)))).add hd3
    refine (hG.congr_of_eventuallyEq hEq).congr_deriv ?_
    have hsum := hasSum_deriv_termSum ha ha1
    have hreal := hasSum_logTerm ha (Complex.summable_ofReal.1 hsum.summable)
    rw [← (hreal.mapL Complex.ofRealCLM).unique hsum, deriv_riemannZeta_zero, zero_add,
      deriv_riemannZeta₁_one]
    have hl : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
      rw [ofReal_log (by positivity)]; push_cast; rfl
    rw [hl]
    simp only [ofRealCLM_apply]
    push_cast
    ring

/-- **Lerch's formula for the Hurwitz zeta function at $s = 0$.** For every real $a > 0$,
the Hurwitz zeta function has value $1/2-a$ and complex derivative
$\log \Gamma(a)-\log(2\pi)/2$ at $s = 0$.

Mathlib's `HurwitzZeta.hurwitzZeta` takes a parameter modulo $1$. To recover the Hurwitz zeta
function for arbitrary positive $a$, write $a=b+k$ with $k=\lceil a\rceil-1\in\mathbb N$ and
$0<b\le1$. Subtract $\sum_{j=0}^{k-1}(b+j)^{-s}$ from the function with parameter $b$.
For $a=1$, this gives the value and derivative of the Riemann zeta function at zero.

Source: *NIST Digital Library of Mathematical Functions*, Chapter 25, equations 25.11.4,
25.11.13 and 25.11.18, <https://dlmf.nist.gov/25.11>. -/
theorem hurwitzZeta_zero_and_deriv (a : ℝ) (ha : 0 < a) :
    let k := Nat.ceil a - 1
    let b := a - (k : ℝ)
    let zeta : ℂ → ℂ := fun s ↦
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s -
        ∑ j ∈ Finset.range k, ((b + (j : ℝ) : ℝ) : ℂ) ^ (-s)
    zeta 0 = (1 : ℂ) / 2 - (a : ℂ) ∧
      HasDerivAt zeta ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 := by
  intro k b zeta
  have hc : 1 ≤ ⌈a⌉₊ := Nat.one_le_ceil_iff.2 ha
  have hk : (k : ℝ) = ⌈a⌉₊ - 1 := by simp only [k]; push_cast [hc]; ring
  have hb0 : 0 < b := by
    simp only [b, hk]; linarith [Nat.ceil_lt_add_one ha.le]
  have hb1 : b ≤ 1 := by
    simp only [b, hk]; linarith [Nat.le_ceil a]
  have hab : a = b + k := by simp only [b]; ring
  obtain ⟨hv, hd⟩ := hurwitzZeta_zero_and_deriv_of_le_one hb0 hb1
  have hpos : ∀ j : ℕ, 0 < b + j := fun j ↦ by positivity
  constructor
  · simp only [zeta, neg_zero, cpow_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one, hv]
    rw [hab]; push_cast; ring
  · have hS :
        HasDerivAt (fun s : ℂ ↦ ∑ j ∈ Finset.range k, ((b + (j : ℝ) : ℝ) : ℂ) ^ (-s))
        (∑ j ∈ Finset.range k, (((b + (j : ℝ) : ℝ) : ℂ) ^ (-(0 : ℂ)) *
          Complex.log ((b + (j : ℝ) : ℝ) : ℂ) * (-1))) 0 :=
      HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_neg 0).const_cpow
        (Or.inl (by exact_mod_cast (hpos j).ne'))
    refine (hd.sub hS).congr_deriv ?_
    simp only [neg_zero, cpow_zero, one_mul, mul_neg_one, Finset.sum_neg_distrib, sub_neg_eq_add]
    rw [hab, log_Gamma_add_nat hb0]
    simp only [← ofReal_log (hpos _).le]
    push_cast
    ring

end

end MetaMathlibExt
