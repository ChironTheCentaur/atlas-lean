/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Height.LehmerConstant
public import MathlibExt.NumberTheory.Height.LehmerConstant.SmythCore
public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc

import Mathlib.Tactic

@[expose] public section

/-!
# From a nonreciprocal polynomial to Smyth's coefficient data

Let `P ∈ ℤ[X]` have `|lc P| = |P(0)| = 1` and let `t = 1 / M(P)`. Split the complex roots of `P`
into those inside, on and outside the unit circle, and put
`f = κ₁ · ∏_{|α|<1} (X - α) / (1 - ᾱ X)` and `g = κ₂ · ∏_{|α|>1} (1 - ᾱ X) / (X - α)`.
Both are rational functions without poles in the closed unit disc and of modulus one on the
unit circle, and the unimodular constants `κ₁, κ₂` make `f(0) = g(0) = t`. Since the roots of
`P` are closed under conjugation, `f = A · g` for the integer power series `A = ±P / P*`
(`P*` the reversed polynomial), and `A` is constant only when `P` is reciprocal.

Bessel's inequality on the unit circle (`bessel_rat`, proved from Parseval for polynomials
and the mean value property) then gives exactly the hypotheses of
`SmythCore.Data` (`data_of_inner`), so `data_of_poly` feeds `SmythCore.Data.main`.

This is the analytic half of Smyth's proof (Smyth, *On the product of the conjugates outside
the unit circle of an algebraic integer*, Bull. LMS 3 (1971)), in the form of Bazylewicz,
Acta Arith. 30 (1976), §2.
-/

namespace MathlibExt.NumberTheory.LehmerConstant

namespace SmythBridge

open Polynomial Metric ComplexConjugate




lemma norm_add_sq_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * ((starRingEnd ℂ) a * b).re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_add]
  simp [Complex.mul_re]

/-- The circle average of a holomorphic-on-the-closed-disc rational function vanishing at 0. -/
lemma circleAverage_rat_eq_zero (V E D : ℂ[X]) (hD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0)
    (hV : V.eval 0 = 0) :
    Real.circleAverage (fun z => V.eval z * E.eval z / D.eval z) 0 1 = 0 := by
  have hd : DiffContOnCl ℂ (fun z => V.eval z * E.eval z / D.eval z) (ball (0:ℂ) |1|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball _ one_ne_zero]
    intro z hz
    have hz' : ‖z‖ ≤ 1 := by simpa using hz
    exact ((V.differentiable.mul E.differentiable) z).differentiableWithinAt.div
      (D.differentiable z).differentiableWithinAt (hD z hz')
  rw [hd.circleAverage]
  simp [hV]


lemma conj_mul_pow_eq (z w : ℂ) (hz : ‖z‖ = 1) (k N : ℕ) (hk : k ≤ N) :
    (starRingEnd ℂ) (w * z ^ k) * z ^ N = (starRingEnd ℂ) w * z ^ (N - k) := by
  have h1 : (starRingEnd ℂ) z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  rw [map_mul, map_pow, mul_assoc, ← Nat.sub_add_cancel hk, pow_add, Nat.sub_add_cancel hk]
  rw [show (starRingEnd ℂ) z ^ k * (z ^ (N - k) * z ^ k) = z ^ (N - k) * ((starRingEnd ℂ) z * z) ^ k
    by ring, h1, one_pow, mul_one]

/-- Bessel's inequality for a rational function with no pole in the closed unit disc. -/
theorem bessel_rat (H D : ℂ[X]) (hD : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n ((H : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹)‖ ^ 2
      ≤ Real.circleAverage (fun z => ‖H.eval z / D.eval z‖ ^ 2) 0 1 := by
  set s : PowerSeries ℂ := (H : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹ with hs
  have hD0 : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]
    exact hD 0 (by simp)
  have hsD : s * (D : PowerSeries ℂ) = H := by
    rw [hs, mul_assoc, mul_comm _ (D : PowerSeries ℂ), PowerSeries.mul_inv_cancel _ hD0, mul_one]
  set T : ℂ[X] := PowerSeries.trunc N s with hT
  have hTc : ∀ k, k < N → T.coeff k = PowerSeries.coeff k s := fun k hk => by
    rw [hT, PowerSeries.coeff_trunc, ite_eq_left hk]
  have hTc' : ∀ k, N ≤ k → T.coeff k = 0 := fun k hk => by
    rw [hT, PowerSeries.coeff_trunc, ite_eq_right (by omega)]
  have hdvd : X ^ N ∣ H - T * D := by
    rw [Polynomial.X_pow_dvd_iff]
    intro d hd
    have h1 : ((H - T * D : ℂ[X]) : PowerSeries ℂ) = (s - (T : PowerSeries ℂ)) * D := by
      push_cast; rw [← hsD]; ring
    have h2 : (PowerSeries.X : PowerSeries ℂ) ^ N ∣ (s - (T : PowerSeries ℂ)) := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro m hm
      rw [map_sub, Polynomial.coeff_coe, hTc m hm, sub_self]
    have h3 : (PowerSeries.X : PowerSeries ℂ) ^ N ∣ ((H - T * D : ℂ[X]) : PowerSeries ℂ) := by
      rw [h1]; exact dvd_mul_of_dvd_left h2 _
    rw [PowerSeries.X_pow_dvd_iff] at h3
    have := h3 d hd
    rwa [Polynomial.coeff_coe] at this
  obtain ⟨E, hE⟩ := hdvd
  -- the cross polynomial V(z) = 2 conj(T(z)) z^N on the circle
  set V : ℂ[X] := ∑ k ∈ Finset.range N,
    Polynomial.C (2 * (starRingEnd ℂ) (T.coeff k)) * X ^ (N - k) with hV
  have hV0 : V.eval 0 = 0 := by
    rw [hV, Polynomial.eval_finsetSum]
    refine Finset.sum_eq_zero fun k hk => ?_
    have : N - k ≠ 0 := by have := Finset.mem_range.1 hk; omega
    simp [zero_pow this]
  have hTsum : ∀ z : ℂ, T.eval z = ∑ k ∈ Finset.range N, T.coeff k * z ^ k := by
    intro z
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    apply Finset.sum_subset
    · intro k hk
      rw [Finset.mem_range]
      by_contra h
      exact (Polynomial.mem_support_iff.1 hk) (hTc' k (by omega))
    · intro k _ hk
      rw [Polynomial.notMem_support_iff.1 hk, zero_mul]
  have hDs : ∀ z ∈ sphere (0:ℂ) |1|, D.eval z ≠ 0 := fun z hz =>
    hD z (by rw [mem_sphere_zero_iff_norm, abs_one] at hz; rw [hz])
  have hz1 : ∀ z ∈ sphere (0:ℂ) |1|, ‖z‖ = 1 := fun z hz => by simpa using hz
  have hconj : ∀ z ∈ sphere (0:ℂ) |1|,
      2 * ((starRingEnd ℂ) (T.eval z) * z ^ N) = V.eval z := by
    intro z hz
    rw [hTsum, map_sum, Finset.sum_mul, Finset.mul_sum, hV, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [conj_mul_pow_eq z _ (hz1 z hz) k N (Finset.mem_range.1 hk).le]
    simp [mul_assoc]
  have hpt : Set.EqOn (fun z => ‖H.eval z / D.eval z‖ ^ 2)
      (fun z => ‖T.eval z‖ ^ 2 + ‖z ^ N * E.eval z / D.eval z‖ ^ 2
        + Complex.reCLM (V.eval z * E.eval z / D.eval z)) (sphere (0:ℂ) |1|) := by
    intro z hz
    have hHz : H.eval z = T.eval z * D.eval z + z ^ N * E.eval z := by
      have := congrArg (Polynomial.eval z) hE
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X] at this
      linear_combination this
    have hq : H.eval z / D.eval z = T.eval z + z ^ N * E.eval z / D.eval z := by
      rw [hHz]; field_simp [hDs z hz]
    simp only
    rw [hq, norm_add_sq_eq, ← hconj z hz, Complex.reCLM_apply]
    congr 1
    rw [show 2 * ((starRingEnd ℂ) (eval z T) * z ^ N) * eval z E / eval z D
      = 2 * ((starRingEnd ℂ) (eval z T) * (z ^ N * eval z E / eval z D)) by ring]
    simp [Complex.mul_re]
  have hcD : ContinuousOn (fun z => (D.eval z)⁻¹) (sphere (0:ℂ) |1|) :=
    (D.continuous.continuousOn).inv₀ hDs
  have hi1 : CircleIntegrable (fun z => ‖T.eval z‖ ^ 2) 0 1 :=
    ContinuousOn.circleIntegrable' (T.continuous.norm.pow 2).continuousOn
  have hi2 : CircleIntegrable (fun z => ‖z ^ N * E.eval z / D.eval z‖ ^ 2) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    simp_rw [div_eq_mul_inv]
    exact (((continuous_pow N).mul E.continuous).continuousOn.mul hcD).norm.pow 2
  have hi3 : CircleIntegrable (fun z => V.eval z * E.eval z / D.eval z) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    simp_rw [div_eq_mul_inv]
    exact ((V.continuous.mul E.continuous).continuousOn.mul hcD)
  have hi3' : CircleIntegrable (fun z => Complex.reCLM (V.eval z * E.eval z / D.eval z)) 0 1 := by
    apply ContinuousOn.circleIntegrable'
    simp_rw [div_eq_mul_inv]
    exact Complex.reCLM.continuous.comp_continuousOn
      ((V.continuous.mul E.continuous).continuousOn.mul hcD)
  rw [Real.circleAverage_congr_sphere hpt,
    Real.circleAverage_fun_add (f₁ := fun z => ‖T.eval z‖ ^ 2 + ‖z ^ N * E.eval z / D.eval z‖ ^ 2)
      (hi1.add hi2) hi3',
    Real.circleAverage_fun_add hi1 hi2]
  have hcross : Real.circleAverage (fun z => Complex.reCLM (V.eval z * E.eval z / D.eval z)) 0 1
      = 0 := by
    have := ContinuousLinearMap.circleAverage_comp_comm Complex.reCLM hi3
    simp only [Function.comp_def] at this
    rw [this, circleAverage_rat_eq_zero V E D hD hV0, map_zero]
  have hW : 0 ≤ Real.circleAverage (fun z => ‖z ^ N * E.eval z / D.eval z‖ ^ 2) 0 1 :=
    Real.circleAverage_nonneg_of_nonneg fun _ _ => by positivity
  have hpars := Polynomial.sum_sq_norm_coeff_eq_circleAverage T
  have hsum : ∑ i ∈ T.support, ‖T.coeff i‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖PowerSeries.coeff n s‖ ^ 2 := by
    rw [Finset.sum_subset (s₁ := T.support) (s₂ := Finset.range N)]
    · exact Finset.sum_congr rfl fun k hk => by rw [hTc k (Finset.mem_range.1 hk)]
    · intro k hk
      rw [Finset.mem_range]
      by_contra h
      exact (Polynomial.mem_support_iff.1 hk) (hTc' k (by omega))
    · intro k _ hk
      rw [Polynomial.notMem_support_iff.1 hk, norm_zero]
      ring
  rw [hcross, ← hpars, hsum]
  linarith


/-- The polynomial with coefficients `w` on `T`. -/
noncomputable def mpoly (T : Finset ℕ) (w : ℕ → ℝ) : ℂ[X] :=
  ∑ m ∈ T, Polynomial.C ((w m : ℝ) : ℂ) * X ^ m

lemma coeff_mpoly_mul (T : Finset ℕ) (w : ℕ → ℝ) (F : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n ((mpoly T w : PowerSeries ℂ) * F) =
      ∑ m ∈ T, if m ≤ n then ((w m : ℝ) : ℂ) * PowerSeries.coeff (n - m) F else 0 := by
  rw [mpoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul Polynomial.coeToPowerSeries.ringHom, map_pow Polynomial.coeToPowerSeries.ringHom,
    Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X, mul_assoc,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  split_ifs <;> simp

lemma re_coeff_mpoly_mul (T : Finset ℕ) (w : ℕ → ℝ) (F : PowerSeries ℂ) (n : ℕ) :
    (PowerSeries.coeff n ((mpoly T w : PowerSeries ℂ) * F)).re =
      SmythCore.conv
        (fun k => (PowerSeries.coeff k F).re)
        (SmythCore.mult T w) n := by
  rw [coeff_mpoly_mul, SmythCore.conv_mult, Complex.re_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> simp

lemma sum_sq_coeff_mpoly (T : Finset ℕ) (w : ℕ → ℝ) :
    ∑ i ∈ (mpoly T w).support, ‖(mpoly T w).coeff i‖ ^ 2 = ∑ m ∈ T, w m ^ 2 := by
  have hc : ∀ k, (mpoly T w).coeff k = if k ∈ T then ((w k : ℝ) : ℂ) else 0 := by
    intro k
    rw [mpoly, Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
  rw [Finset.sum_subset (s₂ := T)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [hc, ite_eq_left hk]; simp
  · intro k hk
    by_contra h
    exact (Polynomial.mem_support_iff.1 hk) (by rw [hc, ite_eq_right h])
  · intro k _ hk
    rw [Polynomial.notMem_support_iff.1 hk, norm_zero]; ring


lemma norm_add_sq_add_norm_sub_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  rw [sub_eq_add_neg, norm_add_sq_eq, norm_add_sq_eq, norm_neg]
  simp only [mul_neg, Complex.neg_re]
  ring

open SmythCore in
/-- Bessel data from two "inner" rational functions `f = κ₁ Q / Qs`, `g = κ₂ Rs / R`
with `|f| = |g| = 1` on the circle, linked by an integer power series. -/
theorem data_of_inner (Q Qs R Rs : ℂ[X]) (κ₁ κ₂ : ℂ) (t : ℝ) (A : PowerSeries ℤ)
    (F G : PowerSeries ℂ)
    (hF : F = PowerSeries.C κ₁ * (Q : PowerSeries ℂ) * (Qs : PowerSeries ℂ)⁻¹)
    (hG : G = PowerSeries.C κ₂ * (Rs : PowerSeries ℂ) * (R : PowerSeries ℂ)⁻¹)
    (hQs : ∀ z : ℂ, ‖z‖ ≤ 1 → Qs.eval z ≠ 0) (hR : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0)
    (hQ : ∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖Qs.eval z‖)
    (hRs : ∀ z : ℂ, ‖z‖ = 1 → ‖Rs.eval z‖ = ‖R.eval z‖)
    (hκ₁ : ‖κ₁‖ = 1) (hκ₂ : ‖κ₂‖ = 1) (ht : 0 < t)
    (hF0 : PowerSeries.constantCoeff F = (t : ℂ)) (hG0 : PowerSeries.constantCoeff G = (t : ℂ))
    (hrel : F = PowerSeries.map (Int.castRingHom ℂ) A * G)
    (hnc : ∃ n, 0 < n ∧ PowerSeries.coeff n A ≠ 0) :
    Data (fun n => (PowerSeries.coeff n F).re) (fun n => (PowerSeries.coeff n G).re)
      (fun n => PowerSeries.coeff n A) t where
  t_pos := ht
  c_zero := by simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hF0]
  d_zero := by simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, hG0]
  rel n := by
    rw [hrel, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [PowerSeries.coeff_map]
  nonconst := hnc
  bessel T₁ T₂ w₁ w₂ S S' := by
    set p := mpoly T₁ w₁
    set q := mpoly T₂ w₂
    -- the two rational functions
    set D : ℂ[X] := Qs * R with hD
    set H₁ : ℂ[X] := p * Polynomial.C κ₁ * Q * R + q * Polynomial.C κ₂ * Rs * Qs with hH₁
    set H₂ : ℂ[X] := p * Polynomial.C κ₁ * Q * R - q * Polynomial.C κ₂ * Rs * Qs with hH₂
    have hDz : ∀ z : ℂ, ‖z‖ ≤ 1 → D.eval z ≠ 0 := fun z hz => by
      rw [hD, Polynomial.eval_mul]; exact mul_ne_zero (hQs z hz) (hR z hz)
    have hQs0 : PowerSeries.constantCoeff (Qs : PowerSeries ℂ) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]; exact hQs 0 (by simp)
    have hR0 : PowerSeries.constantCoeff (R : PowerSeries ℂ) ≠ 0 := by
      rw [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero]; exact hR 0 (by simp)
    have hQ1 := PowerSeries.mul_inv_cancel _ hQs0
    have hR1 := PowerSeries.mul_inv_cancel _ hR0
    have hser₁ : (p : PowerSeries ℂ) * F + (q : PowerSeries ℂ) * G
        = (H₁ : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹ := by
      rw [hF, hG, hH₁, hD, Polynomial.coe_mul, PowerSeries.mul_inv_rev]
      push_cast
      linear_combination (-(p : PowerSeries ℂ) * PowerSeries.C κ₁ * Q * (Qs : PowerSeries ℂ)⁻¹)
        * hR1 - ((q : PowerSeries ℂ) * PowerSeries.C κ₂ * Rs * (R : PowerSeries ℂ)⁻¹) * hQ1
    have hser₂ : (p : PowerSeries ℂ) * F - (q : PowerSeries ℂ) * G
        = (H₂ : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹ := by
      rw [hF, hG, hH₂, hD, Polynomial.coe_mul, PowerSeries.mul_inv_rev]
      push_cast
      linear_combination (-(p : PowerSeries ℂ) * PowerSeries.C κ₁ * Q * (Qs : PowerSeries ℂ)⁻¹)
        * hR1 + ((q : PowerSeries ℂ) * PowerSeries.C κ₂ * Rs * (R : PowerSeries ℂ)⁻¹) * hQ1
    -- pointwise on the circle
    have hpt : Set.EqOn (fun z => ‖H₁.eval z / D.eval z‖ ^ 2 + ‖H₂.eval z / D.eval z‖ ^ 2)
        (fun z => (2:ℝ) • (‖p.eval z‖ ^ 2 + ‖q.eval z‖ ^ 2)) (sphere (0:ℂ) |1|) := by
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hQsz := hQs z hz1.le
      have hRz := hR z hz1.le
      have e₁ : H₁.eval z / D.eval z = p.eval z * κ₁ * Q.eval z / Qs.eval z
          + q.eval z * κ₂ * Rs.eval z / R.eval z := by
        simp only [hH₁, hD, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp
      have e₂ : H₂.eval z / D.eval z = p.eval z * κ₁ * Q.eval z / Qs.eval z
          - q.eval z * κ₂ * Rs.eval z / R.eval z := by
        simp only [hH₂, hD, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        field_simp
      have na : ‖p.eval z * κ₁ * Q.eval z / Qs.eval z‖ = ‖p.eval z‖ := by
        rw [norm_div, norm_mul, norm_mul, hκ₁, hQ z hz1, mul_one,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hQsz)]
      have nb : ‖q.eval z * κ₂ * Rs.eval z / R.eval z‖ = ‖q.eval z‖ := by
        rw [norm_div, norm_mul, norm_mul, hκ₂, hRs z hz1, mul_one,
          mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 hRz)]
      simp only
      rw [e₁, e₂, norm_add_sq_add_norm_sub_sq, na, nb, smul_eq_mul]
      ring
    have hDs : ∀ z ∈ sphere (0:ℂ) |1|, D.eval z ≠ 0 := fun z hz =>
      hDz z (by rw [mem_sphere_zero_iff_norm, abs_one] at hz; rw [hz])
    have hcD : ContinuousOn (fun z => (D.eval z)⁻¹) (sphere (0:ℂ) |1|) :=
      (D.continuous.continuousOn).inv₀ hDs
    have hint : ∀ H : ℂ[X], CircleIntegrable (fun z => ‖H.eval z / D.eval z‖ ^ 2) 0 1 := by
      intro H
      apply ContinuousOn.circleIntegrable'
      simp_rw [div_eq_mul_inv]
      exact ((H.continuous.continuousOn.mul hcD).norm.pow 2)
    have hintp : ∀ H : ℂ[X], CircleIntegrable (fun z => ‖H.eval z‖ ^ 2) 0 1 := fun H =>
      ContinuousOn.circleIntegrable' (H.continuous.norm.pow 2).continuousOn
    have havg : Real.circleAverage (fun z => ‖H₁.eval z / D.eval z‖ ^ 2) 0 1
        + Real.circleAverage (fun z => ‖H₂.eval z / D.eval z‖ ^ 2) 0 1
        = 2 * (∑ m ∈ T₁, w₁ m ^ 2 + ∑ m ∈ T₂, w₂ m ^ 2) := by
      rw [← Real.circleAverage_fun_add (hint H₁) (hint H₂), Real.circleAverage_congr_sphere hpt,
        Real.circleAverage_fun_smul, Real.circleAverage_fun_add (hintp p) (hintp q),
        ← Polynomial.sum_sq_norm_coeff_eq_circleAverage,
        ← Polynomial.sum_sq_norm_coeff_eq_circleAverage, sum_sq_coeff_mpoly, sum_sq_coeff_mpoly,
        smul_eq_mul]
    -- truncation level
    set N := (S ∪ S').sup id + 1 with hN
    have hSN : ∀ U : Finset ℕ, U ⊆ S ∪ S' → U ⊆ Finset.range N := by
      intro U hU n hn
      rw [Finset.mem_range, hN]
      have := Finset.le_sup (f := id) (hU hn)
      simp only [id] at this
      omega
    have key : ∀ (U : Finset ℕ) (H : ℂ[X]) (e : ℕ → ℝ), U ⊆ S ∪ S' →
        (∀ n, e n = (PowerSeries.coeff n ((H : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹)).re) →
        ∑ n ∈ U, e n ^ 2 ≤ Real.circleAverage (fun z => ‖H.eval z / D.eval z‖ ^ 2) 0 1 := by
      intro U H e hU he
      refine le_trans ?_ (bessel_rat H D hDz N)
      refine le_trans (Finset.sum_le_sum fun n _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (hSN U hU) fun _ _ _ => by positivity)
      rw [he n, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
    have k₁ := key S H₁ (fun n => conv (fun k => (PowerSeries.coeff k F).re) (mult T₁ w₁) n
        + conv (fun k => (PowerSeries.coeff k G).re) (mult T₂ w₂) n) Finset.subset_union_left
      (fun n => by
        rw [← hser₁, map_add, Complex.add_re, re_coeff_mpoly_mul, re_coeff_mpoly_mul])
    have k₂ := key S' H₂ (fun n => conv (fun k => (PowerSeries.coeff k F).re) (mult T₁ w₁) n
        - conv (fun k => (PowerSeries.coeff k G).re) (mult T₂ w₂) n) Finset.subset_union_right
      (fun n => by
        rw [← hser₂, map_sub, Complex.sub_re, re_coeff_mpoly_mul, re_coeff_mpoly_mul])
    linarith



/-- `X - α`. -/
noncomputable def lin (α : ℂ) : ℂ[X] := X - C α
/-- `1 - conj α X`, the reflected factor. -/
noncomputable def sh (α : ℂ) : ℂ[X] := 1 - C (conj α) * X

lemma norm_eval_lin_eq (α z : ℂ) (hz : ‖z‖ = 1) : ‖(lin α).eval z‖ = ‖(sh α).eval z‖ := by
  have h1 : conj z * z = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have : (sh α).eval z = z * conj ((lin α).eval z) := by
    simp only [sh, lin, eval_sub, eval_one, eval_mul, eval_C, eval_X, map_sub]
    linear_combination (-1 : ℂ) * h1
  rw [this, norm_mul, hz, one_mul, Complex.norm_conj]

lemma norm_eval_prod_lin_eq (ms : Multiset ℂ) (z : ℂ) (hz : ‖z‖ = 1) :
    ‖((ms.map lin).prod).eval z‖ = ‖((ms.map sh).prod).eval z‖ := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, ih,
      norm_eval_lin_eq a z hz]

lemma reverse_one' : (1 : ℂ[X]).reverse = 1 := by simpa using reverse_C (1 : ℂ)

lemma reverse_X' : (X : ℂ[X]).reverse = 1 := by
  simpa [reverse_one'] using reverse_mul_X (1 : ℂ[X])

lemma eval_prod_sh_ne (ms : Multiset ℂ) (hms : ∀ α ∈ ms, ‖α‖ < 1) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((ms.map sh).prod).eval z ≠ 0 := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul]
    refine mul_ne_zero ?_ (ih fun α h => hms α (Multiset.mem_cons_of_mem h))
    have ha := hms a (Multiset.mem_cons_self a s)
    simp only [sh, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    intro h
    have : ‖conj a * z‖ < 1 := by
      rw [norm_mul, Complex.norm_conj]
      calc ‖a‖ * ‖z‖ ≤ ‖a‖ * 1 := by gcongr
        _ < 1 := by rw [mul_one]; exact ha
    rw [← sub_eq_zero.1 h] at this
    simp at this

lemma eval_prod_lin_ne (ms : Multiset ℂ) (hms : ∀ α ∈ ms, 1 < ‖α‖) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ((ms.map lin).prod).eval z ≠ 0 := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, eval_mul]
    refine mul_ne_zero ?_ (ih fun α h => hms α (Multiset.mem_cons_of_mem h))
    have ha := hms a (Multiset.mem_cons_self a s)
    simp only [lin, eval_sub, eval_C, eval_X]
    intro h
    rw [sub_eq_zero.1 h] at hz
    linarith

lemma reverse_prod_lin (ms : Multiset ℂ) :
    ((ms.map lin).prod).reverse = (ms.map (fun α => 1 - C α * X)).prod := by
  induction ms using Multiset.induction_on with
  | empty => simp [reverse_one']
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain, ih, Multiset.map_cons,
      Multiset.prod_cons]
    congr 1
    rw [lin, sub_eq_add_neg, ← C_neg, reverse_add_C]
    simp [reverse_X']
    ring

lemma norm_eval_prod_lin_zero (ms : Multiset ℂ) :
    ‖((ms.map lin).prod).eval 0‖ = (ms.map (fun α => ‖α‖)).prod := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [lin, ih]

lemma eval_prod_sh_zero (ms : Multiset ℂ) : ((ms.map sh).prod).eval 0 = 1 := by
  induction ms using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [sh, ih]

lemma prod_map_eq_one_of (ms : Multiset ℂ) (f : ℂ → ℝ) (h : ∀ α ∈ ms, f α = 1) :
    (ms.map f).prod = 1 := by
  rw [Multiset.map_congr rfl h]; simp

/-- Conjugation permutes the complex roots of an integer polynomial. -/
lemma roots_map_conj (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).roots.map (starRingEnd ℂ) = (P.map (Int.castRingHom ℂ)).roots := by
  rw [roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective
    IsAlgClosed.card_roots_eq_natDegree, Polynomial.map_map]
  congr 2
  exact RingHom.ext_int _ _

lemma split3 (rs : Multiset ℂ) :
    rs = rs.filter (fun α => ‖α‖ < 1) + rs.filter (fun α => 1 < ‖α‖)
      + rs.filter (fun α => ‖α‖ = 1) := by
  conv_lhs => rw [← Multiset.filter_add_not (fun α : ℂ => ‖α‖ < 1) rs]
  rw [add_assoc]
  congr 1
  rw [← Multiset.filter_add_not (fun α : ℂ => 1 < ‖α‖) (rs.filter fun α => ¬ ‖α‖ < 1),
    Multiset.filter_filter, Multiset.filter_filter]
  congr 1
  · exact Multiset.filter_congr fun α _ => by
      constructor <;> intro h <;> [exact h.1; exact ⟨h, by linarith⟩]
  · exact Multiset.filter_congr fun α _ => by
      constructor
      · intro h; exact le_antisymm (not_lt.1 h.1) (not_lt.1 h.2)
      · intro h; rw [h]; simp

/-- The inner functions `f = κ₁ Q / Qs` (roots inside the disc) and `g = κ₂ Rs / R` (roots
outside), normalised so that `f(0) = g(0) = 1 / M(P)`, with `f · P* = σ · P · g`. -/
theorem inner_of_roots (P : ℤ[X]) (hlc : |P.leadingCoeff| = 1) (h0 : |P.eval 0| = 1) :
    ∃ (Q Qs R Rs : ℂ[X]) (κ₁ κ₂ σ : ℂ),
      (∀ z : ℂ, ‖z‖ ≤ 1 → Qs.eval z ≠ 0) ∧ (∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Q.eval z‖ = ‖Qs.eval z‖) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖Rs.eval z‖ = ‖R.eval z‖) ∧
      ‖κ₁‖ = 1 ∧ ‖κ₂‖ = 1 ∧
      PowerSeries.constantCoeff (PowerSeries.C κ₁ * (Q : PowerSeries ℂ) * (Qs : PowerSeries ℂ)⁻¹)
        = (((intMahlerMeasure P)⁻¹ : ℝ) : ℂ) ∧
      PowerSeries.constantCoeff (PowerSeries.C κ₂ * (Rs : PowerSeries ℂ) * (R : PowerSeries ℂ)⁻¹)
        = (((intMahlerMeasure P)⁻¹ : ℝ) : ℂ) ∧
      PowerSeries.C κ₁ * (Q : PowerSeries ℂ) * (Qs : PowerSeries ℂ)⁻¹
          * (((P.map (Int.castRingHom ℂ)).reverse : ℂ[X]) : PowerSeries ℂ)
        = PowerSeries.C σ * ((P.map (Int.castRingHom ℂ) : ℂ[X]) : PowerSeries ℂ)
          * (PowerSeries.C κ₂ * (Rs : PowerSeries ℂ) * (R : PowerSeries ℂ)⁻¹) := by
  set Pc := P.map (Int.castRingHom ℂ) with hPc
  set rs := Pc.roots with hrs
  set rin := rs.filter (fun α => ‖α‖ < 1)
  set rout := rs.filter (fun α => 1 < ‖α‖)
  set ron := rs.filter (fun α => ‖α‖ = 1)
  have hsplit : rs = rin + rout + ron := split3 rs
  set Q := (rin.map lin).prod with hQ
  set Qs := (rin.map sh).prod with hQs
  set R := (rout.map lin).prod with hR
  set Rs := (rout.map sh).prod with hRs
  set U := (ron.map lin).prod with hU
  set κU : ℂ := (ron.map (fun α => -conj α)).prod with hκU
  set lc : ℂ := Pc.leadingCoeff with hlcdef
  have hlcn : ‖lc‖ = 1 := by
    rw [hlcdef, hPc, leadingCoeff_map_of_injective (RingHom.injective_int _)]
    simpa [Complex.norm_intCast] using congrArg (fun x : ℤ => (x : ℝ)) hlc
  have hfac : Pc = Polynomial.C lc * (Q * R * U) := by
    conv_lhs => rw [(IsAlgClosed.splits Pc).eq_prod_roots]
    rw [← hrs, hsplit, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add]
    rfl
  have hsh_on : ∀ α ∈ ron, sh α = Polynomial.C (-conj α) * lin α := by
    intro α hα
    have h1 : ‖α‖ = 1 := (Multiset.mem_filter.1 hα).2
    have h2 : conj α * α = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; simp
    simp only [sh, lin, mul_sub, ← C_mul]
    rw [show -conj α * α = -1 by rw [neg_mul, h2]]
    simp only [C_neg, C_1]
    ring
  have hUs : (ron.map sh).prod = Polynomial.C κU * U := by
    rw [Multiset.map_congr rfl hsh_on, Multiset.prod_map_mul, hκU, hU, map_multiset_prod,
      Multiset.map_map]
    rfl
  have hrev : Pc.reverse = Polynomial.C lc * (Qs * Rs * (Polynomial.C κU * U)) := by
    have e1 : Pc.reverse = Polynomial.C lc * (rs.map (fun α => 1 - Polynomial.C α * X)).prod := by
      conv_lhs => rw [(IsAlgClosed.splits Pc).eq_prod_roots]
      rw [reverse_mul_of_domain, reverse_C, ← hrs]
      congr 1
      exact reverse_prod_lin rs
    have e2 : (rs.map (fun α => 1 - Polynomial.C α * X)).prod = (rs.map sh).prod := by
      have hc : rs.map (starRingEnd ℂ) = rs := roots_map_conj P
      conv_lhs => rw [← hc]
      rw [Multiset.map_map]
      rfl
    rw [e1, e2, hsplit, Multiset.map_add, Multiset.map_add, Multiset.prod_add, Multiset.prod_add,
      hUs]
  -- norms of the roots
  set Nin := (rin.map (fun α => ‖α‖)).prod with hNin
  set Nout := (rout.map (fun α => ‖α‖)).prod with hNout
  have hNon : (ron.map (fun α => ‖α‖)).prod = 1 :=
    prod_map_eq_one_of ron _ fun α hα => (Multiset.mem_filter.1 hα).2
  have hP0 : P ≠ 0 := by
    rintro rfl; simp at h0
  have hM : intMahlerMeasure P = Nout := by
    rw [intMahlerMeasure, mapMahlerMeasure_eq, ← hPc, mahlerMeasure_eq_leadingCoeff_mul_prod_roots,
      ← hlcdef, hlcn, one_mul, ← hrs, hsplit, Multiset.map_add, Multiset.map_add,
      Multiset.prod_add, Multiset.prod_add,
      prod_map_eq_one_of rin _ (fun α hα => max_eq_left (Multiset.mem_filter.1 hα).2.le),
      prod_map_eq_one_of ron _ (fun α hα => by rw [(Multiset.mem_filter.1 hα).2, max_self]),
      Multiset.map_congr rfl (fun α hα => max_eq_right (Multiset.mem_filter.1 hα).2.le)]
    ring
  have hN : Nin * Nout = 1 := by
    have e : ‖Pc.eval 0‖ = 1 := by
      rw [← coeff_zero_eq_eval_zero, hPc, coeff_map, coeff_zero_eq_eval_zero]
      simpa [Complex.norm_intCast] using congrArg (fun x : ℤ => (x : ℝ)) h0
    rw [hfac, eval_mul, eval_C, norm_mul, hlcn, one_mul, eval_mul, eval_mul, norm_mul, norm_mul,
      norm_eval_prod_lin_zero, norm_eval_prod_lin_zero, norm_eval_prod_lin_zero, hNon,
      mul_one] at e
    exact e
  have hNout_pos : 0 < Nout := by
    rw [← hM]; exact lt_of_lt_of_le one_pos (one_le_intMahlerMeasure hP0)
  set t : ℝ := (intMahlerMeasure P)⁻¹ with ht
  have htin : t = Nin := by
    rw [ht, hM]; field_simp; linarith [hN]
  have hQ0n : ‖Q.eval 0‖ = Nin := norm_eval_prod_lin_zero rin
  have hR0n : ‖R.eval 0‖ = Nout := norm_eval_prod_lin_zero rout
  have hNin_pos : 0 < Nin := by rw [← htin, ht, hM]; exact inv_pos.2 hNout_pos
  have hQ0 : Q.eval 0 ≠ 0 := by rw [← norm_ne_zero_iff, hQ0n]; exact hNin_pos.ne'
  have hR0 : R.eval 0 ≠ 0 := by rw [← norm_ne_zero_iff, hR0n]; exact hNout_pos.ne'
  have hQsd : ∀ z : ℂ, ‖z‖ ≤ 1 → Qs.eval z ≠ 0 :=
    eval_prod_sh_ne rin (fun α hα => (Multiset.mem_filter.1 hα).2)
  have hRd : ∀ z : ℂ, ‖z‖ ≤ 1 → R.eval z ≠ 0 :=
    eval_prod_lin_ne rout (fun α hα => (Multiset.mem_filter.1 hα).2)
  have hQs0 : PowerSeries.constantCoeff (Qs : PowerSeries ℂ) = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]; exact eval_prod_sh_zero rin
  have hRs0 : PowerSeries.constantCoeff (Rs : PowerSeries ℂ) = 1 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]; exact eval_prod_sh_zero rout
  have hR0' : PowerSeries.constantCoeff (R : PowerSeries ℂ) = R.eval 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]
  have hQ0' : PowerSeries.constantCoeff (Q : PowerSeries ℂ) = Q.eval 0 := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_eq_eval_zero]
  set κ₁ : ℂ := (t : ℂ) / Q.eval 0 with hκ₁
  set κ₂ : ℂ := (t : ℂ) * R.eval 0 with hκ₂
  have hκ₂0 : κ₂ ≠ 0 := by
    rw [hκ₂]; refine mul_ne_zero ?_ hR0
    exact_mod_cast (show t ≠ 0 by rw [htin]; exact hNin_pos.ne')
  refine ⟨Q, Qs, R, Rs, κ₁, κ₂, κ₁ * κU / κ₂, hQsd, hRd,
    fun z hz => norm_eval_prod_lin_eq rin z hz,
    fun z hz => (norm_eval_prod_lin_eq rout z hz).symm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hκ₁, norm_div, hQ0n, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      rw [htin]; exact hNin_pos.le), htin, div_self hNin_pos.ne']
  · rw [hκ₂, norm_mul, hR0n, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
      rw [htin]; exact hNin_pos.le), htin, hN]
  · rw [map_mul, map_mul, PowerSeries.constantCoeff_inv, hQs0, hQ0', PowerSeries.constantCoeff_C,
      hκ₁, inv_one, mul_one, div_mul_cancel₀ _ hQ0]
  · rw [map_mul, map_mul, PowerSeries.constantCoeff_inv, hRs0, hR0', PowerSeries.constantCoeff_C,
      hκ₂, mul_one, mul_inv_cancel_right₀ hR0]
  · have hQs1 := PowerSeries.mul_inv_cancel (Qs : PowerSeries ℂ) (by rw [hQs0]; exact one_ne_zero)
    have hR1 := PowerSeries.mul_inv_cancel (R : PowerSeries ℂ) (by rw [hR0']; exact hR0)
    have e3 : PowerSeries.C (κ₁ * κU / κ₂) * PowerSeries.C κ₂
        = PowerSeries.C κ₁ * PowerSeries.C κU := by
      rw [← map_mul, ← map_mul, div_mul_cancel₀ _ hκ₂0]
    rw [hrev, hfac]
    push_cast
    linear_combination (PowerSeries.C κ₁ * PowerSeries.C lc * PowerSeries.C κU * (Q : PowerSeries ℂ)
        * Rs * U) * hQs1
      - (PowerSeries.C (κ₁ * κU / κ₂) * PowerSeries.C κ₂ * PowerSeries.C lc * (Q : PowerSeries ℂ)
        * U * Rs) * hR1
      - (PowerSeries.C lc * (Q : PowerSeries ℂ) * Rs * U) * e3


lemma reverse_map_int (P : ℤ[X]) :
    (P.map (Int.castRingHom ℂ)).reverse = P.reverse.map (Int.castRingHom ℂ) := by
  rw [reverse, reverse, natDegree_map_eq_of_injective (RingHom.injective_int _), reflect_map]

open SmythCore in
/-- **Bridge.** A nonreciprocal integer polynomial with `|lc| = |P(0)| = 1` gives Smyth's
coefficient data with `t = 1 / M(P)`. -/
theorem data_of_poly (P : ℤ[X]) (hlc : |P.leadingCoeff| = 1) (h0 : |P.eval 0| = 1)
    (hnr : ¬ IsReciprocal P) :
    ∃ (c d : ℕ → ℝ) (a : ℕ → ℤ), Data c d a (intMahlerMeasure P)⁻¹ := by
  obtain ⟨Q, Qs, R, Rs, κ₁, κ₂, σc, hQsd, hRd, hQn, hRn, hκ₁, hκ₂, hF0, hG0, hP⟩ :=
    inner_of_roots P hlc h0
  set t : ℝ := (intMahlerMeasure P)⁻¹ with ht
  have hP0 : P ≠ 0 := by rintro rfl; simp at h0
  have htpos : 0 < t := inv_pos.2 (lt_of_lt_of_le one_pos (one_le_intMahlerMeasure hP0))
  set F : PowerSeries ℂ := PowerSeries.C κ₁ * (Q : PowerSeries ℂ) * (Qs : PowerSeries ℂ)⁻¹
    with hF
  set G : PowerSeries ℂ := PowerSeries.C κ₂ * (Rs : PowerSeries ℂ) * (R : PowerSeries ℂ)⁻¹
    with hG
  set lc : ℤ := P.leadingCoeff with hlcdef
  set p0 : ℤ := P.eval 0 with hp0def
  have hlcu : IsUnit lc := Int.isUnit_iff_abs_eq.2 hlc
  have hp0sq : p0 * p0 = 1 := by
    rcases Int.isUnit_iff.1 (Int.isUnit_iff_abs_eq.2 h0) with h | h <;> rw [h] <;> norm_num
  set σ : ℤ := lc * p0 with hσ
  set Prev : PowerSeries ℤ := (P.reverse : PowerSeries ℤ) with hPrev
  have hPrev0 : PowerSeries.constantCoeff Prev = (hlcu.unit : ℤ) := by
    rw [hPrev, Polynomial.constantCoeff_coe, coeff_zero_reverse, IsUnit.unit_spec]
  set A : PowerSeries ℤ :=
    PowerSeries.C σ * (P : PowerSeries ℤ) * PowerSeries.invOfUnit Prev hlcu.unit
    with hA
  have hAP : A * Prev = PowerSeries.C σ * (P : PowerSeries ℤ) := by
    rw [hA, mul_assoc, mul_assoc, mul_comm (PowerSeries.invOfUnit _ _),
      PowerSeries.mul_invOfUnit _ _ hPrev0, mul_one]
  -- map to `ℂ`
  set Pc := P.map (Int.castRingHom ℂ) with hPc
  have hmapP : PowerSeries.map (Int.castRingHom ℂ) (P : PowerSeries ℤ) = (Pc : PowerSeries ℂ) := by
    ext n; simp [hPc, Polynomial.coeff_coe, PowerSeries.coeff_map]
  have hmapPrev : PowerSeries.map (Int.castRingHom ℂ) Prev = (Pc.reverse : PowerSeries ℂ) := by
    rw [hPc, reverse_map_int]; ext n; simp [hPrev, Polynomial.coeff_coe, PowerSeries.coeff_map]
  have hAPc : PowerSeries.map (Int.castRingHom ℂ) A * (Pc.reverse : PowerSeries ℂ)
      = PowerSeries.C (σ : ℂ) * (Pc : PowerSeries ℂ) := by
    rw [← hmapPrev, ← map_mul, hAP, map_mul, hmapP, PowerSeries.map_C]; rfl
  -- identify `σc`
  have hlcC : Pc.leadingCoeff = (lc : ℂ) := by
    rw [hPc, leadingCoeff_map_of_injective (RingHom.injective_int _)]; rfl
  have hrev0 : PowerSeries.constantCoeff (Pc.reverse : PowerSeries ℂ) = (lc : ℂ) := by
    rw [Polynomial.constantCoeff_coe, coeff_zero_reverse, hlcC]
  have hPc0 : PowerSeries.constantCoeff (Pc : PowerSeries ℂ) = (p0 : ℂ) := by
    rw [Polynomial.constantCoeff_coe, hPc, coeff_map, coeff_zero_eq_eval_zero]; rfl
  have hσc : σc = (σ : ℂ) := by
    have e := congrArg PowerSeries.constantCoeff hP
    rw [map_mul _ F, map_mul _ _ G, map_mul _ (PowerSeries.C σc), hF0, hG0, hrev0, hPc0,
      PowerSeries.constantCoeff_C] at e
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have e' : (lc : ℂ) = σc * p0 := by
      apply mul_left_cancel₀ htc; linear_combination e
    have hp0c : (p0 : ℂ) * p0 = 1 := by exact_mod_cast hp0sq
    rw [hσ]; push_cast; rw [e']; linear_combination (-σc) * hp0c
  have hrevne : (Pc.reverse : PowerSeries ℂ) ≠ 0 := by
    intro h; have := hrev0; rw [h, map_zero] at this
    exact (hlcu.ne_zero) (by exact_mod_cast this.symm)
  have hrel : F = PowerSeries.map (Int.castRingHom ℂ) A * G := by
    apply mul_right_cancel₀ hrevne
    rw [hP, hσc, ← hAPc]; ring
  refine ⟨_, _, _, data_of_inner Q Qs R Rs κ₁ κ₂ t A F G hF hG hQsd hRd hQn hRn hκ₁ hκ₂ htpos
    hF0 hG0 hrel ?_⟩
  -- nonconstancy of `A`, else `P` is reciprocal
  by_contra hnc
  push Not at hnc
  have hA0 : PowerSeries.coeff 0 A = 1 := by
    have e := congrArg PowerSeries.constantCoeff hrel
    rw [map_mul _ _ G, hF0, hG0, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map] at e
    have htc : ((t : ℝ) : ℂ) ≠ 0 := by exact_mod_cast htpos.ne'
    have : ((PowerSeries.coeff 0 A : ℤ) : ℂ) = 1 := by
      apply mul_right_cancel₀ htc; rw [one_mul]; exact e.symm
    exact_mod_cast this
  have hA1 : A = 1 := by
    ext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [hA0]; simp
    · rw [hnc n hn]; simp [PowerSeries.coeff_one, hn.ne']
  rw [hA1, one_mul, hPrev] at hAP
  have hpoly : P.reverse = Polynomial.C σ * P := by
    rw [← Polynomial.coe_inj, Polynomial.coe_mul, Polynomial.coe_C]; exact hAP
  apply hnr
  have hσ1 : σ = 1 ∨ σ = -1 := by
    rcases Int.isUnit_iff.1 hlcu with h1 | h1 <;>
      rcases Int.isUnit_iff.1 (Int.isUnit_iff_abs_eq.2 h0) with h2 | h2 <;>
      simp [hσ, h1, h2]
  rcases hσ1 with h | h
  · left; rw [hpoly, h]; simp
  · right; rw [hpoly, h]; simp

end SmythBridge

end MathlibExt.NumberTheory.LehmerConstant
