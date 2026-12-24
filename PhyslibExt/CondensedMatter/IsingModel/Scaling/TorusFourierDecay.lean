/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Torus Fourier Coefficients of Smooth Compactly Supported Kernels Decay (rung 2 of `(kbound)`)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`, eq. `(kbound)`: the operator-valued kernel `K(A,B)` of eq. `(kernel)`,
multiplied by cutoffs and extended by zero, is expanded in Fourier series in the offsets
`(A,B) ∈ ℝ² × ℝ²` on the torus of period four with normalized Haar measure, and "for any fixed
`l` the Fourier coefficients satisfy `‖K_{p,q}‖ ≤ C_l (1+|p|+|q|)^{-l} ...`".

This file is that step, for any number `k` of offset coordinates (`k = 4` for `(A,B)`) and with
values in any complete normed `ℂ`-space `E` (so `E = H →L[ℂ] H` gives the operator-valued
coefficients directly, with the operator norm):

* `torusChar n x = exp(-iπ n·x/2)`, `torusCoeff F n = 4^{-k} ∫ torusChar n x • F x dx`, which is
  the normalized torus coefficient when `F` vanishes off `torusBox k = [-2,2]^k`
  (`torusCoeff_eq_setIntegral`);
* `torusCoeff_fderiv`: one integration by parts in coordinate `i`,
  `(∂_i F)^(n) = (π n_i / 2) i · F^(n)`;
* `norm_torusCoeff_le`: `‖F^(n)‖ ≤ sup ‖F‖`;
* `norm_torusCoeff_le_of_iteratedFDeriv`: `‖F^(n)‖ ≤ (2/(π|n_i|))^l sup ‖D^l F‖` when `n_i ≠ 0`;
* `norm_torusCoeff_le_poly`: `‖F^(n)‖ ≤ max 1 (2(k+1)/π)^l · max M₀ M / (1+Σ|n_i|)^l`, all `n`
  (decay from the largest coordinate, `Σ |n_j| ≤ k max_i |n_i|`);
* `norm_torusCoeff_le_prod`: the product form `C / ∏_i (1+|n_i|)^m` for `l = k m`.

Integration by parts is Mathlib's `integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable` on the
whole space: the support hypothesis replaces periodicity, so no Fubini is needed.
-/

@[expose] public section

namespace StatMech.Ising.Scaling.TorusFourierDecay

open Complex MeasureTheory Set
open scoped Real

variable {k : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The fundamental box `[-2,2]^k` of the torus of period four. -/
def torusBox (k : ℕ) : Set (Fin k → ℝ) := Icc (fun _ => -2) (fun _ => 2)

/-- The character `x ↦ exp(-iπ n·x/2)` of the torus of period four. -/
noncomputable def torusChar (n : Fin k → ℤ) (x : Fin k → ℝ) : ℂ :=
  cexp ((-(π / 2) * I) * ((∑ j, (n j : ℝ) * x j : ℝ) : ℂ))

/-- Normalized torus Fourier coefficient (meaningful for `F` vanishing off `torusBox k`). -/
noncomputable def torusCoeff (F : (Fin k → ℝ) → E) (n : Fin k → ℤ) : E :=
  ((4 : ℝ) ^ k)⁻¹ • ∫ x, torusChar n x • F x

theorem norm_torusChar (n : Fin k → ℤ) (x : Fin k → ℝ) : ‖torusChar n x‖ = 1 := by
  rw [torusChar, Complex.norm_exp]
  simp

theorem continuous_torusChar (n : Fin k → ℤ) : Continuous (torusChar n) := by
  unfold torusChar
  fun_prop

/-- The phase as a continuous linear functional. -/
noncomputable def phaseCLM (n : Fin k → ℤ) : (Fin k → ℝ) →L[ℝ] ℝ :=
  ∑ j, (n j : ℝ) • ContinuousLinearMap.proj j

theorem phaseCLM_apply (n : Fin k → ℤ) (x : Fin k → ℝ) :
    phaseCLM n x = ∑ j, (n j : ℝ) * x j := by
  simp [phaseCLM]

theorem hasFDerivAt_torusChar (n : Fin k → ℤ) (x : Fin k → ℝ) :
    HasFDerivAt (torusChar n)
      (torusChar n x • ((-(π / 2) * I) • (ofRealCLM.comp (phaseCLM n)))) x := by
  have h1 : HasFDerivAt (fun y : Fin k → ℝ => ((∑ j, (n j : ℝ) * y j : ℝ) : ℂ))
      (ofRealCLM.comp (phaseCLM n)) x := by
    have := (ofRealCLM.comp (phaseCLM n)).hasFDerivAt (x := x)
    convert this using 1
    funext y
    simp [phaseCLM_apply]
  exact (h1.const_mul (-(π / 2) * I)).cexp

theorem fderiv_torusChar_single [DecidableEq (Fin k)] (n : Fin k → ℤ) (x : Fin k → ℝ)
    (i : Fin k) :
    fderiv ℝ (torusChar n) x (Pi.single i 1) = (-(π / 2) * I * (n i : ℂ)) * torusChar n x := by
  rw [(hasFDerivAt_torusChar n x).fderiv]
  have : phaseCLM n (Pi.single i (1 : ℝ)) = (n i : ℝ) := by
    simp [phaseCLM_apply, Pi.single_apply]
  change torusChar n x * ((-(π / 2) * I) * ((phaseCLM n (Pi.single i 1) : ℝ) : ℂ)) = _
  rw [this]
  push_cast
  ring

theorem torusBox_isClosed : IsClosed (torusBox k) := isClosed_Icc

theorem volume_torusBox : volume (torusBox k) = ENNReal.ofReal ((4 : ℝ) ^ k) := by
  rw [torusBox, Real.volume_Icc_pi]
  simp only [sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by norm_num)]
  norm_num

omit [NormedSpace ℂ E] in
theorem hasCompactSupport_of_support_subset {F : (Fin k → ℝ) → E}
    (hs : Function.support F ⊆ torusBox k) : HasCompactSupport F :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs

omit [NormedSpace ℂ E] in
theorem tsupport_subset {F : (Fin k → ℝ) → E} (hs : Function.support F ⊆ torusBox k) :
    tsupport F ⊆ torusBox k :=
  closure_minimal hs torusBox_isClosed

/-- The whole-space coefficient is the integral over the fundamental box. -/
theorem torusCoeff_eq_setIntegral {F : (Fin k → ℝ) → E} (hs : Function.support F ⊆ torusBox k)
    (n : Fin k → ℤ) :
    torusCoeff F n = ((4 : ℝ) ^ k)⁻¹ • ∫ x in torusBox k, torusChar n x • F x := by
  rw [torusCoeff, setIntegral_eq_integral_of_forall_compl_eq_zero]
  intro x hx
  have : F x = 0 := by
    by_contra h
    exact hx (hs h)
  simp [this]

/-- `‖F^(n)‖ ≤ sup ‖F‖`. -/
theorem norm_torusCoeff_le {F : (Fin k → ℝ) → E} (hs : Function.support F ⊆ torusBox k)
    {M : ℝ} (hM : ∀ x, ‖F x‖ ≤ M) (n : Fin k → ℤ) : ‖torusCoeff F n‖ ≤ M := by
  rw [torusCoeff_eq_setIntegral hs, norm_smul]
  have h4 : (0 : ℝ) < 4 ^ k := by positivity
  have hint : ‖∫ x in torusBox k, torusChar n x • F x‖ ≤ M * (volume (torusBox k)).toReal := by
    refine norm_setIntegral_le_of_norm_le_const ?_ (fun x _ => ?_)
    · rw [volume_torusBox]; exact ENNReal.ofReal_lt_top
    · rw [norm_smul, norm_torusChar, one_mul]; exact hM x
  rw [volume_torusBox, ENNReal.toReal_ofReal h4.le] at hint
  calc ‖((4 : ℝ) ^ k)⁻¹‖ * ‖∫ x in torusBox k, torusChar n x • F x‖
      ≤ ((4 : ℝ) ^ k)⁻¹ * (M * 4 ^ k) := by
        refine mul_le_mul ?_ hint (norm_nonneg _) (by positivity)
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ = M := by field_simp

/-- **One integration by parts** in coordinate `i`: `(∂_i F)^(n) = (π n_i/2) i · F^(n)`. -/
theorem torusCoeff_fderiv [DecidableEq (Fin k)] {F : (Fin k → ℝ) → E} (hF : ContDiff ℝ 1 F)
    (hs : Function.support F ⊆ torusBox k) (n : Fin k → ℤ) (i : Fin k) :
    torusCoeff (fun x => fderiv ℝ F x (Pi.single i 1)) n =
      ((π / 2) * I * (n i : ℂ)) • torusCoeff F n := by
  have hc : HasCompactSupport F := hasCompactSupport_of_support_subset hs
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcd : Continuous (fun x => fderiv ℝ F x (Pi.single i 1)) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hcG : HasCompactSupport (fun x => fderiv ℝ F x (Pi.single i 1)) :=
    hc.fderiv_apply (𝕜 := ℝ) _
  have hchar := continuous_torusChar n
  have hibp := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable
    (μ := volume) (f := torusChar n) (g := F) (v := Pi.single i 1)
    ?_ ?_ ?_ (fun x _ => (hasFDerivAt_torusChar n x).differentiableAt) (fun x _ => hd x)
  · rw [torusCoeff, torusCoeff, hibp]
    have hx : ∀ x, fderiv ℝ (torusChar n) x (Pi.single i 1) • F x =
        (-(π / 2) * I * (n i : ℂ)) • (torusChar n x • F x) := by
      intro x; rw [fderiv_torusChar_single, mul_smul]
    simp_rw [hx]
    rw [integral_smul, smul_neg, smul_comm ((4 : ℝ) ^ k)⁻¹ (-(π / 2) * I * (n i : ℂ)), ← neg_smul]
    congr 1
    ring
  · simp_rw [fderiv_torusChar_single]
    exact ((continuous_const.mul hchar).smul hF.continuous).integrable_of_hasCompactSupport
      hc.smul_left
  · exact (hchar.smul hcd).integrable_of_hasCompactSupport hcG.smul_left
  · exact (hchar.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_left

/-- **Polynomial decay in one coordinate**: `‖F^(n)‖ ≤ (2/(π|n_i|))^l · sup ‖D^l F‖`. -/
theorem norm_torusCoeff_le_of_iteratedFDeriv (l : ℕ) :
    ∀ {F : (Fin k → ℝ) → E}, ContDiff ℝ l F → Function.support F ⊆ torusBox k → ∀ {M : ℝ},
      (∀ x, ‖iteratedFDeriv ℝ l F x‖ ≤ M) → ∀ {n : Fin k → ℤ} {i : Fin k}, n i ≠ 0 →
      ‖torusCoeff F n‖ ≤ (2 / (π * |(n i : ℝ)|)) ^ l * M := by
  classical
  induction l with
  | zero =>
    intro F _ hs M hM n i _
    simpa using norm_torusCoeff_le hs (fun x => by simpa using hM x) n
  | succ l ih =>
    intro F hF hs M hM n i hn
    set G : (Fin k → ℝ) → E := fun x => fderiv ℝ F x (Pi.single i 1) with hG
    have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast Nat.le_add_left 1 l)
    have hG' : ContDiff ℝ l G :=
      (hF.fderiv_right (m := l) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    have hsG : Function.support G ⊆ torusBox k := by
      intro x hx
      refine tsupport_subset hs (support_fderiv_subset (𝕜 := ℝ) ?_)
      intro h0
      exact hx (by simp [G, h0])
    have hMG : ∀ x, ‖iteratedFDeriv ℝ l G x‖ ≤ M := by
      intro x
      have h1 := norm_iteratedFDeriv_clm_apply_const (c := (Pi.single i (1 : ℝ) : Fin k → ℝ))
        (x := x) (n := l) ((hF.fderiv_right (m := l) (by exact_mod_cast le_rfl)).contDiffAt)
        (le_refl _)
      rw [norm_iteratedFDeriv_fderiv, Pi.norm_single, norm_one, one_mul] at h1
      exact h1.trans (hM x)
    have hrec := ih hG' hsG hMG hn
    rw [torusCoeff_fderiv hF1 hs n i, norm_smul] at hrec
    have hn0 : (0 : ℝ) < |(n i : ℝ)| := abs_pos.2 (by exact_mod_cast hn)
    have hnorm : ‖((π / 2) * I * (n i : ℂ))‖ = π * |(n i : ℝ)| / 2 := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, norm_div,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      norm_num
      ring
    rw [hnorm] at hrec
    have hpos : 0 < π * |(n i : ℝ)| / 2 := by positivity
    rw [pow_succ]
    calc ‖torusCoeff F n‖ = (π * |(n i : ℝ)| / 2)⁻¹ * (π * |(n i : ℝ)| / 2 * ‖torusCoeff F n‖) := by
          field_simp
      _ ≤ (π * |(n i : ℝ)| / 2)⁻¹ * ((2 / (π * |(n i : ℝ)|)) ^ l * M) :=
          mul_le_mul_of_nonneg_left hrec (by positivity)
      _ = (2 / (π * |(n i : ℝ)|)) ^ l * (2 / (π * |(n i : ℝ)|)) * M := by
          rw [inv_div]; ring

/-- **Combined decay** `‖F^(n)‖ ≤ C (1+Σ|n_i|)^{-l}`, all `n`, from the largest coordinate. -/
theorem norm_torusCoeff_le_poly (l : ℕ) {F : (Fin k → ℝ) → E} (hF : ContDiff ℝ l F)
    (hs : Function.support F ⊆ torusBox k) {M₀ M : ℝ} (hM₀ : ∀ x, ‖F x‖ ≤ M₀)
    (hM : ∀ x, ‖iteratedFDeriv ℝ l F x‖ ≤ M) (n : Fin k → ℤ) :
    ‖torusCoeff F n‖ ≤
      max 1 (2 * (k + 1) / π) ^ l * max M₀ M / (1 + ∑ i, |(n i : ℝ)|) ^ l := by
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hmax : 0 ≤ max M₀ M := hM₀0.trans (le_max_left _ _)
  have hS : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hpos : 0 < (1 + ∑ i, |(n i : ℝ)|) ^ l := by positivity
  rw [le_div_iff₀ hpos]
  by_cases hn : n = 0
  · subst hn
    simp only [Pi.zero_apply, Int.cast_zero, abs_zero, Finset.sum_const_zero, add_zero, one_pow,
      mul_one]
    refine (norm_torusCoeff_le hs hM₀ 0).trans ((le_max_left M₀ M).trans ?_)
    exact le_mul_of_one_le_left hmax (one_le_pow₀ (le_max_left _ _))
  · have hk : (Finset.univ : Finset (Fin k)).Nonempty := by
      by_contra h
      apply hn
      funext j
      exact absurd ⟨j, Finset.mem_univ j⟩ h
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |(n j : ℝ)|) hk
    have hni : n i ≠ 0 := by
      intro h0
      apply hn
      funext j
      have := hi j (Finset.mem_univ j)
      rw [h0, Int.cast_zero, abs_zero] at this
      exact_mod_cast abs_nonpos_iff.1 this
    have h1 := norm_torusCoeff_le_of_iteratedFDeriv l hF hs hM hni
    have hn1 : (1 : ℝ) ≤ |(n i : ℝ)| := by
      have : (1 : ℤ) ≤ |n i| := Int.one_le_abs hni
      exact_mod_cast this
    have hsum : ∑ j, |(n j : ℝ)| ≤ k * |(n i : ℝ)| := by
      have := Finset.sum_le_card_nsmul Finset.univ (fun j => |(n j : ℝ)|) _
        (fun j hj => hi j hj)
      simpa using this
    have hq : (1 + ∑ j, |(n j : ℝ)|) ≤ (k + 1) * |(n i : ℝ)| := by nlinarith
    have hn0 : |(n i : ℝ)| ≠ 0 := by linarith
    calc ‖torusCoeff F n‖ * (1 + ∑ j, |(n j : ℝ)|) ^ l
        ≤ (2 / (π * |(n i : ℝ)|)) ^ l * M * ((k + 1) * |(n i : ℝ)|) ^ l :=
          mul_le_mul h1 (pow_le_pow_left₀ (by positivity) hq l) (by positivity)
            ((norm_nonneg _).trans h1)
      _ = (2 * (k + 1) / π) ^ l * M := by
          rw [mul_right_comm, ← mul_pow,
            show 2 / (π * |(n i : ℝ)|) * ((k + 1) * |(n i : ℝ)|) = 2 * (k + 1) / π by
              field_simp]
      _ ≤ max 1 (2 * (k + 1) / π) ^ l * max M₀ M := by
          refine mul_le_mul (pow_le_pow_left₀ (by positivity) (le_max_right _ _) l)
            (le_max_right _ _) ((norm_nonneg _).trans (hM 0)) (by positivity)

/-- `∏_i (1+|n_i|)^m ≤ (1+Σ|n_i|)^{k m}`. -/
theorem prod_le_pow_sum (n : Fin k → ℤ) (m : ℕ) :
    ∏ i, (1 + |(n i : ℝ)|) ^ m ≤ (1 + ∑ i, |(n i : ℝ)|) ^ (k * m) := by
  have hS : 0 ≤ ∑ i, |(n i : ℝ)| := Finset.sum_nonneg (fun i _ => abs_nonneg _)
  calc ∏ i, (1 + |(n i : ℝ)|) ^ m ≤ ∏ _i : Fin k, (1 + ∑ j, |(n j : ℝ)|) ^ m := by
        gcongr with i
        have := Finset.single_le_sum (f := fun j => |(n j : ℝ)|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ i)
        linarith
    _ = (1 + ∑ i, |(n i : ℝ)|) ^ (k * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- **Product decay** `‖F^(n)‖ ≤ C / ∏_i (1+|n_i|)^m` from `k m` derivatives
(for `(A,B)`: `k = 4`, `m = 2` gives the weight `w(p) w(q)` with
`w(p) = ((1+|p₁|)^2 (1+|p₂|)^2)⁻¹`). -/
theorem norm_torusCoeff_le_prod (m : ℕ) {F : (Fin k → ℝ) → E} (hF : ContDiff ℝ (k * m) F)
    (hs : Function.support F ⊆ torusBox k) {M₀ M : ℝ} (hM₀ : ∀ x, ‖F x‖ ≤ M₀)
    (hM : ∀ x, ‖iteratedFDeriv ℝ (k * m) F x‖ ≤ M) (n : Fin k → ℤ) :
    ‖torusCoeff F n‖ ≤
      max 1 (2 * (k + 1) / π) ^ (k * m) * max M₀ M / ∏ i, (1 + |(n i : ℝ)|) ^ m := by
  have h := norm_torusCoeff_le_poly (k * m) hF hs hM₀ hM n
  have hM₀0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0)
  have hC : 0 ≤ max 1 (2 * (k + 1) / π) ^ (k * m) * max M₀ M := by
    have : 0 ≤ max M₀ M := hM₀0.trans (le_max_left _ _)
    positivity
  have hP : 0 < ∏ i, (1 + |(n i : ℝ)|) ^ m :=
    Finset.prod_pos (fun i _ => by positivity)
  exact h.trans (div_le_div_of_nonneg_left hC hP (prod_le_pow_sum n m))

end StatMech.Ising.Scaling.TorusFourierDecay
