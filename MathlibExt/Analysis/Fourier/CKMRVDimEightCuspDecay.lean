/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.CKMRVDimEightKernels

/-!
# Decay of the dimension-8 CKMRV `A`/`B` kernels at the cusp `τ → i∞`

For a fixed point `z` with `Im z ≥ 1/2`, the four `1`-periodic generating kernels
`APlusKer τ z`, `BPlusKer τ z`, `AMinusKer τ z`, `BMinusKer τ z` are `O(e^{-2π Im τ})` as
`Im τ → ∞`, uniformly in `Re τ` (`exists_kernel_AB_tau_decay`). This is the kernel-level input
for the vanishing of the `A`/`B` parts of the generating functions at `i∞` (their `q`-expansions
in `τ` start at `q¹`).

The proof uses the cusp factorizations `Ga_eq_cusp_factor`, `Gb_eq_cusp_factor`,
`Fb_eq_cusp_factor`, `PS_eq_cusp_factor` and the uniform Eisenstein/theta bounds on
`{Im ≥ 1/2}`; the denominators `j(τ) - j(z)`, `K₂(τ) - K₂(S z)`, `K₂(S τ) - K₂(S z)` are bounded
below for large `Im τ` with `z` fixed.
-/

open Complex Real Filter Topology
open UpperHalfPlane hiding I
open ModularForm EisensteinSeries ModularGroup
open MathlibExt.Analysis.Fourier.ViazovskaDimEight hiding imPt imPt_im
open MathlibExt.Analysis.Fourier.CKMRVModularTools
open MathlibExt.Analysis.Fourier.CKMRVDimEightKernels
open scoped Real Topology MatrixGroups UpperHalfPlane

noncomputable section

namespace MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay

@[expose] public section

/-- `c ≤ exp (a y)` eventually as `y → ∞`, for `a > 0`. -/
private lemma eventually_le_exp_mul {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∀ᶠ y : ℝ in atTop, c ≤ Real.exp (a * y) :=
  (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)).eventually_ge_atTop c

private lemma norm_cexp_neg_two_pi_I_mul' (τ : ℍ) :
    ‖cexp (-2 * π * I * (τ : ℂ))‖ = Real.exp (2 * π * τ.im) := by
  rw [Complex.norm_exp]; congr 1
  simp [Complex.mul_re, Complex.mul_im]

private lemma exp_two_pi_sq (y : ℝ) :
    Real.exp (2 * π * y) = Real.exp (π * y) * Real.exp (π * y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_neg_two_pi_sq (y : ℝ) :
    Real.exp (-2 * π * y) = Real.exp (-π * y) * Real.exp (-π * y) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_two_pi_mul_neg (y : ℝ) :
    Real.exp (2 * π * y) * Real.exp (-2 * π * y) = 1 := by
  rw [← Real.exp_add]; simp

/-- `(D1)` at the cusp: `‖j(τ) - j(z)‖ ≥ e^{2π Im τ} / 4` for `Im τ` large. -/
lemma exists_jInv_sub_lower (z : ℍ) :
    ∃ Y : ℝ, 1 / 2 ≤ Y ∧ ∀ τ : ℍ, Y ≤ τ.im →
      (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) ≤ ‖jInv τ - jInv z‖ := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((eventually_le_exp_mul Real.pi_pos ((2 : ℝ) ^ 76)).and
      ((eventually_le_exp_mul (by positivity : (0 : ℝ) < 2 * π) (4 * ‖jInv z‖)).and
        (eventually_ge_atTop (1 / 2 : ℝ))))
  refine ⟨max Y (1 / 2), le_max_right _ _, fun τ hτ => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hY τ.im (le_of_max_le_left hτ)
  have herr := norm_jInv_sub_exp_le_of_half_le h3
  have htri := norm_sub_norm_le (cexp (-2 * π * I * (τ : ℂ))) (jInv τ)
  rw [norm_sub_rev, norm_cexp_neg_two_pi_I_mul'] at htri
  have htri2 := norm_sub_norm_le (jInv τ) (jInv z)
  have he := exp_two_pi_sq τ.im
  have hpos := Real.exp_pos (π * τ.im)
  nlinarith

/-- `(D2)` at the cusp: `‖K₂(τ) - K₂(w)‖ ≥ 2^{-25} e^{2π Im τ}` for `Im τ` large, `w` fixed. -/
lemma exists_K2_sub_lower (w : ℍ) :
    ∃ Y : ℝ, 1 / 2 ≤ Y ∧ ∀ τ : ℍ, Y ≤ τ.im →
      (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤ ‖K2 τ - K2 w‖ := by
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((eventually_le_exp_mul (by positivity : (0 : ℝ) < 2 * π) ((2 : ℝ) ^ 25 * ‖K2 w‖)).and
      (eventually_ge_atTop (1 / 2 : ℝ)))
  refine ⟨max Y (1 / 2), le_max_right _ _, fun τ hτ => ?_⟩
  obtain ⟨h1, h3⟩ := hY τ.im (le_of_max_le_left hτ)
  have hK := (norm_K2_bounds_of_half_le h3).1
  have htri := norm_sub_norm_le (K2 τ) (K2 w)
  have h25 : (0 : ℝ) < (2 : ℝ) ^ 25 := by positivity
  have : ‖K2 w‖ ≤ (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ h25]; linarith
  have h24 : (1 / (2 : ℝ) ^ 24) = 2 * (1 / (2 : ℝ) ^ 25) := by norm_num
  rw [h24] at hK
  linarith

/-- `(D3)` at the cusp: `‖K₂(S τ) - K₂(S w)‖ ≥ ‖K₂(S w)‖ / 2` for `Im τ` large, `w` fixed with
`K₂(S w) ≠ 0`. -/
lemma exists_K2_S_sub_lower (w : ℍ) (hw : K2 (ModularGroup.S • w) ≠ 0) :
    ∃ Y : ℝ, 1 / 2 ≤ Y ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖K2 (ModularGroup.S • w)‖ / 2 ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • w)‖ ∧
      ‖K2 (ModularGroup.S • τ)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * τ.im) := by
  set m := ‖K2 (ModularGroup.S • w)‖
  have hm : 0 < m := norm_pos_iff.mpr hw
  obtain ⟨Y, hY⟩ := eventually_atTop.mp
    ((eventually_le_exp_mul Real.pi_pos ((2 : ℝ) ^ 37 / m)).and
      (eventually_ge_atTop (1 / 2 : ℝ)))
  refine ⟨max Y (1 / 2), le_max_right _ _, fun τ hτ => ?_⟩
  obtain ⟨h1, h3⟩ := hY τ.im (le_of_max_le_left hτ)
  have hK := (norm_K2_S_bounds_of_half_le h3).2.1
  refine ⟨?_, hK⟩
  have htri := norm_sub_norm_le (K2 (ModularGroup.S • w)) (K2 (ModularGroup.S • τ))
  rw [norm_sub_rev] at htri
  have hinv : Real.exp (-π * τ.im) * Real.exp (π * τ.im) = 1 := by
    rw [← Real.exp_add]; simp
  have h1' : (2 : ℝ) ^ 37 ≤ Real.exp (π * τ.im) * m := by
    rwa [div_le_iff₀ hm] at h1
  have hen := Real.exp_pos (-π * τ.im)
  have hsmall : (2 : ℝ) ^ 36 * Real.exp (-π * τ.im) ≤ m / 2 := by
    have := mul_le_mul_of_nonneg_left h1' hen.le
    rw [← mul_assoc, hinv, one_mul] at this
    nlinarith
  linarith

private lemma div_mul_exp_eq (N c y : ℝ) :
    N / (c * Real.exp (2 * π * y)) = N / c * Real.exp (-2 * π * y) := by
  have h : Real.exp (-2 * π * y) = (Real.exp (2 * π * y))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  rw [h, div_mul_eq_div_div, div_eq_mul_inv]

private lemma norm_two_I_div_pi : ‖(2 * I / π : ℂ)‖ = 2 / π := by
  rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, mul_one]

/-- **Plus sector at the cusp:** for fixed `z` with `Im z ≥ 1/2`, `A₊(τ, z)` and `B₊(τ, z)` are
`O(e^{-2π Im τ})` as `Im τ → ∞`, uniformly in `Re τ`. -/
theorem exists_plus_AB_tau_decay (z : ℍ) :
    ∃ Y C : ℝ, 1 / 2 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖APlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) ∧
      ‖BPlusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) := by
  obtain ⟨Y, hY, hj⟩ := exists_jInv_sub_lower z
  set Pa := ‖psiA z‖
  set P1 := ‖psiB1 z‖
  set Ca : ℝ := 400 * (Pa + (2 : ℝ) ^ 90) / (1 / 4)
  set Cb : ℝ := (800 * P1 + 2 * 40 * 400 * Pa + (2 : ℝ) ^ 90) / (1 / 4)
  have hPa : 0 ≤ Pa := norm_nonneg _
  have hP1 : 0 ≤ P1 := norm_nonneg _
  refine ⟨Y, π / 3 * Ca + π / 18 * Cb + 1, hY, by positivity, fun τ hτ => ?_⟩
  have hτ2 : 1 / 2 ≤ τ.im := hY.trans hτ
  have hjτ := hj τ hτ
  have hjpos : 0 < (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) := by positivity
  have hjne : jInv τ ≠ jInv z := fun h => by
    rw [h, sub_self, norm_zero] at hjτ; linarith
  obtain ⟨b2, b4, b6⟩ := norm_E2_E₄_E₆_le_of_half_le hτ2
  obtain ⟨hA, -, hB2⟩ := norm_psiA_psiB1_psiB2_le_of_half_le hτ2
  have hf : 0 ≤ Real.exp (-2 * π * τ.im) := (Real.exp_pos _).le
  have hGa : ‖Ga τ z‖ ≤ Ca * Real.exp (-2 * π * τ.im) := by
    rw [Ga_eq_cusp_factor τ z hjne, norm_div, norm_mul]
    have hnum : ‖psiA z - psiA τ‖ ≤ Pa + (2 : ℝ) ^ 90 := (norm_sub_le _ _).trans (by linarith)
    calc ‖E₄ τ‖ * ‖psiA z - psiA τ‖ / ‖jInv τ - jInv z‖
        ≤ 400 * (Pa + (2 : ℝ) ^ 90) / ((1 / 4) * Real.exp (2 * π * τ.im)) := by gcongr
      _ = Ca * Real.exp (-2 * π * τ.im) := div_mul_exp_eq _ _ _
  have hGb : ‖Gb τ z‖ ≤ Cb * Real.exp (-2 * π * τ.im) := by
    rw [Gb_eq_cusp_factor τ z hjne, norm_div]
    have hnum : ‖E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z + psiB2 τ‖ ≤
        800 * P1 + 2 * 40 * 400 * Pa + (2 : ℝ) ^ 90 := by
      have h1 := norm_add_le (E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z) (psiB2 τ)
      have h2 := norm_sub_le (E₆ τ * psiB1 z) (2 * E2 τ * E₄ τ * psiA z)
      have h3 : ‖E₆ τ * psiB1 z‖ ≤ 800 * P1 := by rw [norm_mul]; gcongr
      have h4 : ‖2 * E2 τ * E₄ τ * psiA z‖ ≤ 2 * 40 * 400 * Pa := by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]; gcongr
      linarith
    calc ‖E₆ τ * psiB1 z - 2 * E2 τ * E₄ τ * psiA z + psiB2 τ‖ / ‖jInv τ - jInv z‖
        ≤ (800 * P1 + 2 * 40 * 400 * Pa + (2 : ℝ) ^ 90) /
            ((1 / 4) * Real.exp (2 * π * τ.im)) := by gcongr
      _ = Cb * Real.exp (-2 * π * τ.im) := div_mul_exp_eq _ _ _
  have hCa : 0 ≤ Ca := by positivity
  have hCb : 0 ≤ Cb := by positivity
  constructor
  · unfold APlusKer
    rw [norm_mul]
    have hc : ‖(I * π / 3 : ℂ)‖ = π / 3 := by
      rw [norm_div, norm_mul, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_mul, Complex.norm_ofNat]
    rw [hc]
    calc π / 3 * ‖Ga τ z‖ ≤ π / 3 * (Ca * Real.exp (-2 * π * τ.im)) := by gcongr
      _ ≤ (π / 3 * Ca + π / 18 * Cb + 1) * Real.exp (-2 * π * τ.im) := by
        rw [← mul_assoc]; gcongr
        have : 0 ≤ π / 3 * Ca := by positivity
        have : 0 ≤ π / 18 * Cb := by positivity
        linarith
  · unfold BPlusKer
    rw [norm_mul]
    have hc : ‖(-I * π / 18 : ℂ)‖ = π / 18 := by
      rw [norm_div, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, one_mul, Complex.norm_ofNat]
    rw [hc]
    calc π / 18 * ‖Gb τ z‖ ≤ π / 18 * (Cb * Real.exp (-2 * π * τ.im)) := by gcongr
      _ ≤ (π / 3 * Ca + π / 18 * Cb + 1) * Real.exp (-2 * π * τ.im) := by
        rw [← mul_assoc]; gcongr
        have : 0 ≤ π / 3 * Ca := by positivity
        have : 0 ≤ π / 18 * Cb := by positivity
        linarith

/-- Cusp bound for `F_b(τ, z)` from the `(D2)` denominator bounds. -/
private lemma norm_Fb_le_cusp {τ z : ℍ} (hτh : 1 / 2 ≤ τ.im)
    (hd0 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤ ‖K2 τ - K2 (ModularGroup.S • z)‖)
    (hd1 : (1 / (2 : ℝ) ^ 25) * Real.exp (2 * π * τ.im) ≤
      ‖K2 τ - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖) :
    ‖Fb τ z‖ ≤ 256 * (‖psiI z‖ * (2 : ℝ) ^ 16 +
        ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ +
        ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖) / (1 / (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 25)) *
      Real.exp (-2 * π * τ.im) := by
  set z1 : ℍ := (1 : ℝ) +ᵥ z
  set e := Real.exp (2 * π * τ.im)
  set f := Real.exp (-2 * π * τ.im)
  set m0 := ‖K2 (ModularGroup.S • z)‖
  set m1 := ‖K2 (ModularGroup.S • z1)‖
  set PI := ‖psiI z‖
  set QA := ‖thetaQA z‖
  set QB := ‖thetaQB z‖
  have hPI : 0 ≤ PI := norm_nonneg _
  have hQA : 0 ≤ QA := norm_nonneg _
  have hQB : 0 ≤ QB := norm_nonneg _
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity [τ.im_pos])
  have hf0 : 0 ≤ f := (Real.exp_pos _).le
  set Cn : ℝ := PI * (2 : ℝ) ^ 16 + QA * m1 + QB * m0
  set Cfb : ℝ := 256 * Cn / (1 / (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 25))
  have hK0ne : K2 τ ≠ K2 (ModularGroup.S • z) := fun h => by
    rw [h, sub_self, norm_zero] at hd0; linarith [Real.exp_pos (2 * π * τ.im)]
  have hK1ne : K2 τ ≠ K2 (ModularGroup.S • z1) := fun h => by
    rw [h, sub_self, norm_zero] at hd1; linarith [Real.exp_pos (2 * π * τ.im)]
  rw [Fb_eq_cusp_factor τ z hK0ne hK1ne, norm_div, norm_mul, norm_mul]
  have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
    have h3 := (norm_theta3_bounds_of_half_le hτh).2
    rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have h4τ : ‖theta4 τ ^ 4‖ ≤ 16 := by
    have h4 := (norm_theta4_bounds_of_half_le hτh).2
    rw [norm_pow]; calc ‖theta4 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have hKτ := (norm_K2_bounds_of_half_le hτh).2
  have hnum : ‖psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • z1) -
      thetaQB z * K2 (ModularGroup.S • z))‖ ≤ Cn * e := by
    have ht1 := norm_sub_le (psiI z * K2 τ)
      (thetaQA z * K2 (ModularGroup.S • z1) - thetaQB z * K2 (ModularGroup.S • z))
    have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • z1))
      (thetaQB z * K2 (ModularGroup.S • z))
    rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
    have hm1' : ‖psiI z‖ * ‖K2 τ‖ ≤ PI * ((2 : ℝ) ^ 16 * e) := by gcongr
    have : QA * m1 + QB * m0 ≤ (QA * m1 + QB * m0) * e := by
      nlinarith [mul_nonneg hQA (norm_nonneg (K2 (ModularGroup.S • z1))),
        mul_nonneg hQB (norm_nonneg (K2 (ModularGroup.S • z)))]
    simp only [Cn]; nlinarith
  calc ‖theta3 τ ^ 4‖ * ‖theta4 τ ^ 4‖ *
        ‖psiI z * K2 τ - (thetaQA z * K2 (ModularGroup.S • z1) -
          thetaQB z * K2 (ModularGroup.S • z))‖ /
        ‖(K2 τ - K2 (ModularGroup.S • z)) * (K2 τ - K2 (ModularGroup.S • z1))‖
      ≤ 16 * 16 * (Cn * e) /
        ((1 / (2 : ℝ) ^ 25) * e * ((1 / (2 : ℝ) ^ 25) * e)) := by
        rw [norm_mul (K2 τ - _)]; gcongr
    _ = Cfb * f := by
        have he0 : e ≠ 0 := (Real.exp_pos _).ne'
        have hf' : f = e⁻¹ := by
          simp only [f, e]; rw [← Real.exp_neg]; ring_nf
        rw [hf']; simp only [Cfb]; field_simp; ring

/-- Cusp bound for `H₄(τ, z)` from the `(D1)` denominator bound. -/
private lemma norm_H4_le_cusp {τ z : ℍ} (hτh : 1 / 2 ≤ τ.im)
    (hjτ : (1 / 4 : ℝ) * Real.exp (2 * π * τ.im) ≤ ‖jInv τ - jInv z‖) :
    ‖H4 τ z‖ ≤ 400 * (‖E₄ z‖ * ‖E₆ z‖ / ‖ModularForm.discriminant z‖) / (1 / 4) *
      Real.exp (-2 * π * τ.im) := by
  set e := Real.exp (2 * π * τ.im)
  set f := Real.exp (-2 * π * τ.im)
  set Hz := ‖E₄ z‖ * ‖E₆ z‖ / ‖ModularForm.discriminant z‖
  set Ch4 : ℝ := 400 * Hz / (1 / 4)
  have b4 := (norm_E2_E₄_E₆_le_of_half_le hτh).2.1
  unfold H4
  rw [norm_div, norm_div, norm_mul, norm_mul]
  calc ‖E₄ τ‖ * ‖E₄ z‖ * ‖E₆ z‖ / ‖ModularForm.discriminant z‖ / ‖jInv τ - jInv z‖
      = ‖E₄ τ‖ * Hz / ‖jInv τ - jInv z‖ := by simp only [Hz]; ring
    _ ≤ 400 * Hz / ((1 / 4) * e) := by gcongr
    _ = Ch4 * f := div_mul_exp_eq _ _ _

/-- Cusp bound for `L_S(τ) P_S(τ, z)` from the `(D3)` denominator bounds. -/
private lemma norm_L_S_mul_PS_le_cusp {τ z : ℍ} (hτh : 1 / 2 ≤ τ.im)
    (hm0 : 0 < ‖K2 (ModularGroup.S • z)‖) (hm1 : 0 < ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖)
    (hs0 : ‖K2 (ModularGroup.S • z)‖ / 2 ≤
      ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖)
    (hs1 : ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ / 2 ≤
      ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖)
    (hKSτ : ‖K2 (ModularGroup.S • τ)‖ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * τ.im)) :
    ‖L_S τ * PS τ z‖ ≤ 81 * (16 * 81 * (‖psiI z‖ * (2 : ℝ) ^ 36 +
        ‖thetaQA z‖ * ‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ +
        ‖thetaQB z‖ * ‖K2 (ModularGroup.S • z)‖) /
      (‖K2 (ModularGroup.S • z)‖ / 2 * (‖K2 (ModularGroup.S • ((1 : ℝ) +ᵥ z))‖ / 2))) *
      Real.exp (-2 * π * τ.im) := by
  set z1 : ℍ := (1 : ℝ) +ᵥ z
  set e := Real.exp (2 * π * τ.im)
  set f := Real.exp (-2 * π * τ.im)
  set m0 := ‖K2 (ModularGroup.S • z)‖
  set m1 := ‖K2 (ModularGroup.S • z1)‖
  set PI := ‖psiI z‖
  set QA := ‖thetaQA z‖
  set QB := ‖thetaQB z‖
  have hPI : 0 ≤ PI := norm_nonneg _
  have hQA : 0 ≤ QA := norm_nonneg _
  have hQB : 0 ≤ QB := norm_nonneg _
  have he1 : 1 ≤ e := Real.one_le_exp (by positivity [τ.im_pos])
  have hf0 : 0 ≤ f := (Real.exp_pos _).le
  set Cm : ℝ := PI * (2 : ℝ) ^ 36 + QA * m1 + QB * m0
  set Cps : ℝ := 81 * (16 * 81 * Cm / (m0 / 2 * (m1 / 2)))
  have hS0ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z) := fun h => by
    rw [h, sub_self, norm_zero] at hs0; linarith
  have hS1ne : K2 (ModularGroup.S • τ) ≠ K2 (ModularGroup.S • z1) := fun h => by
    rw [h, sub_self, norm_zero] at hs1; linarith
  rw [PS_eq_cusp_factor τ z hS0ne hS1ne, norm_mul, norm_div, norm_mul, norm_mul,
    norm_mul (K2 (ModularGroup.S • τ) - _)]
  have hLSτ := norm_L_S_le_of_half_le hτh
  have h3τ : ‖theta3 τ ^ 4‖ ≤ 16 := by
    have h3 := (norm_theta3_bounds_of_half_le hτh).2
    rw [norm_pow]; calc ‖theta3 τ‖ ^ 4 ≤ 2 ^ 4 := by gcongr
      _ = 16 := by norm_num
  have h2τ := (norm_theta2_pow_four_bounds_of_half_le hτh).2
  have hexp1 : Real.exp (-π * τ.im) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by have := mul_pos Real.pi_pos τ.im_pos; linarith)
  have hnum : ‖psiI z * K2 (ModularGroup.S • τ) - (thetaQA z * K2 (ModularGroup.S • z1) -
      thetaQB z * K2 (ModularGroup.S • z))‖ ≤ Cm := by
    have ht1 := norm_sub_le (psiI z * K2 (ModularGroup.S • τ))
      (thetaQA z * K2 (ModularGroup.S • z1) - thetaQB z * K2 (ModularGroup.S • z))
    have ht2 := norm_sub_le (thetaQA z * K2 (ModularGroup.S • z1))
      (thetaQB z * K2 (ModularGroup.S • z))
    rw [norm_mul] at ht1; rw [norm_mul, norm_mul] at ht2
    have hKS' : ‖K2 (ModularGroup.S • τ)‖ ≤ (2 : ℝ) ^ 36 := by
      calc _ ≤ (2 : ℝ) ^ 36 * Real.exp (-π * τ.im) := hKSτ
        _ ≤ (2 : ℝ) ^ 36 * 1 := by gcongr
        _ = _ := mul_one _
    have hm1' : ‖psiI z‖ * ‖K2 (ModularGroup.S • τ)‖ ≤ PI * (2 : ℝ) ^ 36 := by gcongr
    simp only [Cm]; linarith
  have hden : m0 / 2 * (m1 / 2) ≤ ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z)‖ *
      ‖K2 (ModularGroup.S • τ) - K2 (ModularGroup.S • z1)‖ := by
    gcongr
  have hden0 : 0 < m0 / 2 * (m1 / 2) := by positivity
  have ha0 : 0 ≤ Real.exp (-π * τ.im) := (Real.exp_pos _).le
  have hB := mul_le_mul (mul_le_mul h3τ h2τ (norm_nonneg _) (by norm_num)) hnum
    (norm_nonneg _) (by positivity)
  have hq := div_le_div₀ (by positivity) hB hden0 hden
  have hfin := mul_le_mul hLSτ hq (by positivity) (by positivity)
  rw [show ((1 : ℝ) +ᵥ z) = z1 from rfl]
  refine hfin.trans (le_of_eq ?_)
  rw [show f = Real.exp (-π * τ.im) * Real.exp (-π * τ.im) from exp_neg_two_pi_sq τ.im]
  simp only [Cps]; ring

/-- **Minus sector at the cusp:** for fixed `z` with `Im z ≥ 1/2`, `A₋(τ, z)` and `B₋(τ, z)` are
`O(e^{-2π Im τ})` as `Im τ → ∞`, uniformly in `Re τ`. -/
theorem exists_minus_AB_tau_decay {z : ℍ} (hz : 1 / 2 ≤ z.im) :
    ∃ Y C : ℝ, 1 / 2 ≤ Y ∧ 0 < C ∧ ∀ τ : ℍ, Y ≤ τ.im →
      ‖AMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) ∧
      ‖BMinusKer τ z‖ ≤ C * Real.exp (-2 * π * τ.im) := by
  set z1 : ℍ := (1 : ℝ) +ᵥ z
  obtain ⟨mS0, -, mS1, -⟩ := norm_K2_S_bounds_of_half_le hz
  have hm0 : 0 < ‖K2 (ModularGroup.S • z)‖ := lt_of_lt_of_le (by positivity) mS0
  have hm1 : 0 < ‖K2 (ModularGroup.S • z1)‖ := lt_of_lt_of_le (by positivity) mS1
  obtain ⟨Y1, hY1, hj⟩ := exists_jInv_sub_lower z
  obtain ⟨Y2, hY2, hK0⟩ := exists_K2_sub_lower (ModularGroup.S • z)
  obtain ⟨Y3, hY3, hK1⟩ := exists_K2_sub_lower (ModularGroup.S • z1)
  obtain ⟨Y4, hY4, hS0⟩ := exists_K2_S_sub_lower z (norm_pos_iff.mp hm0)
  obtain ⟨Y5, hY5, hS1⟩ := exists_K2_S_sub_lower z1 (norm_pos_iff.mp hm1)
  obtain ⟨CL, hCL, hL⟩ := exists_bound_L_sub_pi_I_mul_of_half_le
  set m0 := ‖K2 (ModularGroup.S • z)‖
  set m1 := ‖K2 (ModularGroup.S • z1)‖
  set PI := ‖psiI z‖
  set QA := ‖thetaQA z‖
  set QB := ‖thetaQB z‖
  set Hz := ‖E₄ z‖ * ‖E₆ z‖ / ‖ModularForm.discriminant z‖
  set LS := ‖L_S z‖
  set Cn : ℝ := PI * (2 : ℝ) ^ 16 + QA * m1 + QB * m0
  set Cfb : ℝ := 256 * Cn / (1 / (2 : ℝ) ^ 25 * (1 / (2 : ℝ) ^ 25))
  set Ch4 : ℝ := 400 * Hz / (1 / 4)
  set Cm : ℝ := PI * (2 : ℝ) ^ 36 + QA * m1 + QB * m0
  set Cps : ℝ := 81 * (16 * 81 * Cm / (m0 / 2 * (m1 / 2)))
  set C : ℝ := 2 / π * (LS * Ch4 + CL * Cfb + Cps) + 2 / π * Cfb + 1
  have hPI : 0 ≤ PI := norm_nonneg _
  have hQA : 0 ≤ QA := norm_nonneg _
  have hQB : 0 ≤ QB := norm_nonneg _
  have hLS : 0 ≤ LS := norm_nonneg _
  have hHz : 0 ≤ Hz := by positivity
  have hCn : 0 ≤ Cn := by positivity
  have hCm : 0 ≤ Cm := by positivity
  have hCfb : 0 ≤ Cfb := by positivity
  have hCh4 : 0 ≤ Ch4 := by positivity
  have hCps : 0 ≤ Cps := by positivity
  refine ⟨max Y1 (max Y2 (max Y3 (max Y4 Y5))), C, hY1.trans (le_max_left _ _),
    by positivity, fun τ hτ => ?_⟩
  have hτ1 : Y1 ≤ τ.im := le_trans (le_max_left _ _) hτ
  have hτ2 : Y2 ≤ τ.im := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have hτ3 : Y3 ≤ τ.im := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) hτ
  have hτ45 : max Y4 Y5 ≤ τ.im := le_trans (le_trans (le_trans (le_max_right _ _)
    (le_max_right _ _)) (le_max_right _ _)) hτ
  have hτ4 : Y4 ≤ τ.im := (le_max_left _ _).trans hτ45
  have hτ5 : Y5 ≤ τ.im := (le_max_right _ _).trans hτ45
  have hτh : 1 / 2 ≤ τ.im := hY1.trans hτ1
  set e := Real.exp (2 * π * τ.im)
  set f := Real.exp (-2 * π * τ.im)
  have hf0 : 0 ≤ f := (Real.exp_pos _).le
  -- denominators
  have hjτ := hj τ hτ1
  have hd0 := hK0 τ hτ2
  have hd1 := hK1 τ hτ3
  obtain ⟨hs0, hKSτ⟩ := hS0 τ hτ4
  have hs1 := (hS1 τ hτ5).1
  -- the three blocks
  have hFb : ‖Fb τ z‖ ≤ Cfb * f := norm_Fb_le_cusp hτh hd0 hd1
  have hH4 : ‖H4 τ z‖ ≤ Ch4 * f := norm_H4_le_cusp hτh hjτ
  have hPS : ‖L_S τ * PS τ z‖ ≤ Cps * f :=
    norm_L_S_mul_PS_le_cusp hτh hm0 hm1 hs0 hs1 hKSτ
  -- assemble
  have hP0 : ‖(L τ - π * I * (τ : ℂ)) * P0 τ z‖ ≤ CL * (Cfb * f) := by
    rw [norm_mul]; unfold P0; gcongr; exact hL τ hτh
  have hC1 : 2 / π * (LS * Ch4 + CL * Cfb + Cps) * f ≤ C * f := by
    gcongr; simp only [C]; have : 0 ≤ 2 / π * Cfb := by positivity
    linarith
  have hC2 : 2 / π * Cfb * f ≤ C * f := by
    gcongr; simp only [C]; have : 0 ≤ 2 / π * (LS * Ch4 + CL * Cfb + Cps) := by positivity
    linarith
  constructor
  · unfold AMinusKer
    rw [norm_mul, norm_two_I_div_pi]
    have h1 := norm_add_le (L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * P0 τ z)
      (L_S τ * PS τ z)
    have h2 := norm_add_le (L_S z * H4 τ z) ((L τ - π * I * (τ : ℂ)) * P0 τ z)
    have h3 : ‖L_S z * H4 τ z‖ ≤ LS * (Ch4 * f) := by rw [norm_mul]; gcongr
    have hsum : ‖L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * P0 τ z + L_S τ * PS τ z‖ ≤
        (LS * Ch4 + CL * Cfb + Cps) * f := by nlinarith
    calc 2 / π * ‖L_S z * H4 τ z + (L τ - π * I * (τ : ℂ)) * P0 τ z + L_S τ * PS τ z‖
        ≤ 2 / π * ((LS * Ch4 + CL * Cfb + Cps) * f) := by gcongr
      _ = 2 / π * (LS * Ch4 + CL * Cfb + Cps) * f := by ring
      _ ≤ C * f := hC1
  · unfold BMinusKer P0
    rw [norm_mul, norm_two_I_div_pi]
    calc 2 / π * ‖Fb τ z‖ ≤ 2 / π * (Cfb * f) := by gcongr
      _ = 2 / π * Cfb * f := by ring
      _ ≤ C * f := hC2

end

end MathlibExt.Analysis.Fourier.CKMRVDimEightCuspDecay
