/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.LIntegral

/-!
# Smooth multipliers on the box spaces `H^s_F`, all `s ∈ ℤ` (nonlinear rigidity W6a, item 6)

Multiplication by a box function `φ` is convolution with `k = φ̂` on the Fourier side. This file
proves that convolution is bounded on `L²(⟨ζ⟩_F^{2s} dν)` for every `s ∈ ℤ`, negative orders
included: `‖k ⋆ U‖²_s ≤ 2^{|s|} (∫ |k| ⟨·⟩₁^{|s|})² ‖U‖²_s` for `1 ≤ F`. Here `⟨ζ⟩²_F = zetaSq F`
and `⟨z⟩₁² = zetaSq 1 z = 1 + |2πz|²`. The constant does not depend on `F`, because the Peetre
inequality is used with `F` on one side only (REVIEW_W6AB item 6): `⟨a + b⟩²_F ≤ 2 ⟨a⟩²_F ⟨b⟩²_1`
for `F ≥ 1` (false for small `F`; see the test file).

The proof uses Peetre, then Schur through Hölder with weights `⟨z⟩₁^{±|s|/2}`, then Tonelli and
translation invariance. It is stated with lower Lebesgue integrals, so no integrability side
conditions are needed (only measurability of `k` and `U`).

## Main results

* `zetaSq_add_le`, `peetre_zpow`: `⟨ν⟩_F^{2s} ≤ 2^{|s|} ⟨z⟩₁^{2|s|} ⟨ν - z⟩_F^{2s}`
  (`1 ≤ F`, `s ∈ ℤ`).
* `conv`: `(k ⋆ U)(ν) = ∫ k(z) U(ν - z) dz`.
* `conv_sobolev_le`: the bound above, for every `s : ℤ`.

Used by W6f′ (variable-coefficient terms on `H⁻¹`, `H⁻²`) and W6c-3. Not here: the identity
`𝓕(φ u) = conv (𝓕 φ) (𝓕 u)` for concrete `u`, and Leibniz in `D₀`.
No mathematical novelty is claimed.

## References

* P. Stefanov, G. Uhlmann, A. Vasy, *Local and global boundary rigidity and the geodesic X-ray
  transform in the normal gauge*, Ann. of Math. 194 (2021), 1–95.
-/
@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.NegSobMultiplier3D

open Real MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 zetaSq zetaSq_pos)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (sobWt)

/-! ## 1. Peetre with `F` on one side -/

lemma zetaSq_add_le {F : ℝ} (hF : 1 ≤ F) (a b : E3) :
    zetaSq F (a + b) ≤ 2 * zetaSq F a * zetaSq 1 b := by
  simp only [zetaSq, PiLp.add_apply, one_pow]
  set A0 := 2 * π * a 0; set A1 := 2 * π * a 1; set A2 := 2 * π * a 2
  set B0 := 2 * π * b 0; set B1 := 2 * π * b 1; set B2 := 2 * π * b 2
  have e0 : 2 * π * (a 0 + b 0) = A0 + B0 := by ring
  have e1 : 2 * π * (a 1 + b 1) = A1 + B1 := by ring
  have e2 : 2 * π * (a 2 + b 2) = A2 + B2 := by ring
  rw [e0, e1, e2]
  have hF2 : 1 ≤ F ^ 2 := by nlinarith
  have hA : 0 ≤ A0 ^ 2 + A1 ^ 2 + A2 ^ 2 := by positivity
  have hB : 0 ≤ B0 ^ 2 + B1 ^ 2 + B2 ^ 2 := by positivity
  nlinarith [sq_nonneg (A0 - B0), sq_nonneg (A1 - B1), sq_nonneg (A2 - B2),
    mul_nonneg hA hB, mul_le_mul_of_nonneg_right hF2 hB]

lemma zetaSq_neg (F : ℝ) (z : E3) : zetaSq F (-z) = zetaSq F z := by
  simp [zetaSq]

/-- Peetre, `F` on one side: `⟨ν⟩_F^{2s} ≤ 2^{|s|} ⟨z⟩₁^{2|s|} ⟨ν - z⟩_F^{2s}`. -/
lemma peetre_zpow {F : ℝ} (hF : 1 ≤ F) (s : ℤ) (ν z : E3) :
    sobWt F s ν ≤ 2 ^ s.natAbs * zetaSq 1 z ^ s.natAbs * sobWt F s (ν - z) := by
  have hF0 : 0 < F := by linarith
  have hp : 0 < zetaSq 1 z := zetaSq_pos one_pos z
  have hν : 0 < zetaSq F ν := zetaSq_pos hF0 ν
  have hμ : 0 < zetaSq F (ν - z) := zetaSq_pos hF0 _
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · -- `s = n ≥ 0`: `⟨ν⟩² ≤ 2 ⟨ν - z⟩² ⟨z⟩₁²`
    have h1 : zetaSq F ν ≤ 2 * zetaSq F (ν - z) * zetaSq 1 z := by
      simpa using zetaSq_add_le hF (ν - z) z
    simp only [sobWt, zpow_natCast, Int.natAbs_natCast]
    calc zetaSq F ν ^ n ≤ (2 * zetaSq F (ν - z) * zetaSq 1 z) ^ n :=
          pow_le_pow_left₀ hν.le h1 n
      _ = 2 ^ n * zetaSq 1 z ^ n * zetaSq F (ν - z) ^ n := by ring
  · -- `s = -n`: `⟨ν - z⟩² ≤ 2 ⟨ν⟩² ⟨z⟩₁²`
    have h1 : zetaSq F (ν - z) ≤ 2 * zetaSq F ν * zetaSq 1 z := by
      have := zetaSq_add_le hF ν (-z)
      rw [zetaSq_neg, ← sub_eq_add_neg] at this; exact this
    simp only [sobWt, zpow_neg, zpow_natCast, Int.natAbs_neg, Int.natAbs_natCast]
    have h2 : zetaSq F (ν - z) ^ n ≤ (2 * zetaSq 1 z) ^ n * zetaSq F ν ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hμ.le (by linarith) n
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    rw [mul_pow] at h2
    calc (1 : ℝ) = zetaSq F (ν - z) ^ n * (zetaSq F (ν - z) ^ n)⁻¹ :=
          (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ 2 ^ n * zetaSq 1 z ^ n * zetaSq F ν ^ n * (zetaSq F (ν - z) ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 2 ^ n * zetaSq 1 z ^ n * (zetaSq F (ν - z) ^ n)⁻¹ * zetaSq F ν ^ n := by ring

/-! ## 2. Convolution and the Schur bound -/

/-- `(k ⋆ U)(ν) = ∫ k(z) U(ν - z) dz` (the Fourier side of `φ u`, `k = φ̂`). -/
def conv (k U : E3 → ℂ) (ν : E3) : ℂ := ∫ z, k z * U (ν - z)

/-- The Schur weight `a(z) = ⟨z⟩₁^{|s|}`, so `a² = ⟨z⟩₁^{2|s|}`. -/
def aw (s : ℤ) (z : E3) : ℝ≥0∞ := ENNReal.ofReal (√(zetaSq 1 z ^ s.natAbs))

lemma aw_ne_zero (s : ℤ) (z : E3) : aw s z ≠ 0 := by
  have := zetaSq_pos one_pos z
  simp only [aw, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity

lemma aw_ne_top (s : ℤ) (z : E3) : aw s z ≠ ∞ := ENNReal.ofReal_ne_top

lemma aw_sq (s : ℤ) (z : E3) : aw s z * aw s z = ENNReal.ofReal (zetaSq 1 z ^ s.natAbs) := by
  have := zetaSq_pos one_pos z
  rw [aw, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), Real.mul_self_sqrt (by positivity)]

lemma measurable_zetaSq (F : ℝ) : Measurable (zetaSq F) := by
  unfold zetaSq; fun_prop

lemma measurable_aw (s : ℤ) : Measurable (aw s) := by
  unfold aw
  exact ENNReal.measurable_ofReal.comp (((measurable_zetaSq 1).pow_const _).sqrt)

lemma measurable_sobWt (F : ℝ) (s : ℤ) : Measurable (sobWt F s) := by
  unfold sobWt
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg s
  · simp only [zpow_natCast]; exact (measurable_zetaSq F).pow_const n
  · simp only [zpow_neg, zpow_natCast]; exact ((measurable_zetaSq F).pow_const n).inv

/-- Cauchy–Schwarz with weights `a`, `a⁻¹`: `(∫ h G)² ≤ (∫ h a)(∫ h a⁻¹ G²)`. -/
lemma lintegral_mul_sq_le {h G a : E3 → ℝ≥0∞} (hh : Measurable h) (hG : Measurable G)
    (ha : Measurable a) (ha0 : ∀ z, a z ≠ 0) (hat : ∀ z, a z ≠ ∞) :
    (∫⁻ z, h z * G z) ^ 2 ≤ (∫⁻ z, h z * a z) * ∫⁻ z, h z * (a z)⁻¹ * G z ^ 2 := by
  set f : E3 → ℝ≥0∞ := fun z => (h z * a z) ^ (1 / 2 : ℝ)
  set g : E3 → ℝ≥0∞ := fun z => (h z * (a z)⁻¹) ^ (1 / 2 : ℝ) * G z
  have hfg : ∀ z, (f * g) z = h z * G z := fun z => by
    simp only [Pi.mul_apply, f, g]
    rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have : h z * a z * (h z * (a z)⁻¹) = h z ^ (2 : ℝ) := by
      rw [ENNReal.rpow_two]
      calc h z * a z * (h z * (a z)⁻¹) = h z * h z * (a z * (a z)⁻¹) := by ring
        _ = h z ^ 2 := by rw [ENNReal.mul_inv_cancel (ha0 z) (hat z), mul_one, sq]
    rw [this, ← ENNReal.rpow_mul]; norm_num
  have hf2 : ∀ z, f z ^ (2 : ℝ) = h z * a z := fun z => by
    simp only [f]; rw [← ENNReal.rpow_mul]; norm_num
  have hg2 : ∀ z, g z ^ (2 : ℝ) = h z * (a z)⁻¹ * G z ^ 2 := fun z => by
    simp only [g]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2), ← ENNReal.rpow_mul,
      ENNReal.rpow_two]; norm_num
  have hmf : AEMeasurable f := ((hh.mul ha).pow_const _).aemeasurable
  have hmg : AEMeasurable g := (((hh.mul ha.inv).pow_const _).mul hG).aemeasurable
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two hmf hmg
  simp_rw [hfg, hf2, hg2] at hH
  calc (∫⁻ z, h z * G z) ^ 2 ≤ ((∫⁻ z, h z * a z) ^ (1 / 2 : ℝ) *
        (∫⁻ z, h z * (a z)⁻¹ * G z ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
    _ = (∫⁻ z, h z * a z) * ∫⁻ z, h z * (a z)⁻¹ * G z ^ 2 := by
      rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        ← ENNReal.rpow_mul]; norm_num

/-- **Multipliers on `H^s_F`, every `s ∈ ℤ`.** For `1 ≤ F`, `k`, `U` measurable:
`∫ ⟨ν⟩_F^{2s} |k ⋆ U|² ≤ 2^{|s|} (∫ |k| ⟨·⟩₁^{|s|})² ∫ ⟨ν⟩_F^{2s} |U|²`. -/
theorem conv_sobolev_le {F : ℝ} (hF : 1 ≤ F) (s : ℤ) {k U : E3 → ℂ} (hk : Measurable k)
    (hU : Measurable U) :
    ∫⁻ ν, ENNReal.ofReal (sobWt F s ν) * ‖conv k U ν‖ₑ ^ 2 ≤
      2 ^ s.natAbs * (∫⁻ z, ‖k z‖ₑ * aw s z) ^ 2 *
        ∫⁻ ν, ENNReal.ofReal (sobWt F s ν) * ‖U ν‖ₑ ^ 2 := by
  set W : E3 → ℝ≥0∞ := fun ν => ENNReal.ofReal (sobWt F s ν)
  set M := ∫⁻ z, ‖k z‖ₑ * aw s z
  have hW : Measurable W := ENNReal.measurable_ofReal.comp (measurable_sobWt F s)
  have hke : Measurable fun z => ‖k z‖ₑ := hk.eNorm
  have hUe : Measurable fun z => ‖U z‖ₑ := hU.eNorm
  -- Peetre in `ℝ≥0∞`
  have hP : ∀ ν z, W ν ≤ 2 ^ s.natAbs * (aw s z * aw s z) * W (ν - z) := fun ν z => by
    simp only [W, aw_sq]
    have hF0 : 0 < F := by linarith
    have := zetaSq_pos one_pos z
    have h2 : (2 : ℝ≥0∞) ^ s.natAbs = ENNReal.ofReal ((2 : ℝ) ^ s.natAbs) := by
      rw [ENNReal.ofReal_pow (by norm_num)]; simp
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (peetre_zpow hF s ν z)
  -- pointwise Schur step
  have hpt : ∀ ν, W ν * ‖conv k U ν‖ₑ ^ 2 ≤
      2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := fun ν => by
    have h1 : ‖conv k U ν‖ₑ ≤ ∫⁻ z, ‖k z‖ₑ * ‖U (ν - z)‖ₑ := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      simp_rw [eNorm_mul]
    have hUs : Measurable fun z => ‖U (ν - z)‖ₑ := hUe.comp (measurable_const.sub measurable_id)
    have h2 := lintegral_mul_sq_le hke hUs (measurable_aw s) (aw_ne_zero s) (aw_ne_top s)
    calc W ν * ‖conv k U ν‖ₑ ^ 2
        ≤ W ν * (M * ∫⁻ z, ‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by
          gcongr; exact (pow_le_pow_left₀ zero_le h1 2).trans h2
      _ = M * ∫⁻ z, W ν * (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by
          rw [lintegral_const_mul' (W ν) _ ENNReal.ofReal_ne_top]; ring
      _ ≤ M * ∫⁻ z, 2 ^ s.natAbs * (‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by
          refine mul_le_mul_right (lintegral_mono fun z => ?_) M
          have hinv : (aw s z * aw s z) * (aw s z)⁻¹ = aw s z := by
            rw [mul_assoc, ENNReal.mul_inv_cancel (aw_ne_zero s z) (aw_ne_top s z), mul_one]
          calc W ν * (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2)
              ≤ 2 ^ s.natAbs * (aw s z * aw s z) * W (ν - z) *
                  (‖k z‖ₑ * (aw s z)⁻¹ * ‖U (ν - z)‖ₑ ^ 2) := by gcongr; exact hP ν z
            _ = 2 ^ s.natAbs * (‖k z‖ₑ * ((aw s z * aw s z) * (aw s z)⁻¹) *
                  (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by ring
            _ = _ := by rw [hinv]
      _ = 2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := by
          rw [lintegral_const_mul' _ _ (by simp)]; ring
  -- integrate in `ν`, swap, translate
  have hmeas : Measurable (Function.uncurry fun ν z =>
      ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2)) := by
    have hs : Measurable fun p : E3 × E3 => p.1 - p.2 := measurable_fst.sub measurable_snd
    exact ((hke.comp measurable_snd).mul ((measurable_aw s).comp measurable_snd)).mul
      ((hW.comp hs).mul ((hUe.comp hs).pow_const 2))
  calc ∫⁻ ν, W ν * ‖conv k U ν‖ₑ ^ 2
      ≤ ∫⁻ ν, 2 ^ s.natAbs * M *
          ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := lintegral_mono hpt
    _ = 2 ^ s.natAbs * M *
          ∫⁻ z, ∫⁻ ν, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2) := by
        rw [lintegral_const_mul (2 ^ s.natAbs * M)
          (f := fun ν => ∫⁻ z, ‖k z‖ₑ * aw s z * (W (ν - z) * ‖U (ν - z)‖ₑ ^ 2))
          (by exact hmeas.lintegral_prod_right'), lintegral_lintegral_swap hmeas.aemeasurable]
    _ = 2 ^ s.natAbs * M * ∫⁻ z, ‖k z‖ₑ * aw s z * ∫⁻ ν, W ν * ‖U ν‖ₑ ^ 2 := by
        congr 1; refine lintegral_congr fun z => ?_
        rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top eNorm_ne_top (aw_ne_top s z)),
          lintegral_sub_right_eq_self (fun ν => W ν * ‖U ν‖ₑ ^ 2) z]
    _ = 2 ^ s.natAbs * M ^ 2 * ∫⁻ ν, W ν * ‖U ν‖ₑ ^ 2 := by
        rw [lintegral_mul_const (f := fun z => ‖k z‖ₑ * aw s z) _ (hke.mul (measurable_aw s))]
        ring

end MathlibExt.Analysis.Scattering.NegSobMultiplier3D
