/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

/-!
# Unbounded magnetic stability, MS2 tail: dyadic frequency pieces against the Slobodeckij norm

No Besov space and no Littlewood–Paley comparison theorem. For a mean-zero kernel `k`,
`(k ∗ A)(x) = ∫ k(y) (A(x - y) - A(x)) dy`; pointwise Hölder `(3/2, 3)` against `|y|^{3+3s}` and
Tonelli give `‖k ∗ A‖₃ ≤ W(k)^{2/3} D_s(A)^{1/3}` (`eLpNorm_conv_le_slob`), with
`W(k) = ∫ |k|^{3/2} |y|^{(3+3s)/2}` and `D_s` the double integral of `slobNorm`. Dilating,
`W(k_N) = N^{-3s/2} W(k)` (`kerW_kerDil`), and `W < ∞` for Schwartz `k` (`kerW_lt_top`).

The cut-off: `lpBump` (smooth, `1` on `‖ξ‖ ≤ 1`, `0` on `‖ξ‖ ≥ 2`), `lpLow N A = A_{≤N}`
(`= lpKer N ∗ A`, `lpLow_eq_conv`; continuous), dyadic pieces `lpPiece N A` with multiplier
`d(ξ/N)`, `d(η) = b(η) - b(2η)` (`bumpF_telescope`), each with
`‖lpPiece N A‖₃ ≤ W^{2/3} N^{-s} D_s(A)^{1/3}` (`eLpNorm_lpPiece_le`).

`slobD` here is literally the double integral of MS0's `slobNorm` (and of MS3's `slobD`).
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal SchwartzMap ContDiff

namespace MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The Slobodeckij double integral of `slobNorm`. -/
def slobD (s : ℝ) (f : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * s)

/-- The kernel weight `∫ |k|^{3/2} |y|^{(3+3s)/2}`. -/
def kerW (s : ℝ) (k : R3 → ℂ) : ℝ≥0∞ :=
  ∫⁻ y, ‖k y‖ₑ ^ (3 / 2 : ℝ) * ‖y‖ₑ ^ ((3 + 3 * s) / 2)

theorem enorm_integral_le_of_mean_zero {s : ℝ} (hs : -1 < s) {k A : R3 → ℂ} (hk : Integrable k)
    (hk0 : ∫ y, k y = 0) (hA : AEStronglyMeasurable A volume) (x : R3) :
    ‖∫ y, k y * A (x - y)‖ₑ ≤ kerW s k ^ (2 / 3 : ℝ) *
      (∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
  by_cases hI : Integrable (fun y => k y * A (x - y))
  · have heq : ∫ y, k y * A (x - y) = ∫ y, k y * (A (x - y) - A x) := by
      have h2 : Integrable (fun y => k y * A x) := hk.mul_const _
      simp_rw [mul_sub]
      rw [integral_sub hI h2, integral_mul_const, hk0, zero_mul, sub_zero]
    rw [heq]
    have hAx : AEMeasurable (fun y => A (x - y)) volume :=
      (hA.comp_measurePreserving ((volume : Measure R3).measurePreserving_sub_left x)).aemeasurable
    have hy0 : ∀ᵐ y ∂(volume : Measure R3), y ≠ 0 := by
      have : (volume : Measure R3) {0} = 0 := measure_singleton 0
      exact measure_eq_zero_iff_ae_notMem.1 this
    calc ‖∫ y, k y * (A (x - y) - A x)‖ₑ
        ≤ ∫⁻ y, ‖k y * (A (x - y) - A x)‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, (‖k y‖ₑ * ‖y‖ₑ ^ (1 + s)) * (‖A (x - y) - A x‖ₑ / ‖y‖ₑ ^ (1 + s)) := by
          refine lintegral_congr_ae (hy0.mono fun y hy => ?_)
          have h1 : ‖y‖ₑ ^ (1 + s) ≠ 0 := by
            have : ‖y‖ₑ ≠ 0 := by simpa using hy
            exact (ENNReal.rpow_pos (pos_iff_ne_zero.2 this) eNorm_ne_top).ne'
          have h2 : ‖y‖ₑ ^ (1 + s) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) eNorm_ne_top
          simp only []
          rw [eNorm_mul, mul_assoc, ENNReal.mul_div_cancel h1 h2]
      _ ≤ (∫⁻ y, (‖k y‖ₑ * ‖y‖ₑ ^ (1 + s)) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) *
          (∫⁻ y, (‖A (x - y) - A x‖ₑ / ‖y‖ₑ ^ (1 + s)) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
          refine ENNReal.lintegral_mul_le_Lp_mul_Lq _ ⟨by norm_num, by norm_num, by norm_num⟩ ?_ ?_
          · exact hk.aestronglyMeasurable.eNorm.mul (by fun_prop)
          · exact ((hAx.sub aemeasurable_const).eNorm).div (by fun_prop)
      _ = _ := by
          congr 1
          · rw [show (1 / (3 / 2) : ℝ) = 2 / 3 by norm_num, kerW]
            congr 2; funext y
            rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
            congr 2; ring
          · congr 2; funext y
            rw [ENNReal.div_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
            congr 2; ring
  · rw [integral_undef hI]; simp

theorem aestronglyMeasurable_conv {k A : R3 → ℂ} (hk : AEStronglyMeasurable k volume)
    (hA : AEStronglyMeasurable A volume) :
    AEStronglyMeasurable (fun x => ∫ y, k y * A (x - y)) volume := by
  have h1 : AEStronglyMeasurable (fun p : R3 × R3 => k p.2) (volume.prod volume) :=
    hk.comp_snd
  have h2 : AEStronglyMeasurable (fun p : R3 × R3 => A (p.1 - p.2)) (volume.prod volume) :=
    hA.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
  exact (h1.mul h2).integral_prod_right'

theorem lintegral_shift_slob (s : ℝ) (A : R3 → ℂ) :
    ∫⁻ x, ∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s) = slobD s A := by
  unfold slobD
  congr 1; funext x
  have := lintegral_sub_left_eq_self
    (fun z => ‖A z - A x‖ₑ ^ (3 : ℝ) / ‖x - z‖ₑ ^ (3 + 3 * s)) x (μ := (volume : Measure R3))
  simp only [sub_sub_cancel] at this
  rw [this]
  congr 1; funext y
  rw [eNorm_sub_rev (A y)]

/-- **DS1 (kill test).** For a mean-zero integrable kernel `k`,
`‖k ∗ A‖₃ ≤ W(k)^{2/3} · D(A)^{1/3}` with `D` the Slobodeckij double integral. -/
theorem eLpNorm_conv_le_slob {s : ℝ} (hs : -1 < s) {k A : R3 → ℂ} (hk : Integrable k)
    (hk0 : ∫ y, k y = 0) (hW : kerW s k ≠ ⊤) (hA : AEStronglyMeasurable A volume) :
    eLpNorm (fun x => ∫ y, k y * A (x - y)) 3 volume ≤
      kerW s k ^ (2 / 3 : ℝ) * slobD s A ^ (1 / 3 : ℝ) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (aestronglyMeasurable_conv hk.aestronglyMeasurable hA)]
  simp only [show (3 : ℝ≥0∞).toReal = 3 by norm_num]
  have hpt := enorm_integral_le_of_mean_zero hs hk hk0 hA
  calc (∫⁻ x, ‖∫ y, k y * A (x - y)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      ≤ (∫⁻ x, kerW s k ^ (2 : ℝ) *
          ∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
        gcongr with x
        calc ‖∫ y, k y * A (x - y)‖ₑ ^ (3 : ℝ)
            ≤ (kerW s k ^ (2 / 3 : ℝ) * (∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) /
                ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
              ENNReal.rpow_le_rpow (hpt x) (by norm_num)
          _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul]
              norm_num
    _ = (kerW s k ^ (2 : ℝ) * slobD s A) ^ (1 / 3 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hW),
          lintegral_shift_slob]
    _ = _ := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num

/-- Young, `‖k ∗ A‖₃ ≤ ‖k‖₁ ‖A‖₃`, by the same pointwise Hölder. -/
theorem eLpNorm_conv_le_young {k A : R3 → ℂ} (hk : Integrable k)
    (hA : AEStronglyMeasurable A volume) :
    eLpNorm (fun x => ∫ y, k y * A (x - y)) 3 volume ≤
      (∫⁻ y, ‖k y‖ₑ) * eLpNorm A 3 volume := by
  set N := ∫⁻ y, ‖k y‖ₑ
  have hN : N ≠ ⊤ := hk.2.ne
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (aestronglyMeasurable_conv hk.aestronglyMeasurable hA),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hA]
  simp only [show (3 : ℝ≥0∞).toReal = 3 by norm_num]
  have hAx : ∀ x, AEMeasurable (fun y => A (x - y)) volume := fun x =>
    (hA.comp_measurePreserving ((volume : Measure R3).measurePreserving_sub_left x)).aemeasurable
  have hpt : ∀ x, ‖∫ y, k y * A (x - y)‖ₑ ^ (3 : ℝ) ≤
      N ^ (2 : ℝ) * ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (3 : ℝ) := by
    intro x
    have h1 : ‖∫ y, k y * A (x - y)‖ₑ ≤ ∫⁻ y, ‖k y‖ₑ ^ (2 / 3 : ℝ) *
        (‖k y‖ₑ ^ (1 / 3 : ℝ) * ‖A (x - y)‖ₑ) := by
      refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
      congr 1; funext y
      rw [eNorm_mul, ← mul_assoc, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
      norm_num
    have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure R3)
      (⟨by norm_num, by norm_num, by norm_num⟩ : (3 / 2 : ℝ).HolderConjugate 3)
      (f := fun y => ‖k y‖ₑ ^ (2 / 3 : ℝ))
      (g := fun y => ‖k y‖ₑ ^ (1 / 3 : ℝ) * ‖A (x - y)‖ₑ)
      (hk.aestronglyMeasurable.eNorm.pow_const _)
      ((hk.aestronglyMeasurable.eNorm.pow_const _).mul (hAx x).eNorm)
    have e1 : ∫⁻ y, (‖k y‖ₑ ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) = N := by
      congr 1; funext y; rw [← ENNReal.rpow_mul]; norm_num
    have e2 : ∫⁻ y, (‖k y‖ₑ ^ (1 / 3 : ℝ) * ‖A (x - y)‖ₑ) ^ (3 : ℝ) =
        ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (3 : ℝ) := by
      congr 1; funext y
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    rw [e1, e2] at h2
    calc ‖∫ y, k y * A (x - y)‖ₑ ^ (3 : ℝ)
        ≤ (N ^ (1 / (3 / 2) : ℝ) * (∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)) ^
          (3 : ℝ) := ENNReal.rpow_le_rpow (h1.trans h2) (by norm_num)
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
            ← ENNReal.rpow_mul]
          norm_num
  have hT : ∫⁻ x, ∫⁻ y, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (3 : ℝ) =
      N * ∫⁻ z, ‖A z‖ₑ ^ (3 : ℝ) := by
    rw [lintegral_lintegral_swap]
    · have hy : ∀ y, ∫⁻ x, ‖k y‖ₑ * ‖A (x - y)‖ₑ ^ (3 : ℝ) =
          ‖k y‖ₑ * ∫⁻ z, ‖A z‖ₑ ^ (3 : ℝ) := fun y => by
        rw [lintegral_const_mul' _ _ eNorm_ne_top,
          lintegral_sub_right_eq_self (fun z => ‖A z‖ₑ ^ (3 : ℝ)) y]
      simp_rw [hy]
      exact lintegral_mul_const'' _ hk.aestronglyMeasurable.eNorm
    · exact (hk.aestronglyMeasurable.comp_snd.eNorm).mul
        ((hA.comp_quasiMeasurePreserving
          (quasiMeasurePreserving_sub volume volume)).eNorm.pow_const _)
  calc (∫⁻ x, ‖∫ y, k y * A (x - y)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      ≤ (N ^ (2 : ℝ) * (N * ∫⁻ z, ‖A z‖ₑ ^ (3 : ℝ))) ^ (1 / 3 : ℝ) := by
        rw [← hT, ← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hN)]
        gcongr with x; exact hpt x
    _ = _ := by
        rw [← mul_assoc]
        nth_rewrite 2 [← ENNReal.rpow_one N]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num),
          ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

theorem lintegral_comp_smul_pos {r : ℝ} (hr : 0 < r) (f : R3 → ℝ≥0∞) :
    ∫⁻ y, f (r • y) = ENNReal.ofReal (r ^ 3)⁻¹ * ∫⁻ y, f y := by
  let e : R3 ≃ᵐ R3 := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have h1 : ∫⁻ y, f (r • y) = ∫⁻ y, f y ∂(Measure.map e volume) :=
    (lintegral_map_equiv f e).symm
  rw [h1, show (e : R3 → R3) = (r • ·) from rfl, Measure.map_addHaar_smul _ hr.ne',
    lintegral_smul_measure, finrank_euclideanSpace_fin, abs_of_pos (by positivity)]
  rfl

/-- The `L¹`-normalised dilate `k_λ(y) = λ³ k(λ y)`. -/
def kerDil (lam : ℝ) (k : R3 → ℂ) : R3 → ℂ := fun y => ((lam ^ 3 : ℝ) : ℂ) * k (lam • y)

/-- **DS2a.** `W(k_λ) = λ^{-3s/2} W(k)`. -/
theorem kerW_kerDil {s lam : ℝ} (hs : -1 < s) (hlam : 0 < lam) (k : R3 → ℂ) :
    kerW s (kerDil lam k) = ENNReal.ofReal (lam ^ (-(3 * s) / 2)) * kerW s k := by
  have hy : ∀ y : R3, ‖kerDil lam k y‖ₑ ^ (3 / 2 : ℝ) * ‖y‖ₑ ^ ((3 + 3 * s) / 2) =
      ENNReal.ofReal (lam ^ (9 / 2 - (3 + 3 * s) / 2 : ℝ)) *
        (‖k (lam • y)‖ₑ ^ (3 / 2 : ℝ) * ‖lam • y‖ₑ ^ ((3 + 3 * s) / 2)) := by
    intro y
    have hl : ‖((lam ^ 3 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (lam ^ 3) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hl2 : ‖lam • y‖ₑ = ENNReal.ofReal lam * ‖y‖ₑ := by
      rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg hlam.le]
    simp only [kerDil]
    rw [eNorm_mul, hl, hl2, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith [hs]),
      ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hlam]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
    have h3 : ENNReal.ofReal (lam ^ (9 / 2 - (3 + 3 * s) / 2 : ℝ)) * ENNReal.ofReal
        (lam ^ ((3 + 3 * s) / 2)) = ENNReal.ofReal (lam ^ ((3 : ℕ) * (3 / 2) : ℝ)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hlam]; norm_num
    calc _ = ENNReal.ofReal (lam ^ ((3 : ℕ) * (3 / 2) : ℝ)) *
          (‖k (lam • y)‖ₑ ^ (3 / 2 : ℝ) * ‖y‖ₑ ^ ((3 + 3 * s) / 2)) := by ring
      _ = _ := by rw [← h3]; ring
  unfold kerW
  simp_rw [hy]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_comp_smul_pos hlam (fun z => ‖k z‖ₑ ^ (3 / 2 : ℝ) * ‖z‖ₑ ^ ((3 + 3 * s) / 2)),
    ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  rw [← Real.rpow_natCast, ← Real.rpow_neg hlam.le, ← Real.rpow_add hlam]
  congr 1; push_cast; ring

/-- **DS2b.** A Schwartz kernel has finite weight `W(k)` (for `-1 ≤ s ≤ 1`). -/
theorem kerW_lt_top {s : ℝ} (hs0 : -1 ≤ s) (hs1 : s ≤ 1) (f : 𝓢(R3, ℂ)) : kerW s f < ⊤ := by
  set C := 2 ^ 6 * (Finset.Iic ((6 : ℕ), (0 : ℕ))).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f
  have hC : 0 ≤ C := by positivity
  have hb : ∀ x, (1 + ‖x‖) ^ (6 : ℕ) * ‖f x‖ ≤ C := fun x => by
    have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := ((6 : ℕ), (0 : ℕ)))
      (k := 6) (n := 0) le_rfl le_rfl f x
    rwa [norm_iteratedFDeriv_zero] at this
  set e := (3 + 3 * s) / 2
  have he0 : 0 ≤ e := by simp only [e]; linarith
  have he3 : e ≤ 3 := by simp only [e]; linarith
  have hpt : ∀ x : R3, ‖f x‖ₑ ^ (3 / 2 : ℝ) * ‖x‖ₑ ^ e ≤
      ENNReal.ofReal (C ^ (3 / 2 : ℝ)) * ENNReal.ofReal ((1 + ‖x‖) ^ (-(6 : ℝ))) := by
    intro x
    have hJ : 1 ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hJ0 : 0 < 1 + ‖x‖ := by linarith
    rw [← ofReal_norm, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) he0, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h1 : ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-(6 : ℝ)) := by
      rw [Real.rpow_neg hJ0.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
      exact_mod_cast hb x
    have h2 : ‖f x‖ ^ (3 / 2 : ℝ) ≤ C ^ (3 / 2 : ℝ) * (1 + ‖x‖) ^ (-(9 : ℝ)) := by
      calc ‖f x‖ ^ (3 / 2 : ℝ) ≤ (C * (1 + ‖x‖) ^ (-(6 : ℝ))) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) h1 (by norm_num)
        _ = _ := by
            rw [Real.mul_rpow hC (by positivity), ← Real.rpow_mul hJ0.le]; norm_num
    have h3 : ‖x‖ ^ e ≤ (1 + ‖x‖) ^ (3 : ℝ) :=
      (Real.rpow_le_rpow (norm_nonneg _) (by linarith) he0).trans
        (Real.rpow_le_rpow_of_exponent_le hJ he3)
    calc ‖f x‖ ^ (3 / 2 : ℝ) * ‖x‖ ^ e
        ≤ (C ^ (3 / 2 : ℝ) * (1 + ‖x‖) ^ (-(9 : ℝ))) * (1 + ‖x‖) ^ (3 : ℝ) :=
          mul_le_mul h2 h3 (by positivity) (by positivity)
      _ = _ := by
          rw [mul_assoc, ← Real.rpow_add hJ0]; norm_num
  calc kerW s f ≤ ∫⁻ x, ENNReal.ofReal (C ^ (3 / 2 : ℝ)) *
        ENNReal.ofReal ((1 + ‖x‖) ^ (-(6 : ℝ))) := lintegral_mono hpt
    _ = ENNReal.ofReal (C ^ (3 / 2 : ℝ)) * ∫⁻ x : R3, ENNReal.ofReal ((1 + ‖x‖) ^ (-(6 : ℝ))) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (finite_integral_one_add_norm (by rw [finrank_euclideanSpace_fin]; norm_num))

/-- The phase `e^{2πit}`. -/
def phase (t : ℝ) : ℂ := Complex.exp (↑(2 * Real.pi * t) * Complex.I)

theorem norm_phase (t : ℝ) : ‖phase t‖ = 1 := by
  rw [phase, Complex.norm_exp_ofReal_mul_I]

theorem phase_add (a b : ℝ) : phase (a + b) = phase a * phase b := by
  simp only [phase, ← Complex.exp_add]; congr 1; push_cast; ring

theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

open FourierTransform in
theorem fourierInv_eq_phase (f : R3 → ℂ) (w : R3) :
    𝓕⁻ f w = ∫ v, phase (inner ℝ v w) * f v := by
  rw [Real.fourierInv_eq']; rfl

open FourierTransform in
theorem fourier_eq_phase (f : R3 → ℂ) (w : R3) :
    𝓕 f w = ∫ v, phase (-inner ℝ v w) * f v := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp only [phase, smul_eq_mul]; congr 2; push_cast; ring

theorem integral_comp_smul_three {N : ℝ} (hN : 0 < N) (g : R3 → ℂ) :
    ∫ x, g (N • x) = ((N ^ 3)⁻¹ : ℝ) • ∫ ξ, g ξ := by
  have := Measure.integral_comp_smul (μ := (volume : Measure R3)) g N
  rw [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at this
  exact this

open FourierTransform in
/-- The dilated inverse transform: `∫ e(⟪ξ,w⟫) m(N⁻¹ξ) dξ = k_N(w)` with `k = 𝓕⁻ m`. -/
theorem integral_phase_dil {N : ℝ} (hN : 0 < N) (m : R3 → ℂ) (w : R3) :
    ∫ ξ, phase (inner ℝ ξ w) * m (N⁻¹ • ξ) = kerDil N (𝓕⁻ m) w := by
  have h := integral_comp_smul_three hN (fun ξ => phase (inner ℝ ξ w) * m (N⁻¹ • ξ))
  have hc : ∀ x : R3, N⁻¹ • N • x = x := fun x => by
    rw [smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
  have h' : ∫ x, phase (N * inner ℝ x w) * m x =
      ((N ^ 3)⁻¹ : ℝ) • ∫ ξ, phase (inner ℝ ξ w) * m (N⁻¹ • ξ) := by
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [hc, real_inner_smul_left]
  have h3 : ∫ v, phase (inner ℝ v (N • w)) * m v = ∫ x, phase (N * inner ℝ x w) * m x := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [real_inner_smul_right]
  rw [kerDil, fourierInv_eq_phase, h3, h', ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

open FourierTransform in
/-- **DS3.** A smooth frequency cut is a convolution:
`𝓕⁻(m(N⁻¹·) 𝓕A)(x) = ∫ k_N(y) A(x - y) dy`, `k = 𝓕⁻ m`. -/
theorem fourierInv_mul_fourier_eq_conv {N : ℝ} (hN : 0 < N) {m A : R3 → ℂ} (hm : Integrable m)
    (hA : Integrable A) (x : R3) :
    𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ) x = ∫ y, kerDil N (𝓕⁻ m) y * A (x - y) := by
  have hmN : Integrable (fun ξ : R3 => m (N⁻¹ • ξ)) :=
    hm.comp_smul (inv_ne_zero hN.ne')
  set F : R3 → R3 → ℂ := fun ξ z =>
    (phase (inner ℝ ξ x) * m (N⁻¹ • ξ)) * (phase (-inner ℝ z ξ) * A z)
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine (hmN.norm.mul_prod hA.norm).mono' ?_ (Filter.Eventually.of_forall fun p => ?_)
    · refine (((continuous_phase.comp (by fun_prop)).aestronglyMeasurable).mul
        (hmN.aestronglyMeasurable.comp_fst)).mul ?_
      exact ((continuous_phase.comp (by fun_prop)).aestronglyMeasurable).mul
        hA.aestronglyMeasurable.comp_snd
    · simp only [Function.uncurry, F, norm_mul, norm_phase, one_mul]
      exact le_rfl
  calc 𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ) x
      = ∫ ξ, ∫ z, F ξ z := by
        rw [fourierInv_eq_phase]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [F, fourier_eq_phase]
        rw [← integral_const_mul, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only; ring
    _ = ∫ z, ∫ ξ, F ξ z := integral_integral_swap hF
    _ = ∫ z, kerDil N (𝓕⁻ m) (x - z) * A z := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        change ∫ ξ, F ξ z = kerDil N (𝓕⁻ m) (x - z) * A z
        rw [← integral_phase_dil hN m (x - z), ← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [F, inner_sub_right, real_inner_comm z ξ]
        rw [sub_eq_add_neg, phase_add]
        ring
    _ = _ := by
        have := integral_sub_left_eq_self (fun y => kerDil N (𝓕⁻ m) y * A (x - y))
          (μ := (volume : Measure R3)) x
        simp only [sub_sub_cancel] at this
        exact this

section Bump

/-- The radial bump behind `lpBump`: `1` on `‖ξ‖ ≤ 1`, `0` on `‖ξ‖ ≥ 2`. -/
def lpBumpR : ContDiffBump (0 : R3) := ⟨1, 2, one_pos, one_lt_two⟩

/-- `lpBump` as a function. -/
def bumpF (ξ : R3) : ℂ := ((lpBumpR ξ : ℝ) : ℂ)

theorem contDiff_bumpF : ContDiff ℝ ∞ bumpF :=
  Complex.ofRealCLM.contDiff.comp lpBumpR.contDiff

theorem hasCompactSupport_bumpF : HasCompactSupport bumpF :=
  lpBumpR.hasCompactSupport.comp_left Complex.ofReal_zero

theorem bumpF_eq_zero {ξ : R3} (h : 2 ≤ ‖ξ‖) : bumpF ξ = 0 := by
  rw [bumpF, lpBumpR.zero_of_le_dist (by simpa [lpBumpR, dist_zero_right] using h),
    Complex.ofReal_zero]

theorem bumpF_eq_one {ξ : R3} (h : ‖ξ‖ ≤ 1) : bumpF ξ = 1 := by
  rw [bumpF, lpBumpR.one_of_mem_closedBall (by simpa [lpBumpR] using h), Complex.ofReal_one]

theorem norm_bumpF_le (ξ : R3) : ‖bumpF ξ‖ ≤ 1 := by
  rw [bumpF, Complex.norm_real, Real.norm_of_nonneg lpBumpR.nonneg]; exact lpBumpR.le_one

theorem bumpF_im (ξ : R3) : (bumpF ξ).im = 0 := Complex.ofReal_im _

/-- **`lpBump`**: the smooth cut-off of the frequency cut `A_{≤N}`, as a Schwartz function. -/
def lpBump : 𝓢(R3, ℂ) := hasCompactSupport_bumpF.toSchwartzMap contDiff_bumpF

theorem lpBump_apply (ξ : R3) : lpBump ξ = bumpF ξ := rfl

/-- The dyadic piece `d(η) = b(η) - b(2η)`. -/
def dBumpF (ξ : R3) : ℂ := bumpF ξ - bumpF ((2 : ℝ) • ξ)

theorem contDiff_dBumpF : ContDiff ℝ ∞ dBumpF :=
  contDiff_bumpF.sub (contDiff_bumpF.comp (contDiff_const_smul _))

theorem dBumpF_eq_zero {ξ : R3} (h : 2 ≤ ‖ξ‖) : dBumpF ξ = 0 := by
  have h2 : 2 ≤ ‖(2 : ℝ) • ξ‖ := by
    rw [norm_smul, Real.norm_two]; linarith [norm_nonneg ξ]
  rw [dBumpF, bumpF_eq_zero h, bumpF_eq_zero h2, sub_zero]

theorem hasCompactSupport_dBumpF : HasCompactSupport dBumpF := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : R3) 2) fun ξ hξ => ?_
  refine dBumpF_eq_zero ?_
  simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hξ
  exact hξ.le

/-- The dyadic piece as a Schwartz function. -/
def dBump : 𝓢(R3, ℂ) := hasCompactSupport_dBumpF.toSchwartzMap contDiff_dBumpF

theorem dBump_apply (ξ : R3) : dBump ξ = dBumpF ξ := rfl

theorem dBumpF_zero : dBumpF 0 = 0 := by simp [dBumpF]

open FourierTransform in
/-- `∫ 𝓕⁻ f = f 0` for Schwartz `f`. -/
theorem integral_fourierInv_schwartz (f : 𝓢(R3, ℂ)) : ∫ y, 𝓕⁻ (f : R3 → ℂ) y = f 0 := by
  have h0 : (𝓕 (𝓕⁻ f : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ)) = f := FourierTransform.fourier_fourierInv_eq f
  have h : (𝓕 (𝓕⁻ f : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ)) 0 = f 0 := by rw [h0]
  rw [← h, SchwartzMap.fourier_coe, fourier_eq_phase, SchwartzMap.fourierInv_coe]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
  simp [phase]

open FourierTransform in
/-- The dyadic kernel has mean zero. -/
theorem integral_kerDil_dBump {N : ℝ} (hN : 0 < N) :
    ∫ y, kerDil N (𝓕⁻ (dBump : R3 → ℂ)) y = 0 := by
  simp only [kerDil]
  rw [integral_const_mul]
  have h := integral_comp_smul_three hN (𝓕⁻ (dBump : R3 → ℂ))
  rw [h, integral_fourierInv_schwartz, dBump_apply, dBumpF_zero, smul_zero, mul_zero]

/-- The dilates of `b` telescope: `b(2^{-K}ξ) = b(ξ) + Σ_{k<K} d(2^{-(k+1)}ξ)`. -/
theorem bumpF_telescope (K : ℕ) (ξ : R3) :
    bumpF (((2 : ℝ) ^ K)⁻¹ • ξ) =
      bumpF ξ + ∑ k ∈ Finset.range K, dBumpF (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) := by
  have hstep : ∀ k : ℕ, dBumpF (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) =
      bumpF (((2 : ℝ) ^ (k + 1))⁻¹ • ξ) - bumpF (((2 : ℝ) ^ k)⁻¹ • ξ) := by
    intro k
    rw [dBumpF, smul_smul]
    congr 3
    rw [pow_succ]; field_simp
  simp_rw [hstep]
  rw [Finset.sum_range_sub (fun k => bumpF (((2 : ℝ) ^ k)⁻¹ • ξ))]
  simp

end Bump

section Pieces

open FourierTransform

/-- **`lpLow N A = A_{≤N}`**: the smooth frequency cut at `N`. -/
def lpLow (N : ℝ) (A : R3 → ℂ) : R3 → ℂ := 𝓕⁻ (fun ξ => bumpF (N⁻¹ • ξ) * 𝓕 A ξ)

/-- The kernel of `lpLow N`: `lpKer N z = N³ (𝓕⁻ lpBump)(N z)`. -/
def lpKer (N : ℝ) : R3 → ℂ := kerDil N (𝓕⁻ (lpBump : R3 → ℂ))

/-- A frequency piece `m(N⁻¹ξ) 𝓕A(ξ)` with `m` Schwartz is integrable. -/
theorem integrable_piece {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ) := by
  have hm : Integrable (fun ξ : R3 => m (N⁻¹ • ξ)) := m.integrable.comp_smul (inv_ne_zero hN.ne')
  refine hm.mul_bdd (c := ∫ v, ‖A v‖) ?_ ?_
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hA).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun ξ => Real.norm_fourier_le_integral_norm A ξ

/-- **`lpLow N A = lpKer N ∗ A`** (asked for by the phase side). -/
theorem lpLow_eq_conv {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (x : R3) :
    lpLow N A x = ∫ z, lpKer N z * A (x - z) :=
  fourierInv_mul_fourier_eq_conv hN lpBump.integrable hA x

/-- `‖lpKer N‖₁ = ‖𝓕⁻ lpBump‖₁ < ∞`, independent of `N`. -/
theorem lintegral_lpKer {N : ℝ} (hN : 0 < N) :
    ∫⁻ z, ‖lpKer N z‖ₑ = ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ := by
  have hl : ‖((N ^ 3 : ℝ) : ℂ)‖ₑ = ENNReal.ofReal (N ^ 3) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  simp only [lpKer, kerDil, eNorm_mul, hl]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_comp_smul_pos hN
    (fun z => ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_mul]

theorem lintegral_fourierInv_lpBump_lt_top : ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ < ⊤ := by
  rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ lpBump : 𝓢(R3, ℂ)).integrable.2

theorem integrable_lpKer {N : ℝ} (hN : 0 < N) : Integrable (lpKer N) := by
  refine ⟨?_, ?_⟩
  · have hc : Continuous (𝓕⁻ (lpBump : R3 → ℂ)) := by
      rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ lpBump : 𝓢(R3, ℂ)).continuous
    exact (continuous_const.mul (hc.comp (continuous_const_smul N))).aestronglyMeasurable
  · rw [HasFiniteIntegral, lintegral_lpKer hN]; exact lintegral_fourierInv_lpBump_lt_top

/-- `lpLow N A` is continuous (Schwartz kernel against `A ∈ L¹`). -/
theorem continuous_lpLow {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Continuous (lpLow N A) := by
  have : lpLow N A = fun x => 𝓕 (fun ξ => bumpF (N⁻¹ • ξ) * 𝓕 A ξ) (-x) :=
    funext fun x => Real.fourierInv_eq_fourier_neg _ x
  rw [this]
  exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) (integrable_piece hN lpBump hA)).comp continuous_neg

/-- `‖A_{≤N}‖₃ ≤ ‖𝓕⁻ lpBump‖₁ ‖A‖₃`. -/
theorem eLpNorm_lpLow_le {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (lpLow N A) 3 volume ≤
      (∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ) * eLpNorm A 3 volume := by
  rw [show lpLow N A = fun x => ∫ z, lpKer N z * A (x - z) from funext (lpLow_eq_conv hN hA),
    ← lintegral_lpKer hN]
  exact eLpNorm_conv_le_young (integrable_lpKer hN) hA.aestronglyMeasurable

/-- The dyadic piece at scale `N`. -/
def lpPiece (N : ℝ) (A : R3 → ℂ) : R3 → ℂ := 𝓕⁻ (fun ξ => dBumpF (N⁻¹ • ξ) * 𝓕 A ξ)

/-- **Piece bound**: `‖P_N A‖₃ ≤ W(𝓕⁻ d)^{2/3} N^{-s} D_s(A)^{1/3}`. -/
theorem eLpNorm_lpPiece_le {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hN : 0 < N) {A : R3 → ℂ}
    (hA : Integrable A) :
    eLpNorm (lpPiece N A) 3 volume ≤
      kerW s (𝓕⁻ (dBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) := by
  set k := 𝓕⁻ (dBump : R3 → ℂ)
  have hk : Integrable k := by
    simp only [k]; rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ dBump : 𝓢(R3, ℂ)).integrable
  have hW : kerW s k < ⊤ := by
    simp only [k]; rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
  have hkN : Integrable (kerDil N k) := by
    have : Integrable (fun y : R3 => k (N • y)) := hk.comp_smul hN.ne'
    exact this.const_mul _
  rw [show lpPiece N A = fun x => ∫ z, kerDil N k z * A (x - z) from
    funext (fourierInv_mul_fourier_eq_conv hN dBump.integrable hA)]
  have hWN : kerW s (kerDil N k) ≠ ⊤ := by
    rw [kerW_kerDil hs0 hN]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne
  refine (eLpNorm_conv_le_slob hs0 hkN (integral_kerDil_dBump hN) hWN
    hA.aestronglyMeasurable).trans (le_of_eq ?_)
  rw [kerW_kerDil hs0 hN, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hN.le,
    show (-(3 * s) / 2 * (2 / 3) : ℝ) = -s by ring, mul_comm (ENNReal.ofReal _)]

end Pieces

end MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
