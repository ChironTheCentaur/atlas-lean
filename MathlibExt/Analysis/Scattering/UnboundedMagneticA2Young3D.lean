/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Young's inequality into `L³` (A² representation, kill test K1)

For `k, f ≥ 0` on `ℝ³` and `1/q + 1/r = 4/3`, `q, r ∈ [1, 3]`:
`∫ (∫ k(x − y) f(y) dy)³ dx ≤ (∫ kᵠ)^{3/q} (∫ fʳ)^{3/r}`,
by the three-factor Hölder inequality `k f = (kᵠ fʳ)^{1/3} (kᵠ)^{1/q − 1/3} (fʳ)^{1/r − 1/3}` and
Tonelli.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D

open MeasureTheory

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open scoped ENNReal

/-- The pointwise factorisation behind Young's inequality. -/
theorem young_factor (k f : ℝ≥0∞) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hq3 : q ≤ 3) (hr3 : r ≤ 3) :
    k * f = (k ^ q * f ^ r) ^ (1 / 3 : ℝ) * (k ^ q) ^ (1 / q - 1 / 3) *
      (f ^ r) ^ (1 / r - 1 / 3) := by
  have ha : 0 ≤ 1 / q - 1 / 3 := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hq hq3
  have hb : 0 ≤ 1 / r - 1 / 3 := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hr hr3
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  have e1 : k = k ^ (q * (1 / 3)) * k ^ (q * (1 / q - 1 / 3)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hq.le ha)]
    rw [show q * (1 / 3) + q * (1 / q - 1 / 3) = 1 by field_simp; ring, ENNReal.rpow_one]
  have e2 : f = f ^ (r * (1 / 3)) * f ^ (r * (1 / r - 1 / 3)) := by
    rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (mul_nonneg hr.le hb)]
    rw [show r * (1 / 3) + r * (1 / r - 1 / 3) = 1 by field_simp; ring, ENNReal.rpow_one]
  conv_lhs => rw [e1, e2]
  ring

/-- **Young's inequality into `L³`** (nonnegative functions on `ℝ³`). -/
theorem lintegral_conv_cube_le {k f : R3 → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {q r : ℝ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hq3 : q ≤ 3) (hr3 : r ≤ 3)
    (hqr : 1 / q + 1 / r = 4 / 3) :
    ∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (3 : ℝ) ≤
      (∫⁻ z, k z ^ q) ^ (3 / q) * (∫⁻ z, f z ^ r) ^ (3 / r) := by
  have hq : 0 < q := by linarith
  have hr : 0 < r := by linarith
  have ha : 0 ≤ 1 / q - 1 / 3 := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hq hq3
  have hb : 0 ≤ 1 / r - 1 / 3 := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hr hr3
  set Iq := ∫⁻ z, k z ^ q
  set Ir := ∫⁻ z, f z ^ r
  have hkx : ∀ x : R3, Measurable fun y : R3 => k (x - y) := fun x =>
    hk.comp (measurable_const.sub measurable_id)
  -- the inner Hölder step
  have hin : ∀ x : R3, ∫⁻ y, k (x - y) * f y ≤
      (∫⁻ y, k (x - y) ^ q * f y ^ r) ^ (1 / 3 : ℝ) * Iq ^ (1 / q - 1 / 3) *
        Ir ^ (1 / r - 1 / 3) := by
    intro x
    have hprod := ENNReal.lintegral_prod_norm_pow_le (μ := volume) (Finset.univ : Finset (Fin 3))
      (f := ![fun y => k (x - y) ^ q * f y ^ r, fun y => k (x - y) ^ q, fun y => f y ^ r])
      (p := ![1 / 3, 1 / q - 1 / 3, 1 / r - 1 / 3])
      (fun i _ => by
        fin_cases i
        · exact (((hkx x).pow_const q).mul (hf.pow_const r)).aemeasurable
        · exact ((hkx x).pow_const q).aemeasurable
        · exact (hf.pow_const r).aemeasurable)
      (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; linarith)
      (fun i _ => by
        fin_cases i
        · show (0 : ℝ) ≤ 1 / 3; norm_num
        · exact ha
        · exact hb)
    simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hprod
    have hIq : ∫⁻ y, k (x - y) ^ q = Iq := lintegral_sub_left_eq_self (fun z => k z ^ q) x
    rw [hIq] at hprod
    calc ∫⁻ y, k (x - y) * f y
        = ∫⁻ y, (k (x - y) ^ q * f y ^ r) ^ (1 / 3 : ℝ) * (k (x - y) ^ q) ^ (1 / q - 1 / 3) *
            (f y ^ r) ^ (1 / r - 1 / 3) :=
          lintegral_congr fun y => young_factor _ _ hq hr hq3 hr3
      _ ≤ _ := hprod
  -- cube and integrate
  have hcube : ∀ x : R3, (∫⁻ y, k (x - y) * f y) ^ (3 : ℝ) ≤
      (∫⁻ y, k (x - y) ^ q * f y ^ r) * (Iq ^ (3 / q - 1) * Ir ^ (3 / r - 1)) := by
    intro x
    refine (ENNReal.rpow_le_rpow (hin x) (by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    rw [show (1 / 3 : ℝ) * 3 = 1 by norm_num, ENNReal.rpow_one,
      show (1 / q - 1 / 3) * 3 = 3 / q - 1 by ring, show (1 / r - 1 / 3) * 3 = 3 / r - 1 by ring]
    ring
  calc ∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (3 : ℝ)
      ≤ ∫⁻ x, (∫⁻ y, k (x - y) ^ q * f y ^ r) * (Iq ^ (3 / q - 1) * Ir ^ (3 / r - 1)) :=
        lintegral_mono hcube
    _ = (∫⁻ x, ∫⁻ y, k (x - y) ^ q * f y ^ r) * (Iq ^ (3 / q - 1) * Ir ^ (3 / r - 1)) := by
        rw [lintegral_mul_const]
        exact Measurable.lintegral_prod_right
          (((hk.comp measurable_sub).pow_const q).mul ((hf.comp measurable_snd).pow_const r))
    _ = (Iq * Ir) * (Iq ^ (3 / q - 1) * Ir ^ (3 / r - 1)) := by
        congr 1
        rw [lintegral_lintegral_swap
          ((((hk.comp measurable_sub).pow_const q).mul
            ((hf.comp measurable_snd).pow_const r)).aemeasurable)]
        have e : ∀ y : R3, ∫⁻ x, k (x - y) ^ q * f y ^ r = Iq * f y ^ r := fun y => by
          rw [lintegral_mul_const _ (by fun_prop : Measurable fun x : R3 => k (x - y) ^ q)]
          congr 1
          exact lintegral_sub_right_eq_self (fun z => k z ^ q) y
        simp_rw [e]
        rw [lintegral_const_mul _ (hf.pow_const r)]
    _ = Iq ^ (3 / q) * Ir ^ (3 / r) := by
        have h1 : Iq * Iq ^ (3 / q - 1) = Iq ^ (3 / q) := by
          have := ENNReal.rpow_add_of_nonneg (x := Iq) 1 (3 / q - 1) zero_le_one
            (sub_nonneg.2 ((one_le_div hq).2 hq3))
          rw [ENNReal.rpow_one] at this; rw [← this]; congr 1; ring
        have h2 : Ir * Ir ^ (3 / r - 1) = Ir ^ (3 / r) := by
          have := ENNReal.rpow_add_of_nonneg (x := Ir) 1 (3 / r - 1) zero_le_one
            (sub_nonneg.2 ((one_le_div hr).2 hr3))
          rw [ENNReal.rpow_one] at this; rw [← this]; congr 1; ring
        rw [← h1, ← h2]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D
