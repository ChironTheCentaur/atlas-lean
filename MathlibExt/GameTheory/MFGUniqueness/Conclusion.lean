/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib
public import MathlibExt.GameTheory.MFGUniqueness.TimeIdentity

/-!
# Uniqueness for the MFG system from the named regularity hypothesis
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open MathlibExt.Probability.FokkerPlanck MathlibExt.GameTheory.MeanFieldGameSystem

namespace MathlibExt.GameTheory.MFGUniqueness

variable {d : ℕ}
variable {F G : (Fin d → ℝ) → ProbabilityMeasure (Fin d → ℝ) → ℝ} {m₀ : (Fin d → ℝ) → ℝ} {T : ℝ}

/-- Densities of a classical solution: integrable, total mass `1`, and integrals against `μ t`
are integrals against `m(·, t) dx`. -/
theorem sol_density {u m : (Fin d → ℝ) → ℝ → ℝ} {μ : ℝ → ProbabilityMeasure (Fin d → ℝ)}
    (h : IsMFGClassicalSolution F G m₀ T u m μ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    Integrable (fun x => m x t) ∧ ∫ x, m x t = 1 ∧
      ∀ g : (Fin d → ℝ) → ℝ, ∫ x, g x ∂(μ t : Measure (Fin d → ℝ)) = ∫ x, m x t * g x := by
  obtain ⟨hnn, hμ, -⟩ := h.2.2.2.2.1 t ht
  have hc : Continuous fun x => m x t := continuous_of_continuousOn_prod h.2.1 ht
  have hmeas : Measurable fun x => ENNReal.ofReal (m x t) :=
    ENNReal.measurable_ofReal.comp hc.measurable
  have hlin : ∫⁻ x, ENNReal.ofReal (m x t) = 1 := by
    have := congrArg (fun ν : Measure (Fin d → ℝ) => ν univ) hμ
    simp only [measure_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
    exact this.symm
  have hint : Integrable (fun x => m x t) := by
    refine ⟨hc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlin]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn) hc.aestronglyMeasurable,
      hlin, ENNReal.toReal_one]
  · intro g
    rw [hμ, integral_withDensity_eq_integral_toReal_smul hmeas
      (Eventually.of_forall fun x => ENNReal.ofReal_lt_top) g]
    simp_rw [ENNReal.toReal_ofReal (hnn _), smul_eq_mul]


/-- The cutoff error term of `energyRHS` for the coordinate `i`. -/
noncomputable def errTerm (χ U1 U2 M1 M2 : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  (M1 x - M2 x) * (2 * pderiv i χ x * (pderiv i U1 x - pderiv i U2 x) +
    pderiv i (pderiv i χ) x * (U1 x - U2 x)) -
  pderiv i χ x * (U1 x - U2 x) * (pderiv i U1 x * M1 x - pderiv i U2 x * M2 x)

theorem energyRHS_eq (χ U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    energyRHS χ U1 U2 M1 M2 F1 F2 x =
      -(χ x * ((M1 x - M2 x) * (F1 x - F2 x))) -
        χ x * ∑ i, (M1 x + M2 x) / 2 * (pderiv i U1 x - pderiv i U2 x) ^ 2 +
        ∑ i, errTerm χ U1 U2 M1 M2 i x := by
  rw [energyRHS, Finset.mul_sum]
  rw [Finset.sum_congr rfl (g := fun i => -(χ x * ((M1 x + M2 x) / 2 *
      (pderiv i U1 x - pderiv i U2 x) ^ 2)) + errTerm χ U1 U2 M1 M2 i x)
    (fun i _ => by rw [errTerm]; ring), Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

theorem abs_errTerm_le {n w dw al be a b M1 M2 α β B : ℝ} (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hn : n = M1 - M2) (hw : |w| ≤ 2 * B) (hdw : |dw| ≤ 2 * B) (ha : |a| ≤ B) (hb : |b| ≤ B)
    (hal : |al| ≤ α) (hbe : |be| ≤ β) :
    |n * (2 * al * dw + be * w) - al * w * (a * M1 - b * M2)| ≤
      (M1 + M2) * (4 * α * B + 2 * β * B + 2 * α * B ^ 2) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) ha
  have hα : 0 ≤ α := le_trans (abs_nonneg _) hal
  have hβ : 0 ≤ β := le_trans (abs_nonneg _) hbe
  have hn' : |n| ≤ M1 + M2 := by
    rw [hn, abs_le]; constructor <;> linarith
  have h1 : |2 * al * dw + be * w| ≤ 4 * α * B + 2 * β * B := by
    calc |2 * al * dw + be * w| ≤ |2 * al * dw| + |be * w| := abs_add_le _ _
      _ = 2 * |al| * |dw| + |be| * |w| := by rw [abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * α * (2 * B) + β * (2 * B) := by gcongr
      _ = 4 * α * B + 2 * β * B := by ring
  have h2 : |a * M1 - b * M2| ≤ B * (M1 + M2) := by
    calc |a * M1 - b * M2| ≤ |a * M1| + |b * M2| := abs_sub _ _
      _ = |a| * M1 + |b| * M2 := by rw [abs_mul, abs_mul, abs_of_nonneg hM1, abs_of_nonneg hM2]
      _ ≤ B * M1 + B * M2 := by gcongr
      _ = B * (M1 + M2) := by ring
  calc |n * (2 * al * dw + be * w) - al * w * (a * M1 - b * M2)|
      ≤ |n * (2 * al * dw + be * w)| + |al * w * (a * M1 - b * M2)| := abs_sub _ _
    _ = |n| * |2 * al * dw + be * w| + |al| * |w| * |a * M1 - b * M2| := by
        rw [abs_mul, abs_mul, abs_mul]
    _ ≤ (M1 + M2) * (4 * α * B + 2 * β * B) + α * (2 * B) * (B * (M1 + M2)) := by
        gcongr
    _ = (M1 + M2) * (4 * α * B + 2 * β * B + 2 * α * B ^ 2) := by ring


theorem integrable_of_le_mul {f S : (Fin d → ℝ) → ℝ} {c : ℝ} (hf : Continuous f)
    (hS : Integrable S) (hle : ∀ x, |f x| ≤ c * S x) : Integrable f :=
  (hS.const_mul c).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hle x)

/-- The rate in the cutoff error bound. -/
noncomputable def errRate (A B R : ℝ) : ℝ :=
  4 * (4 * A / R) * B + 2 * (18 * A / R ^ 2) * B + 2 * (4 * A / R) * B ^ 2

theorem errRate_le {A B R : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 1 ≤ R) :
    errRate A B R ≤ (52 * A * B + 8 * A * B ^ 2) / R := by
  have hR0 : 0 < R := by linarith
  have h18 : 18 * A / R ^ 2 ≤ 18 * A / R := by
    apply div_le_div_of_nonneg_left (by positivity) hR0
    nlinarith
  rw [errRate]
  have : 2 * (18 * A / R ^ 2) * B ≤ 2 * (18 * A / R) * B := by gcongr
  calc 4 * (4 * A / R) * B + 2 * (18 * A / R ^ 2) * B + 2 * (4 * A / R) * B ^ 2
      ≤ 4 * (4 * A / R) * B + 2 * (18 * A / R) * B + 2 * (4 * A / R) * B ^ 2 := by linarith
    _ = (52 * A * B + 8 * A * B ^ 2) / R := by field_simp; ring

theorem errRate_tendsto (A B : ℝ) :
    Tendsto (fun n : ℕ => errRate A B ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) atTop (𝓝 0) := by
    have := h1.mul h1
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    rw [sq, mul_inv]
  have := ((h1.const_mul (16 * A * B)).add (h2.const_mul (36 * A * B))).add
    (h1.const_mul (8 * A * B ^ 2))
  simp only [mul_zero, add_zero] at this
  refine this.congr fun n => ?_
  simp only [errRate, div_eq_mul_inv]
  ring

/-- The uniform bound on `ψ_R` (`R ≥ 1`). -/
noncomputable def psiBound (d : ℕ) (A B C₀ : ℝ) : ℝ :=
  2 * (2 * C₀) + 2 * (2 * d * B ^ 2) + 2 * (d * (52 * A * B + 8 * A * B ^ 2))

/-- Fixed-time analysis of `ψ_R`: decomposition, uniform bound and limit as `R → ∞`. -/
theorem fixedTime_psi {U1 U2 M1 M2 F1 F2 : (Fin d → ℝ) → ℝ} {B C₀ A : ℝ} (hA : 0 ≤ A)
    (hcut : ∀ {R : ℝ}, 0 < R → ∀ i x, |pderiv i (cutoff (d := d) R) x| ≤ 4 * A / R ∧
      |pderiv i (pderiv i (cutoff (d := d) R)) x| ≤ 18 * A / R ^ 2)
    (hU1 : ContDiff ℝ 2 U1) (hU2 : ContDiff ℝ 2 U2) (hM1 : ContDiff ℝ 2 M1)
    (hM2 : ContDiff ℝ 2 M2) (hF1 : Continuous F1) (hF2 : Continuous F2)
    (hUb1 : ∀ x, |U1 x| ≤ B) (hUb2 : ∀ x, |U2 x| ≤ B)
    (hDb1 : ∀ i x, |pderiv i U1 x| ≤ B) (hDb2 : ∀ i x, |pderiv i U2 x| ≤ B)
    (hM1n : ∀ x, 0 ≤ M1 x) (hM2n : ∀ x, 0 ≤ M2 x) (hM1i : Integrable M1) (hM2i : Integrable M2)
    (hM1t : ∫ x, M1 x = 1) (hM2t : ∫ x, M2 x = 1)
    (hFb1 : ∀ x, |F1 x| ≤ C₀) (hFb2 : ∀ x, |F2 x| ≤ C₀) :
    (∀ R, 1 ≤ R → |∫ x, energyRHS (cutoff R) U1 U2 M1 M2 F1 F2 x| ≤ psiBound d A B C₀) ∧
      Tendsto (fun n : ℕ => ∫ x, energyRHS (cutoff ((n : ℝ) + 1)) U1 U2 M1 M2 F1 F2 x) atTop
        (𝓝 (-(∫ x, (M1 x - M2 x) * (F1 x - F2 x)) -
          ∫ x, ∑ i, (M1 x + M2 x) / 2 * (pderiv i U1 x - pderiv i U2 x) ^ 2)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hUb1 0)
  have hC₀ : 0 ≤ C₀ := le_trans (abs_nonneg _) (hFb1 0)
  set S : (Fin d → ℝ) → ℝ := fun x => M1 x + M2 x
  have hS : Integrable S := hM1i.add hM2i
  have hSint : ∫ x, S x = 2 := by rw [integral_add hM1i hM2i, hM1t, hM2t]; norm_num
  have hSn : ∀ x, 0 ≤ S x := fun x => add_nonneg (hM1n x) (hM2n x)
  have cD1 : ∀ i, Continuous (pderiv i U1) := fun i => (contDiff_pderiv (n := 1) i hU1).continuous
  have cD2 : ∀ i, Continuous (pderiv i U2) := fun i => (contDiff_pderiv (n := 1) i hU2).continuous
  set Kf : (Fin d → ℝ) → ℝ := fun x => (M1 x - M2 x) * (F1 x - F2 x)
  set Jf : (Fin d → ℝ) → ℝ := fun x =>
    ∑ i, (M1 x + M2 x) / 2 * (pderiv i U1 x - pderiv i U2 x) ^ 2
  have hKc : Continuous Kf := (hM1.continuous.sub hM2.continuous).mul (hF1.sub hF2)
  have hJc : Continuous Jf := continuous_finsetSum _ fun i _ =>
    ((hM1.continuous.add hM2.continuous).div_const 2).mul (((cD1 i).sub (cD2 i)).pow 2)
  have hKb : ∀ x, |Kf x| ≤ (2 * C₀) * S x := by
    intro x
    have h1 : |M1 x - M2 x| ≤ S x := by
      rw [abs_le]; constructor <;> linarith [hM1n x, hM2n x]
    have h2 : |F1 x - F2 x| ≤ 2 * C₀ := (abs_sub _ _).trans (by linarith [hFb1 x, hFb2 x])
    rw [abs_mul]
    nlinarith [abs_nonneg (M1 x - M2 x), abs_nonneg (F1 x - F2 x)]
  have hJn : ∀ x, 0 ≤ Jf x := fun x => Finset.sum_nonneg fun i _ =>
    mul_nonneg (by linarith [hM1n x, hM2n x]) (sq_nonneg _)
  have hJb : ∀ x, |Jf x| ≤ (2 * d * B ^ 2) * S x := by
    intro x
    rw [abs_of_nonneg (hJn x)]
    calc Jf x ≤ ∑ _i : Fin d, S x / 2 * (2 * B) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have : (pderiv i U1 x - pderiv i U2 x) ^ 2 ≤ (2 * B) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              ((abs_sub _ _).trans (by linarith [hDb1 i x, hDb2 i x])) 2
          exact mul_le_mul_of_nonneg_left this (by linarith [hSn x])
      _ = (2 * d * B ^ 2) * S x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hK : Integrable Kf := integrable_of_le_mul hKc hS hKb
  have hJ : Integrable Jf := integrable_of_le_mul hJc hS hJb
  -- the error term
  have hEb : ∀ R, 0 < R → ∀ x,
      |∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x| ≤ (d * errRate A B R) * S x := by
    intro R hR x
    calc |∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x|
        ≤ ∑ i, |errTerm (cutoff R) U1 U2 M1 M2 i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, S x * errRate A B R := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [errTerm]
          exact abs_errTerm_le (hM1n x) (hM2n x) rfl
            ((abs_sub _ _).trans (by linarith [hUb1 x, hUb2 x]))
            ((abs_sub _ _).trans (by linarith [hDb1 i x, hDb2 i x])) (hDb1 i x) (hDb2 i x)
            (hcut hR i x).1 (hcut hR i x).2
      _ = (d * errRate A B R) * S x := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hEc : ∀ R, Continuous fun x => ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x := by
    intro R
    refine continuous_finsetSum _ fun i _ => ?_
    have c1 : Continuous (pderiv i (cutoff (d := d) R)) :=
      (contDiff_pderiv (n := 1) i (contDiff_cutoff R 2)).continuous
    have c2 : Continuous (pderiv i (pderiv i (cutoff (d := d) R))) :=
      (contDiff_pderiv (n := 0) i (contDiff_pderiv (n := 1) i (contDiff_cutoff R 2))).continuous
    unfold errTerm
    exact ((hM1.continuous.sub hM2.continuous).mul (((continuous_const.mul c1).mul
      ((cD1 i).sub (cD2 i))).add (c2.mul (hU1.continuous.sub hU2.continuous)))).sub
      ((c1.mul (hU1.continuous.sub hU2.continuous)).mul
        (((cD1 i).mul hM1.continuous).sub ((cD2 i).mul hM2.continuous)))
  have hE : ∀ R, 0 < R → Integrable fun x => ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x :=
    fun R hR => integrable_of_le_mul (hEc R) hS (hEb R hR)
  have hEint : ∀ R, 0 < R →
      |∫ x, ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x| ≤ 2 * (d * errRate A B R) := by
    intro R hR
    calc |∫ x, ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x|
        ≤ ∫ x, (d * errRate A B R) * S x := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (hS.const_mul _)
            (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hEb R hR x)
      _ = 2 * (d * errRate A B R) := by rw [integral_const_mul, hSint]; ring
  have hcK : ∀ R, Integrable fun x => cutoff R x * Kf x := fun R =>
    integrable_of_le_mul ((contDiff_cutoff R 0).continuous.mul hKc) hS fun x => by
      rw [abs_mul]
      calc |cutoff R x| * |Kf x| ≤ 1 * ((2 * C₀) * S x) := by
            gcongr
            · rw [abs_of_nonneg (cutoff_nonneg R x)]; exact cutoff_le_one R x
            · exact hKb x
        _ = (2 * C₀) * S x := one_mul _
  have hcJ : ∀ R, Integrable fun x => cutoff R x * Jf x := fun R =>
    integrable_of_le_mul ((contDiff_cutoff R 0).continuous.mul hJc) hS fun x => by
      rw [abs_mul]
      calc |cutoff R x| * |Jf x| ≤ 1 * ((2 * d * B ^ 2) * S x) := by
            gcongr
            · rw [abs_of_nonneg (cutoff_nonneg R x)]; exact cutoff_le_one R x
            · exact hJb x
        _ = (2 * d * B ^ 2) * S x := one_mul _
  have hsplit : ∀ R, 0 < R → ∫ x, energyRHS (cutoff R) U1 U2 M1 M2 F1 F2 x =
      -(∫ x, cutoff R x * Kf x) - (∫ x, cutoff R x * Jf x) +
        ∫ x, ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x := by
    intro R hR
    have hfun : (fun x => energyRHS (cutoff R) U1 U2 M1 M2 F1 F2 x) =
        fun x => ((-(cutoff R x * Kf x)) - cutoff R x * Jf x) +
          ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x := by
      funext x; rw [energyRHS_eq]
    have i2 : Integrable fun x => -(cutoff R x * Kf x) := (hcK R).neg
    have i1 : Integrable fun x => -(cutoff R x * Kf x) - cutoff R x * Jf x := i2.sub (hcJ R)
    rw [hfun, integral_add i1 (hE R hR), integral_sub i2 (hcJ R), integral_neg]
  have hcKb : ∀ R, |∫ x, cutoff R x * Kf x| ≤ 2 * (2 * C₀) := fun R => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hS.const_mul (2 * C₀)) (Eventually.of_forall fun x => ?_)).trans
      (by rw [integral_const_mul, hSint]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one R x)).trans (hKb x)
  have hcJb : ∀ R, |∫ x, cutoff R x * Jf x| ≤ 2 * (2 * d * B ^ 2) := fun R => by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (hS.const_mul (2 * d * B ^ 2))
      (Eventually.of_forall fun x => ?_)).trans (by rw [integral_const_mul, hSint]; linarith)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg R x)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one R x)).trans (hJb x)
  refine ⟨?_, ?_⟩
  · intro R hR
    rw [psiBound]
    have hR0 : 0 < R := by linarith
    rw [hsplit R hR0]
    have h3 := hEint R hR0
    have h4 : errRate A B R ≤ 52 * A * B + 8 * A * B ^ 2 :=
      (errRate_le hA hB hR).trans (div_le_self (by positivity) hR)
    have h5 : 2 * (d * errRate A B R) ≤ 2 * (d * (52 * A * B + 8 * A * B ^ 2)) := by
      gcongr
    calc |-(∫ x, cutoff R x * Kf x) - (∫ x, cutoff R x * Jf x) +
          ∫ x, ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x|
        ≤ |∫ x, cutoff R x * Kf x| + |∫ x, cutoff R x * Jf x| +
          |∫ x, ∑ i, errTerm (cutoff R) U1 U2 M1 M2 i x| := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          refine (abs_sub _ _).trans ?_
          rw [abs_neg]
      _ ≤ _ := by linarith [hcKb R, hcJb R]
  · -- the limit
    have hlimK : Tendsto (fun n : ℕ => ∫ x, cutoff ((n : ℝ) + 1) x * Kf x) atTop (𝓝 (∫ x, Kf x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |Kf x|)
        (fun n => (hcK _).aestronglyMeasurable) hK.abs (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ x)
      · have := ((cutoff_tendsto_one x).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))).mul_const (Kf x)
        simpa using this
    have hlimJ : Tendsto (fun n : ℕ => ∫ x, cutoff ((n : ℝ) + 1) x * Jf x) atTop (𝓝 (∫ x, Jf x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |Jf x|)
        (fun n => (hcJ _).aestronglyMeasurable) hJ.abs (fun n => Eventually.of_forall fun x => ?_)
        (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (cutoff_nonneg _ x)]
        exact mul_le_of_le_one_left (abs_nonneg _) (cutoff_le_one _ x)
      · have := ((cutoff_tendsto_one x).comp
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))).mul_const (Jf x)
        simpa using this
    have hlimE : Tendsto (fun n : ℕ => ∫ x, ∑ i, errTerm (cutoff ((n : ℝ) + 1)) U1 U2 M1 M2 i x)
        atTop (𝓝 0) := by
      have hr := ((errRate_tendsto A B).const_mul (d : ℝ)).const_mul 2
      simp only [mul_zero] at hr
      refine squeeze_zero_norm (fun n => ?_) hr
      rw [Real.norm_eq_abs]
      exact hEint _ (by positivity)
    have := ((hlimK.neg.sub hlimJ).add hlimE)
    rw [add_zero] at this
    refine this.congr fun n => ?_
    rw [hsplit _ (by positivity)]

end MathlibExt.GameTheory.MFGUniqueness
