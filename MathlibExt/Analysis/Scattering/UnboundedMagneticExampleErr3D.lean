/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonIdentity3D

/-!
# Data error of a small potential against the zero potential (Theorem A example, step D2)

For `P` with `IsSmallPot a P`, `a ≤ 1`, `a (1 + 7 KP) ≤ 1/4` and `a K ≤ δ` (explicit `K`), every weak
solution `u₁` of the free equation in `B` has a partner `v₂ = u₁ − z` (`z ∈ H¹₀(B)`, from Lax–Milgram)
solving `L_P v₂ = 0` with the same trace, and `|Q₀(u₁, w) − Q_P(v₂, w)| ≤ δ ‖u₁‖_{H¹(B)} ‖w‖_{H¹(B)}`:
`MagDataErrLe magPotZero P δ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticH10Space3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticExampleLM3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### `L²(μ)` facts -/

theorem integral_mul_le_two' {μ : Measure R3} {f g : R3 → ℝ} (hf : MemLp f 2 μ)
    (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  set F := hf.toLp f
  set G := hg.toLp g
  have h := real_inner_le_norm F G
  rw [MeasureTheory.L2.inner_def] at h
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hf.coeFn_toLp,
    eLpNorm_congr_ae hg.coeFn_toLp] at h
  refine le_of_eq_of_le ?_ h
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [Real.inner_apply, h1, h2, mul_comm]

theorem toReal_eLpNorm_sq' {μ : Measure R3} {F : Type*} [NormedAddCommGroup F] {f : R3 → F}
    (hf : MemLp f 2 μ) : (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun x => by positivity) _)]
  simp only [ENNReal.toReal_ofNat]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (integral_nonneg fun x => by positivity)]
  norm_num

/-- The pointwise size `‖u‖ + Σⱼ ‖Gⱼ‖`. -/
def pN (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) : ℝ := ‖u x‖ + ∑ j, ‖G j x‖

theorem pN_nonneg (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) : 0 ≤ pN u G x := by
  unfold pN; positivity

theorem memLp_pN {μ : Measure R3} {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μ)
    (hG : ∀ j, MemLp (G j) 2 μ) : MemLp (pN u G) 2 μ :=
  hu.norm.add (memLp_finsetSum _ fun j _ => (hG j).norm)

theorem pN_sq_le (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) :
    pN u G x ^ 2 ≤ 4 * (‖u x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) := by
  simp only [pN, Fin.sum_univ_three]
  nlinarith [sq_nonneg (‖u x‖ - ‖G 0 x‖), sq_nonneg (‖u x‖ - ‖G 1 x‖),
    sq_nonneg (‖u x‖ - ‖G 2 x‖), sq_nonneg (‖G 0 x‖ - ‖G 1 x‖),
    sq_nonneg (‖G 0 x‖ - ‖G 2 x‖), sq_nonneg (‖G 1 x‖ - ‖G 2 x‖)]

theorem h1NormB_sq {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) :
    h1NormB u G ^ 2 = (∫ x, ‖u x‖ ^ 2 ∂μB) + ∑ j, ∫ x, ‖G j x‖ ^ 2 ∂μB := by
  unfold h1NormB
  rw [Real.sq_sqrt (by positivity), toReal_eLpNorm_sq' hu]
  simp_rw [toReal_eLpNorm_sq' (hG _)]

theorem eLpNorm_pN_le {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) : (eLpNorm (pN u G) 2 μB).toReal ≤ 2 * h1NormB u G := by
  have hp := memLp_pN hu hG
  have hint : ∀ j, Integrable (fun x => ‖G j x‖ ^ 2) μB := fun j =>
    (memLp_two_iff_integrable_sq_norm (hG j).aestronglyMeasurable).1 (hG j)
  have hu2 : Integrable (fun x => ‖u x‖ ^ 2) μB :=
    (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).1 hu
  have hsq : (eLpNorm (pN u G) 2 μB).toReal ^ 2 ≤ (2 * h1NormB u G) ^ 2 := by
    rw [toReal_eLpNorm_sq' hp, mul_pow, h1NormB_sq hu hG]
    calc ∫ x, ‖pN u G x‖ ^ 2 ∂μB ≤ ∫ x, 4 * (‖u x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) ∂μB := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
            ((hu2.add (integrable_finsetSum _ fun j _ => hint j)).const_mul 4)
            (Eventually.of_forall fun x => ?_)
          dsimp only
          rw [Real.norm_of_nonneg (pN_nonneg u G x)]; exact pN_sq_le u G x
      _ = _ := by
          rw [integral_const_mul, integral_add hu2 (integrable_finsetSum _ fun j _ => hint j),
            integral_finsetSum _ fun j _ => hint j]
          norm_num
  have h0 : 0 ≤ h1NormB u G := Real.sqrt_nonneg _
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (pN u G) 2 μB)]

theorem integral_pN_mul_le {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    ∫ x, pN u G x * pN w Gw x ∂μB ≤ 4 * h1NormB u G * h1NormB w Gw := by
  refine (integral_mul_le_two' (memLp_pN hu hG) (memLp_pN hw hGw)).trans ?_
  have h1 := eLpNorm_pN_le hu hG
  have h2 := eLpNorm_pN_le hw hGw
  nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (pN u G) 2 μB),
    ENNReal.toReal_nonneg (a := eLpNorm (pN w Gw) 2 μB)]

theorem integrable_pN_mul {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB)
    (hG : ∀ j, MemLp (G j) 2 μB) (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    Integrable (fun x => pN u G x * pN w Gw x) μB :=
  memLp_one_iff_integrable.1 ((memLp_pN hu hG).mul (memLp_pN hw hGw))

/-! ### The form on `L²(B)` pairs -/

theorem integrable_magIntegrand_μB {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    Integrable (magIntegrand P u G w Gw) μB := by
  refine Integrable.mono' ((integrable_pN_mul hu hG hw hGw).const_mul (cB a))
    (aestronglyMeasurable_magIntegrand hP.1 hP.2.1 hP.2.2.1 hu.aestronglyMeasurable
      (fun j => (hG j).aestronglyMeasurable) hw.aestronglyMeasurable
      (fun j => (hGw j).aestronglyMeasurable)) (Eventually.of_forall fun x => ?_)
  have hGle : ∀ (G : Fin 3 → R3 → ℂ) j, ‖G j x‖ ≤ ∑ k, ‖G k x‖ := fun G j =>
    Finset.single_le_sum (f := fun k => ‖G k x‖) (fun k _ => norm_nonneg _) (Finset.mem_univ j)
  rw [← mul_assoc]
  exact norm_magIntegrand_le ha x (fun j => hP.2.2.2.1 j x) (hP.2.2.2.2.1 x)
    (fun j => hP.2.2.2.2.2 j x) (le_add_of_nonneg_right (by positivity))
    (fun j => (hGle G j).trans (le_add_of_nonneg_left (norm_nonneg _)))
    (le_add_of_nonneg_right (by positivity))
    (fun j => (hGle Gw j).trans (le_add_of_nonneg_left (norm_nonneg _)))

theorem norm_magForm_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    ‖magForm P u G w Gw‖ ≤ cB a * (4 * h1NormB u G * h1NormB w Gw) := by
  have hGle : ∀ x (G : Fin 3 → R3 → ℂ) j, ‖G j x‖ ≤ ∑ k, ‖G k x‖ := fun x G j =>
    Finset.single_le_sum (f := fun k => ‖G k x‖) (fun k _ => norm_nonneg _) (Finset.mem_univ j)
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖magIntegrand P u G w Gw x‖ ∂μB ≤ ∫ x, cB a * (pN u G x * pN w Gw x) ∂μB := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          ((integrable_pN_mul hu hG hw hGw).const_mul _) (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [← mul_assoc]
        exact norm_magIntegrand_le ha x (fun j => hP.2.2.2.1 j x) (hP.2.2.2.2.1 x)
          (fun j => hP.2.2.2.2.2 j x) (le_add_of_nonneg_right (by positivity))
          (fun j => (hGle x G j).trans (le_add_of_nonneg_left (norm_nonneg _)))
          (le_add_of_nonneg_right (by positivity))
          (fun j => (hGle x Gw j).trans (le_add_of_nonneg_left (norm_nonneg _)))
    _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_pN_mul_le hu hG hw hGw) (cB_nonneg ha)

theorem magForm_sub_left {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    {u z w : R3 → ℂ} {G Gz Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hz : MemLp z 2 μB) (hGz : ∀ j, MemLp (Gz j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    magForm P (u - z) (G - Gz) w Gw = magForm P u G w Gw - magForm P z Gz w Gw := by
  unfold magForm
  rw [← integral_sub (integrable_magIntegrand_μB ha hP hu hG hw hGw)
    (integrable_magIntegrand_μB ha hP hz hGz hw hGw)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [magIntegrand, Fin.sum_univ_three, Pi.sub_apply]
  ring

/-! ### The difference of the integrands -/

/-- `w`-coefficient of `magIntegrand P − magIntegrand 0`. -/
def dF (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) : ℂ :=
  (∑ j, (-(Complex.I * (P.A j x : ℂ) * G j x) + (P.A j x : ℂ) ^ 2 * u x)) + P.g0 x * u x -
    ∑ j, P.g j x * G j x

/-- `∂ⱼw`-coefficient of `magIntegrand P − magIntegrand 0`. -/
def dFj (P : MagPot) (u : R3 → ℂ) (j : Fin 3) (x : R3) : ℂ :=
  Complex.I * (P.A j x : ℂ) * u x - P.g j x * u x

theorem magIntegrand_eq_zero_add (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ)
    (Gw : Fin 3 → R3 → ℂ) (x : R3) :
    magIntegrand P u G w Gw x = magIntegrand magPotZero u G w Gw x +
      (dF P u G x * w x + ∑ j, dFj P u j x * Gw j x) := by
  simp only [magIntegrand, magPotZero, dF, dFj, Fin.sum_univ_three]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

theorem norm_dF_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsSmallPot a P)
    (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (x : R3) : ‖dF P u G x‖ ≤ 4 * a * pN u G x := by
  have hA : ∀ j, ‖(P.A j x : ℂ)‖ ≤ a := fun j => by rw [Complex.norm_real]; exact hP.2.2.2.1 j x
  have t1 : ∀ j, ‖-(Complex.I * (P.A j x : ℂ) * G j x) + (P.A j x : ℂ) ^ 2 * u x‖ ≤
      a * ‖G j x‖ + a * ‖u x‖ := fun j => by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, one_mul]
      exact mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _)
    · rw [norm_mul, norm_pow]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖(P.A j x : ℂ)‖ ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hA j) 2
        _ ≤ a := by nlinarith
  have t2 : ‖P.g0 x * u x‖ ≤ a * ‖u x‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hP.2.2.2.2.1 x) (norm_nonneg _)
  have t3 : ∀ j, ‖P.g j x * G j x‖ ≤ a * ‖G j x‖ := fun j => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hP.2.2.2.2.2 j x) (norm_nonneg _)
  unfold dF pN
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl))
    (norm_sum_le _ _)).trans ?_
  have s1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => t1 j
  have s3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => t3 j
  simp only [Fin.sum_univ_three] at s1 s3 ⊢
  nlinarith [norm_nonneg (u x), norm_nonneg (G 0 x), norm_nonneg (G 1 x), norm_nonneg (G 2 x)]

theorem norm_dFj_le {P : MagPot} {a : ℝ} (hP : IsSmallPot a P) (u : R3 → ℂ)
    (G : Fin 3 → R3 → ℂ) (j : Fin 3) (x : R3) : ‖dFj P u j x‖ ≤ 2 * a * pN u G x := by
  unfold dFj
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
  have h1 := mul_le_mul_of_nonneg_right (hP.2.2.2.1 j x) (norm_nonneg (u x))
  have h2 := mul_le_mul_of_nonneg_right (hP.2.2.2.2.2 j x) (norm_nonneg (u x))
  have hu : ‖u x‖ ≤ pN u G x := le_add_of_nonneg_right (by positivity)
  have ha : 0 ≤ a := (abs_nonneg _).trans (hP.2.2.2.1 j x)
  rw [Real.norm_eq_abs]
  nlinarith

/-! ### The right-hand side for `z` -/

theorem aestronglyMeasurable_dF {P : MagPot} {a : ℝ} (hP : IsSmallPot a P) {μ : Measure R3}
    {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : AEStronglyMeasurable u μ)
    (hG : ∀ j, AEStronglyMeasurable (G j) μ) : AEStronglyMeasurable (dF P u G) μ := by
  have hAc : ∀ j, AEStronglyMeasurable (fun x => (P.A j x : ℂ)) μ := fun j =>
    (Complex.measurable_ofReal.comp (hP.1 j)).aestronglyMeasurable
  unfold dF
  refine ((Finset.aestronglyMeasurable_fun_sum _ fun j _ => ?_).add
    (hP.2.1.aestronglyMeasurable.mul hu)).sub
    (Finset.aestronglyMeasurable_fun_sum _ fun j _ => (hP.2.2.1 j).aestronglyMeasurable.mul (hG j))
  exact (((aestronglyMeasurable_const.mul (hAc j)).mul (hG j)).neg).add (((hAc j).pow 2).mul hu)

theorem aestronglyMeasurable_dFj {P : MagPot} {a : ℝ} (hP : IsSmallPot a P) {μ : Measure R3}
    {u : R3 → ℂ} (hu : AEStronglyMeasurable u μ) (j : Fin 3) :
    AEStronglyMeasurable (dFj P u j) μ :=
  ((aestronglyMeasurable_const.mul (Complex.measurable_ofReal.comp (hP.1 j)).aestronglyMeasurable).mul
    hu).sub ((hP.2.2.1 j).aestronglyMeasurable.mul hu)

theorem memLp_dF {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsSmallPot a P)
    {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB) :
    MemLp (dF P u G) 2 μB :=
  ((memLp_pN hu hG).const_mul (4 * a)).of_le
    (aestronglyMeasurable_dF hP hu.aestronglyMeasurable fun j => (hG j).aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pN_nonneg u G x))]
      exact norm_dF_le ha ha1 hP u G x)

theorem memLp_dFj {P : MagPot} {a : ℝ} (hP : IsSmallPot a P)
    {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (j : Fin 3) : MemLp (dFj P u j) 2 μB := by
  have ha : 0 ≤ a := (abs_nonneg _).trans (hP.2.2.2.1 j 0)
  exact ((memLp_pN hu hG).const_mul (2 * a)).of_le
    (aestronglyMeasurable_dFj hP hu.aestronglyMeasurable j)
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (pN_nonneg u G x))]
      exact norm_dFj_le hP u G j x)

theorem memLp_indicator_ball {f : R3 → ℂ} (hf : MemLp f 2 μB) :
    MemLp ((ball (0 : R3) 1).indicator f) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_ball.nullMeasurableSet).2 hf

theorem toReal_eLpNorm_indicator_le {f : R3 → ℂ} {g : R3 → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : AEStronglyMeasurable f μB) (hg : MemLp g 2 μB) (hg0 : ∀ x, 0 ≤ g x) (h : ∀ x, ‖f x‖ ≤ c * g x) :
    (eLpNorm ((ball (0 : R3) 1).indicator f) 2 volume).toReal ≤
      c * (eLpNorm g 2 μB).toReal := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  have hle : eLpNorm f 2 μB ≤ ENNReal.ofReal c * eLpNorm g 2 μB :=
    eLpNorm_le_mul_eLpNorm_of_ae_le_mul hf (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg0 x)]; exact h x) 2
  calc (eLpNorm f 2 μB).toReal ≤ (ENNReal.ofReal c * eLpNorm g 2 μB).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-! ### The decomposition `Q_P = Q_0 + R` -/

theorem isSmallPot_zero : IsSmallPot 0 magPotZero :=
  ⟨fun _ => measurable_const, measurable_const, fun _ => measurable_const,
    fun j x => by simp [magPotZero], fun x => by simp [magPotZero], fun j x => by simp [magPotZero]⟩

/-- The remainder `R(w) = ∫_B dF w + Σⱼ dFⱼ ∂ⱼw`. -/
def remB (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) (w : R3 → ℂ) (Gw : Fin 3 → R3 → ℂ) : ℂ :=
  ∫ x, (dF P u G x * w x + ∑ j, dFj P u j x * Gw j x) ∂μB

theorem magForm_eq_zero_add {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (hP : IsSmallPot a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    magForm P u G w Gw = magForm magPotZero u G w Gw + remB P u G w Gw := by
  have h0 := integrable_magIntegrand_μB le_rfl isSmallPot_zero hu hG hw hGw
  have h1 := integrable_magIntegrand_μB ha hP hu hG hw hGw
  have hrem : Integrable (fun x => dF P u G x * w x + ∑ j, dFj P u j x * Gw j x) μB :=
    (h1.sub h0).congr (Eventually.of_forall fun x => by
      simp only [Pi.sub_apply]; rw [magIntegrand_eq_zero_add]; ring)
  unfold magForm remB
  rw [← integral_add h0 hrem]
  exact integral_congr_ae (Eventually.of_forall fun x => magIntegrand_eq_zero_add P u G w Gw x)

/-- The right-hand side data. -/
def fB (P : MagPot) (u : R3 → ℂ) (G : Fin 3 → R3 → ℂ) : R3 → ℂ :=
  (ball (0 : R3) 1).indicator (dF P u G)

def FB (P : MagPot) (u : R3 → ℂ) (j : Fin 3) : R3 → ℂ :=
  (ball (0 : R3) 1).indicator (dFj P u j)

theorem integral_indicator_mul (f w : R3 → ℂ) :
    ∫ x, (ball (0 : R3) 1).indicator f x * w x = ∫ x, f x * w x ∂μB := by
  simp_rw [← Set.indicator_mul_left]
  exact integral_indicator measurableSet_ball

theorem remB_eq_rhsC' {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsSmallPot a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    remB P u G w Gw = rhsC' (fB P u G) (FB P u) w Gw := by
  have i1 : Integrable (fun x => dF P u G x * w x) μB :=
    (memLp_dF ha ha1 hP hu hG).integrable_mul hw
  have i2 : ∀ j, Integrable (fun x => dFj P u j x * Gw j x) μB := fun j =>
    (memLp_dFj hP hu hG j).integrable_mul (hGw j)
  unfold remB rhsC' fB FB
  rw [integral_add i1 (integrable_finsetSum _ fun j _ => i2 j), integral_finsetSum _ fun j _ => i2 j,
    integral_indicator_mul]
  simp_rw [integral_indicator_mul]

theorem rhsC_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsSmallPot a P)
    {u : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB) :
    rhsC (memLp_indicator_ball (memLp_dF ha ha1 hP hu hG))
        (fun j => memLp_indicator_ball (memLp_dFj hP hu hG j)) ≤ 20 * a * h1NormB u G := by
  have hp := memLp_pN hu hG
  have hpb := eLpNorm_pN_le hu hG
  have e1 := toReal_eLpNorm_indicator_le (by positivity : 0 ≤ 4 * a)
    (aestronglyMeasurable_dF hP hu.aestronglyMeasurable fun j => (hG j).aestronglyMeasurable) hp
    (pN_nonneg u G) (norm_dF_le ha ha1 hP u G)
  have e2 : ∀ j, (eLpNorm ((ball (0 : R3) 1).indicator (dFj P u j)) 2 volume).toReal ≤
      2 * a * (eLpNorm (pN u G) 2 μB).toReal := fun j =>
    toReal_eLpNorm_indicator_le (by positivity) (aestronglyMeasurable_dFj hP hu.aestronglyMeasurable j)
      hp (pN_nonneg u G) (norm_dFj_le hP u G j)
  unfold rhsC
  simp only [Fin.sum_univ_three]
  nlinarith [e2 0, e2 1, e2 2, ENNReal.toReal_nonneg (a := eLpNorm (pN u G) 2 μB)]

theorem cB_le_of_le_one {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : cB a ≤ 19 := by
  unfold cB; nlinarith

/-- `‖R(w)‖ ≤ 16 a ‖u‖ ‖w‖`. -/
theorem norm_remB_le {P : MagPot} {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hP : IsSmallPot a P)
    {u w : R3 → ℂ} {G Gw : Fin 3 → R3 → ℂ} (hu : MemLp u 2 μB) (hG : ∀ j, MemLp (G j) 2 μB)
    (hw : MemLp w 2 μB) (hGw : ∀ j, MemLp (Gw j) 2 μB) :
    ‖remB P u G w Gw‖ ≤ 16 * a * h1NormB u G * h1NormB w Gw := by
  have hpt : ∀ x, ‖dF P u G x * w x + ∑ j, dFj P u j x * Gw j x‖ ≤
      4 * a * (pN u G x * pN w Gw x) := fun x => by
    have h1 := norm_dF_le ha ha1 hP u G x
    have h2 := fun j => norm_dFj_le hP u G j x
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_sum_le _ _)).trans ?_
    simp only [norm_mul, pN, Fin.sum_univ_three] at h2 ⊢
    have hp : 0 ≤ ‖u x‖ + (‖G 0 x‖ + ‖G 1 x‖ + ‖G 2 x‖) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right (h2 0) (norm_nonneg (Gw 0 x)),
      mul_le_mul_of_nonneg_right (h2 1) (norm_nonneg (Gw 1 x)),
      mul_le_mul_of_nonneg_right (h2 2) (norm_nonneg (Gw 2 x)),
      mul_nonneg (mul_nonneg ha hp) (norm_nonneg (Gw 0 x)),
      mul_nonneg (mul_nonneg ha hp) (norm_nonneg (Gw 1 x)),
      mul_nonneg (mul_nonneg ha hp) (norm_nonneg (Gw 2 x)),
      mul_nonneg (mul_nonneg ha hp) (norm_nonneg (w x))]
  unfold remB
  refine (norm_integral_le_integral_norm _).trans ?_
  calc ∫ x, ‖dF P u G x * w x + ∑ j, dFj P u j x * Gw j x‖ ∂μB
      ≤ ∫ x, 4 * a * (pN u G x * pN w Gw x) ∂μB :=
        integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _)
          ((integrable_pN_mul hu hG hw hGw).const_mul _) (Eventually.of_forall hpt)
    _ ≤ 4 * a * (4 * h1NormB u G * h1NormB w Gw) := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (integral_pN_mul_le hu hG hw hGw) (by positivity)
    _ = _ := by ring

/-! ### The data error -/

/-- The constant of the data error. -/
def errK (KP : ℝ) : ℝ := 16 + 6080 * (1 + KP)

/-- **Data error of a small potential against the zero potential.** -/
theorem magDataErrLe_zero_of_small {P : MagPot} {a KP δ : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hP : IsSmallPot a P) (hKP : 0 ≤ KP)
    (hPo : ∀ U : hSpace, ∫ x, ‖wOf U x‖ ^ 2 ≤ KP * ∑ j, ∫ x, ‖GOf U j x‖ ^ 2)
    (hsmall : a * (1 + 7 * KP) ≤ 1 / 4) (hδ : a * errK KP ≤ δ) :
    MagDataErrLe magPotZero P δ := by
  intro u₁ G₁ hs₁
  have hu : MemLp u₁ 2 μB := hs₁.1.1.1
  have hG : ∀ j, MemLp (G₁ j) 2 μB := hs₁.1.1.2.1
  have hf := memLp_indicator_ball (memLp_dF ha ha1 hP hu hG)
  have hF := fun j => memLp_indicator_ball (memLp_dFj hP hu hG j)
  obtain ⟨z, Gz, hz, hzeq, hzb⟩ := exists_h10_solve ha hP hKP hPo hsmall hf hF
  have hzu : MemLp z 2 μB := hz.1.restrict _
  have hzG : ∀ j, MemLp (Gz j) 2 μB := fun j => (hz.2.2.1 j).restrict _
  have hzH := IsH10B.isH1B hz
  refine ⟨u₁ - z, G₁ - Gz, ⟨⟨BoundedMagneticCalderonIdentity3D.HasWeakGradIn.sub hs₁.1.1 hzH.1,
    hs₁.1.2.sub hzH.2⟩, fun w Gw hw => ?_⟩,
    ⟨z, Gz, hz, Eventually.of_forall fun x => by simp, fun j => Eventually.of_forall fun x => by
      simp⟩, fun w Gw hw => ?_⟩
  · have hwu : MemLp w 2 μB := hw.1.restrict _
    have hwG : ∀ j, MemLp (Gw j) 2 μB := fun j => (hw.2.2.1 j).restrict _
    rw [magForm_sub_left ha hP hu hG hzu hzG hwu hwG, magForm_eq_zero_add ha hP hu hG hwu hwG,
      hs₁.2 w Gw hw, zero_add, remB_eq_rhsC' ha ha1 hP hu hG hwu hwG, hzeq w Gw hw]
    exact sub_self _
  · have hwu : MemLp w 2 μB := hw.1.1
    have hwG : ∀ j, MemLp (Gw j) 2 μB := hw.1.2.1
    rw [magForm_sub_left ha hP hu hG hzu hzG hwu hwG, magForm_eq_zero_add ha hP hu hG hwu hwG,
      show ∀ A B C : ℂ, A - (A + B - C) = C - B from fun A B C => by ring]
    have hQ := norm_magForm_le ha hP hzu hzG hwu hwG
    have hR := norm_remB_le ha ha1 hP hu hG hwu hwG
    have hC := rhsC_le ha ha1 hP hu hG
    have hcB := cB_le_of_le_one ha ha1
    have h1u : 0 ≤ h1NormB u₁ G₁ := Real.sqrt_nonneg _
    have h1w : 0 ≤ h1NormB w Gw := Real.sqrt_nonneg _
    have h1z : 0 ≤ h1NormB z Gz := Real.sqrt_nonneg _
    have hzb' : h1NormB z Gz ≤ 4 * (1 + KP) * (20 * a * h1NormB u₁ G₁) :=
      hzb.trans (mul_le_mul_of_nonneg_left hC (by positivity))
    have hQ' : ‖magForm P z Gz w Gw‖ ≤ 6080 * (1 + KP) * a * h1NormB u₁ G₁ * h1NormB w Gw := by
      refine hQ.trans ?_
      have hcB0 := cB_nonneg ha
      have e1 : cB a * (4 * h1NormB z Gz * h1NormB w Gw) ≤ 19 * (4 * h1NormB z Gz * h1NormB w Gw) :=
        mul_le_mul_of_nonneg_right hcB (by positivity)
      have e2 : h1NormB z Gz * h1NormB w Gw ≤
          (4 * (1 + KP) * (20 * a * h1NormB u₁ G₁)) * h1NormB w Gw :=
        mul_le_mul_of_nonneg_right hzb' h1w
      nlinarith
    have hm : 0 ≤ h1NormB u₁ G₁ * h1NormB w Gw := mul_nonneg h1u h1w
    calc ‖magForm P z Gz w Gw - remB P u₁ G₁ w Gw‖
        ≤ ‖magForm P z Gz w Gw‖ + ‖remB P u₁ G₁ w Gw‖ := norm_sub_le _ _
      _ ≤ a * errK KP * (h1NormB u₁ G₁ * h1NormB w Gw) := by unfold errK; nlinarith
      _ ≤ δ * (h1NormB u₁ G₁ * h1NormB w Gw) := mul_le_mul_of_nonneg_right hδ hm
      _ = δ * h1NormB u₁ G₁ * h1NormB w Gw := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticExampleErr3D
