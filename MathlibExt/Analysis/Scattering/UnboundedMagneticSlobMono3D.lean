/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Unbounded magnetic stability, c4 bridge step 1: `W^{t,3} ⊂ W^{t',3}` for `0 < t' ≤ t`

`slobNorm t' f ≤ C(t') · slobNorm t f` for every `f` (a.e.-strongly measurable), with
`C(t') = 1 + (8 K(t'))^{1/3}`, `K(t') = ∫_{|h|>1} |h|^{-3-3t'} dh < ∞`. Near the diagonal
(`|x − y| ≤ 1`) the `t`-kernel dominates the `t'`-kernel; off it `|f(x) − f(y)|³ ≤ 4(|f(x)|³ + |f(y)|³)`
and the far kernel is integrable. The c4 bridge applies A1's rate corollary at `t' = min(t, s)`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticSlobMono3D

open MeasureTheory Metric
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The far kernel `|h|^{-3-3σ}` on `|h| > 1`. -/
def farK (σ : ℝ) (h : R3) : ℝ≥0∞ :=
  {z : R3 | 1 < ‖z‖}.indicator (fun z => (‖z‖ₑ ^ (3 + 3 * σ))⁻¹) h

/-- `K(σ) = ∫ farK σ`. -/
def farKc (σ : ℝ) : ℝ≥0∞ := ∫⁻ h, farK σ h

theorem measurableSet_far : MeasurableSet {z : R3 | 1 < ‖z‖} :=
  (isOpen_lt continuous_const continuous_norm).measurableSet

theorem measurable_farK (σ : ℝ) : Measurable (farK σ) :=
  (measurable_eNorm.pow_const _).inv.indicator measurableSet_far

theorem farK_le (σ : ℝ) (hσ : 0 < σ) (z : R3) :
    farK σ z ≤ ENNReal.ofReal (2 ^ (3 + 3 * σ)) * ENNReal.ofReal ((1 + ‖z‖) ^ (-(3 + 3 * σ))) := by
  unfold farK
  by_cases hz : 1 < ‖z‖
  · rw [Set.indicator_of_mem (show z ∈ {z : R3 | 1 < ‖z‖} from hz)]
    have hz0 : 0 < ‖z‖ := by linarith
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hz0, ← ENNReal.ofReal_inv_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← Real.mul_rpow (by norm_num) hz0.le]
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  · rw [Set.indicator_of_notMem (show z ∉ {z : R3 | 1 < ‖z‖} from hz)]; positivity

theorem farKc_ne_top {σ : ℝ} (hσ : 0 < σ) : farKc σ ≠ ⊤ := by
  have hfin := finite_integral_one_add_norm (E := R3) (μ := volume) (r := 3 + 3 * σ)
    (by simp; linarith)
  refine (lt_of_le_of_lt (lintegral_mono fun z => farK_le σ hσ z) ?_).ne
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin

/-- The pointwise split of the `t'`-integrand. -/
theorem integrand_le {t' t : ℝ} (htt : t' ≤ t) (f : R3 → ℂ) (x y : R3) :
    ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t') ≤
      ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) +
        4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK t' (x - y)) := by
  by_cases h : 1 < ‖x - y‖
  · refine le_add_left ?_
    unfold farK
    rw [Set.indicator_of_mem (show x - y ∈ {z : R3 | 1 < ‖z‖} from h), div_eq_mul_inv, ← mul_assoc]
    gcongr
    calc ‖f x - f y‖ₑ ^ (3 : ℝ) ≤ (‖f x‖ₑ + ‖f y‖ₑ) ^ (3 : ℝ) :=
          ENNReal.rpow_le_rpow (eNorm_sub_le) (by norm_num)
      _ ≤ _ := UnboundedMagneticStability3D.rpow_three_add_le _ _
  · refine le_add_right ?_
    have h1 : ‖x - y‖ₑ ≤ 1 := by
      rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.2 (not_lt.1 h)
    exact ENNReal.div_le_div_left
      (ENNReal.rpow_le_rpow_of_exponent_ge h1 (by linarith)) _

theorem measurable_integrand (σ : ℝ) {f : R3 → ℂ} (hf : Measurable f) :
    Measurable (fun p : R3 × R3 => ‖f p.1 - f p.2‖ₑ ^ (3 : ℝ) / ‖p.1 - p.2‖ₑ ^ (3 + 3 * σ)) :=
  (((hf.comp measurable_fst).sub (hf.comp measurable_snd)).eNorm.pow_const _).div
    ((measurable_fst.sub measurable_snd).eNorm.pow_const _)

/-- `∫∫ (|f x|³ + |f y|³) farK(x − y) = 2 K ∫ |f|³`. -/
theorem lintegral_far_eq (σ : ℝ) {f : R3 → ℂ} (hf : Measurable f) :
    ∫⁻ x, ∫⁻ y, 4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK σ (x - y)) =
      8 * farKc σ * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hF : Measurable fun x => ‖f x‖ₑ ^ (3 : ℝ) := hf.eNorm.pow_const _
  have hK := measurable_farK σ
  have hKs : Measurable fun p : R3 × R3 => farK σ (p.1 - p.2) :=
    hK.comp (measurable_fst.sub measurable_snd)
  have h1 : ∀ x, ∫⁻ y, farK σ (x - y) = farKc σ := fun x => lintegral_sub_left_eq_self _ x
  have h2 : ∀ y, ∫⁻ x, farK σ (x - y) = farKc σ := fun y => lintegral_sub_right_eq_self _ y
  have hin : ∀ x, ∫⁻ y, 4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK σ (x - y)) =
      4 * (‖f x‖ₑ ^ (3 : ℝ) * farKc σ + ∫⁻ y, ‖f y‖ₑ ^ (3 : ℝ) * farK σ (x - y)) := by
    intro x
    rw [lintegral_const_mul' _ _ (by norm_num)]
    congr 1
    simp_rw [add_mul]
    have hm : Measurable fun y => ‖f x‖ₑ ^ (3 : ℝ) * farK σ (x - y) :=
      measurable_const.mul (hK.comp (measurable_const.sub measurable_id))
    rw [lintegral_add_left hm, lintegral_const_mul (f := fun y => farK σ (x - y))
      _ (hK.comp (measurable_const.sub measurable_id)), h1]
  simp_rw [hin]
  have hm2 : Measurable fun x => ∫⁻ y, ‖f y‖ₑ ^ (3 : ℝ) * farK σ (x - y) :=
    ((hF.comp measurable_snd).mul hKs).lintegral_prod_right'
  rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left (hF.mul_const _),
    lintegral_mul_const _ hF,
    lintegral_lintegral_swap ((hF.comp measurable_snd).mul hKs).aemeasurable]
  rw [lintegral_congr fun y => (lintegral_const_mul (f := fun x => farK σ (x - y)) _
    (hK.comp (measurable_id.sub measurable_const))).trans (by rw [h2])]
  rw [lintegral_mul_const _ hF]
  ring

/-- **The `t'`-seminorm by the `t`-seminorm plus the far part.** -/
theorem slobInt_le {t' t : ℝ} (htt : t' ≤ t) {f : R3 → ℂ} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t')) ≤
      (∫⁻ x, ∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
        8 * farKc t' * ∫⁻ x, ‖f x‖ₑ ^ (3 : ℝ) := by
  have hF : Measurable fun x => ‖f x‖ₑ ^ (3 : ℝ) := hf.eNorm.pow_const _
  have hKs : Measurable fun p : R3 × R3 => farK t' (p.1 - p.2) :=
    (measurable_farK t').comp (measurable_fst.sub measurable_snd)
  have hI := measurable_integrand t hf
  calc _ ≤ ∫⁻ x, ∫⁻ y, (‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) +
          4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK t' (x - y))) :=
        lintegral_mono fun x => lintegral_mono fun y => integrand_le htt f x y
    _ = _ := by
      have hIx : ∀ x, Measurable fun y => ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) :=
        fun x => hI.comp (measurable_const.prodMk measurable_id)
      rw [show (fun x => ∫⁻ y, (‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t) +
          4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK t' (x - y)))) = fun x =>
          (∫⁻ y, ‖f x - f y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)) +
            ∫⁻ y, 4 * ((‖f x‖ₑ ^ (3 : ℝ) + ‖f y‖ₑ ^ (3 : ℝ)) * farK t' (x - y)) from
        funext fun x => lintegral_add_left (hIx x) _]
      rw [lintegral_add_left hI.lintegral_prod_right', lintegral_far_eq t' hf]

/-- **`W^{t,3} ⊂ W^{t',3}`**: `slobNorm t' f ≤ (1 + (8K(t'))^{1/3}) · slobNorm t f`. -/
theorem slobNorm_le_of_le {t' t : ℝ} (ht' : 0 < t') (htt : t' ≤ t) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {f : R3 → ℂ}, AEStronglyMeasurable f volume →
      slobNorm t' f ≤ C * slobNorm t f := by
  refine ⟨1 + (8 * farKc t') ^ (1 / 3 : ℝ), ?_, fun {f} hfa => ?_⟩
  · exact ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ENNReal.mul_ne_top (by norm_num) (farKc_ne_top ht'))⟩
  rw [slobNorm_congr_ae hfa.ae_eq_mk, slobNorm_congr_ae hfa.ae_eq_mk]
  set g := AEStronglyMeasurable.mk f hfa
  have hg : Measurable g := hfa.stronglyMeasurable_mk.measurable
  have hE : (∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) = eLpNorm g 3 volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hg.aestronglyMeasurable]; norm_num
  unfold slobNorm
  set E := eLpNorm g 3 volume
  set D := ∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t)
  set c := (8 * farKc t') ^ (1 / 3 : ℝ)
  have h1 : (∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t')) ^ (1 / 3 : ℝ) ≤
      D ^ (1 / 3 : ℝ) + c * E := by
    calc _ ≤ (D + 8 * farKc t' * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_le_rpow (slobInt_le htt hg) (by norm_num)
      _ ≤ D ^ (1 / 3 : ℝ) + (8 * farKc t' * ∫⁻ x, ‖g x‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ) :=
          ENNReal.rpow_add_le_add_rpow _ _ (by norm_num) (by norm_num)
      _ = _ := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hE]
  calc E + (∫⁻ x, ∫⁻ y, ‖g x - g y‖ₑ ^ (3 : ℝ) / ‖x - y‖ₑ ^ (3 + 3 * t')) ^ (1 / 3 : ℝ)
      ≤ E + (D ^ (1 / 3 : ℝ) + c * E) := by gcongr
    _ ≤ (E + D ^ (1 / 3 : ℝ)) + c * (E + D ^ (1 / 3 : ℝ)) := by
        rw [← add_assoc]; gcongr; exact le_self_add
    _ = (1 + c) * (E + D ^ (1 / 3 : ℝ)) := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticSlobMono3D
