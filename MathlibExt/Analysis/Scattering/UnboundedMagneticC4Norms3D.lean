/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSlobMono3D

/-!
# Unbounded magnetic stability, c4 bridge step 3: the finite norms of A1's rate corollary

For a pair in Haberman's class `𝒜(ε₀, s, t, M)`, the representatives `repPot Pᵢ` (step 2) satisfy
every pointwise and norm hypothesis of A1's `habStep2Bound_rate` at `t' = min(t, s)`:
`HabRateNorms s t' Mc` with one `Mc` depending only on `(ε₀, s, t, M)` (`habRateNorms_rep`), and
`MagCoeff (3/4)`, `A = 0` off `1/2`, `L³(B)` data, `HabAqData 1` (`rateFacts_rep`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D

open MeasureTheory Metric Set
open scoped ENNReal ComplexConjugate
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticC4Rep3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSlobMono3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Rate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticA1Final3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticCGO3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticJIdentity3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticAqPieces3D
open MathlibExt.Analysis.Scattering.HabermanAvgAqGood3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- A summand of a left-associated sum is below the sum. -/
syntax "le_sum_tac" : tactic
macro_rules
  | `(tactic| le_sum_tac) => `(tactic| first
      | exact le_rfl
      | (apply le_add_right; le_sum_tac)
      | (apply le_add_left; le_sum_tac))

theorem slobNorm_conj (σ : ℝ) {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) :
    slobNorm σ (fun x => conj (f x)) = slobNorm σ f := by
  unfold slobNorm
  congr 1
  · exact eLpNorm_congr_norm_ae (Complex.continuous_conj.comp_aestronglyMeasurable hf) hf
      (Filter.Eventually.of_forall fun x => Complex.norm_conj _)
  · congr 1
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    have : ‖conj (f x) - conj (f y)‖ₑ = ‖f x - f y‖ₑ := by
      rw [← map_sub, ← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    rw [this]

theorem slobA_le {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    slobNorm s (fun x => (P.A j x : ℂ)) ≤ ENNReal.ofReal ε₀ :=
  (Finset.single_le_sum (f := fun i => slobNorm s fun x => (P.A i x : ℂ))
    (fun _ _ => zero_le) (Finset.mem_univ j)).trans hP.2.2.1

theorem aesm_ofReal {f : R3 → ℝ} (hf : Measurable f) :
    AEStronglyMeasurable (fun x => (f x : ℂ)) volume :=
  (Complex.measurable_ofReal.comp hf).aestronglyMeasurable

theorem sum_const_le {c : ℝ≥0∞} {F : Fin 3 → ℝ≥0∞} (h : ∀ j, F j ≤ c) : ∑ j, F j ≤ 3 * c := by
  calc ∑ j, F j ≤ ∑ _j : Fin 3, c := Finset.sum_le_sum fun j _ => h j
    _ = 3 * c := by simp [Finset.sum_const, Finset.card_univ]

theorem eLpNorm_sq_le {a : R3 → ℝ} (ha : Measurable a) :
    eLpNorm (fun x => (a x : ℂ) ^ 2) (3 / 2) μB ≤ eLpNorm (fun x => (a x : ℂ)) 3 volume ^ 2 := by
  have h1 : eLpNorm (fun x => (a x : ℂ) ^ 2) (3 / 2) μB =
      eLpNorm (fun x => ‖(a x : ℂ)‖ ^ (2 : ℝ)) (3 / 2) μB :=
    eLpNorm_congr_norm_ae ((aesm_ofReal ha).pow 2).restrict
      ((aesm_ofReal ha).norm.aemeasurable.pow_const _).aestronglyMeasurable.restrict (Filter.Eventually.of_forall fun x => by
      rw [norm_pow, Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.rpow_two])
  have h3 : (3 / 2 : ℝ≥0∞) * ENNReal.ofReal 2 = 3 := by
    rw [ENNReal.ofReal_ofNat, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  rw [h1, eLpNorm_norm_rpow _ (aesm_ofReal ha).restrict (by norm_num), h3]
  have : eLpNorm (fun x => (a x : ℂ)) 3 μB ≤ eLpNorm (fun x => (a x : ℂ)) 3 volume :=
    eLpNorm_mono_measure _ Measure.restrict_le_self
  calc eLpNorm (fun x => (a x : ℂ)) 3 μB ^ (2 : ℝ) ≤ eLpNorm (fun x => (a x : ℂ)) 3 volume ^ (2 : ℝ) :=
        ENNReal.rpow_le_rpow this (by norm_num)
    _ = _ := by rw [ENNReal.rpow_two]

/-- **`HabRateNorms` for the representatives**, at `t' = min(t, s)`, one `Mc` for the class. -/
theorem habRateNorms_rep {ε₀ s t M : ℝ} (hs : 0 < s) (ht : 0 < t) :
    ∃ Mc : ℝ, 0 ≤ Mc ∧ ∀ {P₁ P₂ : MagPot}, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      HabRateNorms s (min t s) Mc (repPot P₁) (repPot P₂) := by
  obtain ⟨C1, hC1, hm1⟩ := slobNorm_le_of_le (lt_min ht hs) (min_le_right t s)
  obtain ⟨C2, hC2, hm2⟩ := slobNorm_le_of_le (lt_min ht hs) (min_le_left t s)
  set e := ENNReal.ofReal ε₀
  set m := ENNReal.ofReal M
  set V := μB univ ^ (1 / (3 / 2 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal)
  have hV : V ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top _ _)
  set Q := 2 * e + C2 * (2 * m) + C1 * (2 * e) + (2 * (3 * (2 * e)) + 3 * (2 * e ^ 2) +
    2 * m * V + 2 * (3 * (2 * m))) with hQ
  have hQt : Q ≠ ⊤ := by
    have he : e ≠ ⊤ := ENNReal.ofReal_ne_top
    have hm : m ≠ ⊤ := ENNReal.ofReal_ne_top
    simp only [hQ]
    finiteness
  refine ⟨Q.toReal, ENNReal.toReal_nonneg, fun {P₁ P₂} h₁ h₂ => ?_⟩
  unfold HabRateNorms
  rw [ENNReal.ofReal_toReal hQt]
  have r₁ := habMagClass_repPot h₁
  have r₂ := habMagClass_repPot h₂
  have mA₁ := repPot_A_measurable P₁
  have mA₂ := repPot_A_measurable P₂
  have mg₁ := repPot_g_measurable P₁
  have mg₂ := repPot_g_measurable P₂
  have mg0₁ := repPot_g0_measurable P₁
  have mg0₂ := repPot_g0_measurable P₂
  set R₁ := repPot P₁
  set R₂ := repPot P₂
  have hdA : ∀ j, slobNorm s (fun x => (R₁.A j x : ℂ) - R₂.A j x) ≤ 2 * e := fun j =>
    (slobNorm_sub_le_ae (aesm_ofReal (mA₁ j)) (aesm_ofReal (mA₂ j)) s).trans
      (by rw [two_mul]; exact add_le_add (slobA_le r₁ j) (slobA_le r₂ j))
  have hdg : ∀ j, slobNorm t (fun x => R₁.g j x - R₂.g j x) ≤ 2 * m := fun j =>
    (slobNorm_sub_le_ae (mg₁ j).aestronglyMeasurable (mg₂ j).aestronglyMeasurable t).trans
      (by rw [two_mul]; exact add_le_add (slobNorm_g_le r₁ j) (slobNorm_g_le r₂ j))
  have he2 : e ≤ 2 * e := by rw [two_mul]; exact le_add_self
  have hm2' : C2 * m ≤ C2 * (2 * m) := by gcongr; rw [two_mul]; exact le_add_self
  have hconj : ∀ {P : MagPot}, HabMagClass ε₀ s t M P → (∀ j, Measurable (P.g j)) → ∀ j,
      slobNorm (min t s) (fun x => conj (P.g j x)) ≤ C2 * m := fun hP hm j => by
    rw [slobNorm_conj _ (hm j).aestronglyMeasurable]
    exact (hm2 (hm j).aestronglyMeasurable).trans (by gcongr; exact slobNorm_g_le hP j)
  have hdata : ∀ {P : MagPot}, HabMagClass ε₀ s t M P → Measurable P.g0 →
      (∀ j, Measurable (P.g j)) → dataNorm (min t s) P.g0 P.g ≤ C2 * m := fun {P} hP h0 hm => by
    unfold dataNorm
    calc slobNorm (min t s) P.g0 + ∑ i, slobNorm (min t s) (P.g i)
        ≤ C2 * slobNorm t P.g0 + ∑ i, C2 * slobNorm t (P.g i) :=
          add_le_add (hm2 h0.aestronglyMeasurable)
            (Finset.sum_le_sum fun i _ => hm2 (hm i).aestronglyMeasurable)
      _ = C2 * (slobNorm t P.g0 + ∑ i, slobNorm t (P.g i)) := by rw [← Finset.mul_sum, mul_add]
      _ ≤ C2 * m := by gcongr; exact hP.2.2.2.2.2.2.2.1
  have hneg : ∀ j, slobNorm s (fun x => (R₂.negA.A j x : ℂ)) ≤ e := fun j => by
    have : (fun x => (R₂.negA.A j x : ℂ)) = fun x => -(R₂.A j x : ℂ) := by
      funext x; simp [MagPot.negA]
    rw [this, slobNorm_neg]; exact slobA_le r₂ j
  have hL3 : ∀ {P : MagPot}, HabMagClass ε₀ s t M P → ∀ j,
      eLpNorm (fun x => (P.A j x : ℂ)) 3 volume ≤ e := fun hP j => eLpNorm_A_le hP j
  have hHD : stepZeroHDat R₁ R₂ ≤ 2 * (3 * (2 * e)) + 3 * (2 * e ^ 2) + 2 * m * V +
      2 * (3 * (2 * m)) := by
    unfold stepZeroHDat
    gcongr
    · refine sum_const_le fun j => ?_
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
        (le_self_add.trans (hdA j))
    · refine sum_const_le fun j => ?_
      calc _ ≤ eLpNorm (fun x => (R₁.A j x : ℂ) ^ 2) (3 / 2) μB +
            eLpNorm (fun x => (R₂.A j x : ℂ) ^ 2) (3 / 2) μB :=
            eLpNorm_sub_le (μ := μB) (p := 3 / 2) (f := fun x => (R₁.A j x : ℂ) ^ 2)
              (g := fun x => (R₂.A j x : ℂ) ^ 2)
              (by rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]; norm_num)
        _ ≤ e ^ 2 + e ^ 2 := add_le_add ((eLpNorm_sq_le (mA₁ j)).trans (by gcongr; exact hL3 r₁ j))
              ((eLpNorm_sq_le (mA₂ j)).trans (by gcongr; exact hL3 r₂ j))
        _ = 2 * e ^ 2 := by rw [two_mul]
    · calc _ ≤ eLpNorm (fun x => R₁.g0 x - R₂.g0 x) 3 μB * V :=
            eLpNorm_le_eLpNorm_mul_rpow_measure_univ
              (ENNReal.div_le_of_le_mul (by norm_num))
              (mg0₁.sub mg0₂).aestronglyMeasurable.restrict
        _ ≤ 2 * m * V := by
            gcongr
            refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
            refine le_self_add.trans ((slobNorm_sub_le_ae mg0₁.aestronglyMeasurable
              mg0₂.aestronglyMeasurable t).trans ?_)
            rw [two_mul]; exact add_le_add (slobNorm_g0_le r₁) (slobNorm_g0_le r₂)
    · refine sum_const_le fun j => ?_
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_self_add.trans (hdg j))
  refine ⟨fun j => (hdA j).trans (by le_sum_tac), fun j => ?_, fun j => ?_, fun j => ?_,
    fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, hHD.trans (by le_sum_tac), ?_, ?_,
    fun j => ?_⟩
  · exact (hm2 ((mg₁ j).sub (mg₂ j)).aestronglyMeasurable).trans
      ((show C2 * slobNorm t (fun x => R₁.g j x - R₂.g j x) ≤ C2 * (2 * m) by
        gcongr; exact hdg j).trans (by le_sum_tac))
  · exact (slobA_le r₁ j).trans (he2.trans (by le_sum_tac))
  · exact (slobA_le r₂ j).trans (he2.trans (by le_sum_tac))
  · exact (hneg j).trans (he2.trans (by le_sum_tac))
  · exact (hconj r₁ mg₁ j).trans (hm2'.trans (by le_sum_tac))
  · exact (hconj r₂ mg₂ j).trans (hm2'.trans (by le_sum_tac))
  · exact (hm1 (show AEStronglyMeasurable (potDiff R₁ R₂ j) volume from
      (aesm_ofReal (mA₁ j)).sub (aesm_ofReal (mA₂ j)))).trans
      ((show C1 * slobNorm s (potDiff R₁ R₂ j) ≤ C1 * (2 * e) by gcongr; exact hdA j).trans
        (by le_sum_tac))
  · exact (hdata r₁ mg0₁ mg₁).trans (hm2'.trans (by le_sum_tac))
  · exact (hdata r₂ mg0₂ mg₂).trans (hm2'.trans (by le_sum_tac))
  · exact ((le_self_add : eLpNorm (potDiff R₁ R₂ j) 3 volume ≤ slobNorm s (potDiff R₁ R₂ j)).trans
      (hdA j)).trans (by le_sum_tac)

theorem memLp_threeHalves_of_ball {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 3 volume)
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : MemLp f (3 / 2) volume := by
  set S := Metric.closedBall (0 : R3) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfi := ae_eq_indicator_of_ball h
  show eLpNorm f (3 / 2) volume < ⊤
  rw [eLpNorm_congr_ae hfi, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := 3 / 2) (q := 3)
    (ENNReal.div_le_of_le_mul (by norm_num)) hf.aestronglyMeasurable.restrict).trans_lt
    (ENNReal.mul_lt_top ?_ ?_)
  · exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt hf.eLpNorm_lt_top
  · exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)

/-- **The pointwise and integrability hypotheses of the rate corollary** for a representative. -/
theorem rateFacts_rep {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    MagCoeff (repPot P) (3 / 4) ∧ (∀ j x, 1 / 2 < ‖x‖ → (repPot P).A j x = 0) ∧
      MemLp (repPot P).g0 3 μB ∧ (∀ j, MemLp ((repPot P).g j) 3 μB) ∧
      (∀ j, Measurable ((repPot P).A j)) ∧ HabAqData 1 (repPot P).g0 (repPot P).g ∧
      (∀ x, 3 / 4 < ‖x‖ → (repPot P).g0 x = 0) ∧ (∀ j x, 3 / 4 < ‖x‖ → (repPot P).g j x = 0) := by
  have r := habMagClass_repPot hP
  have hsupp : ∀ {f : R3 → ℂ}, (∀ x, 3 / 4 < ‖x‖ → f x = 0) →
      Function.support f ⊆ Metric.closedBall 0 1 := fun {f} hf x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hc
    exact hx (hf x (by linarith [not_le.1 hc]))
  refine ⟨⟨fun j => memLp_ofReal_A r j, fun j => r.2.2.2.2.1 j,
    memLp_threeHalves_of_ball r.2.2.2.1 r.2.2.2.2.2.1,
    fun j x hx => repPot_A_zero P j (by linarith), fun x hx => repPot_g0_zero P hx,
    fun j x hx => repPot_g_zero P j hx⟩, fun j x hx => repPot_A_zero P j hx,
    r.2.2.2.1.restrict _, fun j => (r.2.2.2.2.1 j).restrict _, repPot_A_measurable P,
    ⟨integrable_of_ball r.2.2.2.1 r.2.2.2.2.2.1, repPot_g0_measurable P,
      hsupp fun x hx => repPot_g0_zero P hx, fun i => ⟨integrable_of_ball (r.2.2.2.2.1 i)
        (r.2.2.2.2.2.2.1 i), repPot_g_measurable P i, hsupp fun x hx => repPot_g_zero P i hx⟩⟩,
    fun x hx => repPot_g0_zero P hx, fun j x hx => repPot_g_zero P j hx⟩

end MathlibExt.Analysis.Scattering.UnboundedMagneticC4Norms3D
