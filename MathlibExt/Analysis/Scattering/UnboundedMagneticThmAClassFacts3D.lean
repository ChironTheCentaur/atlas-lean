/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D

/-!
# Unbounded magnetic stability, A3 inputs c1, c2, q1: class facts

For `f ∈ L³` vanishing a.e. off `B(0,R)`: `‖f‖₁ ≤ |B(0,R)|^{2/3} ‖f‖₃` and `f ∈ L¹`
(`eLpNorm_one_le_of_ball`, `integrable_of_ball`). Hence for a pair in Haberman's class:

* c1 `measurable_fourier_hDiff`: `𝓕(A₁ⱼ − A₂ⱼ)` is continuous, so measurable;
* q1 `measurable_qHat_diff`: `q̂` of the difference is continuous, so measurable;
* c2 `sum_norm_fourier_hDiff_sq_le`: `∑ⱼ |Ĥⱼ(k)|² ≤ K²` with
  `K = √3 · |B(0,1/2)|^{2/3} · 2ε₀` (`‖Aᵢⱼ‖₃ ≤ slobNorm ≤ ε₀`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

open MeasureTheory Set Real
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticQRate3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem ae_eq_indicator_of_ball {f : R3 → ℂ} {R : ℝ}
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = 0) :
    f =ᵐ[volume] (Metric.closedBall (0 : R3) R).indicator f := by
  filter_upwards [h] with x hx
  by_cases hm : x ∈ Metric.closedBall (0 : R3) R
  · rw [indicator_of_mem hm]
  · rw [indicator_of_notMem hm, hx hm]

theorem eLpNorm_one_le_of_ball {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 3 volume)
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = 0) :
    eLpNorm f 1 volume ≤
      eLpNorm f 3 volume * volume (Metric.closedBall (0 : R3) R) ^ (2 / 3 : ℝ) := by
  set S := Metric.closedBall (0 : R3) R
  have hS : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hfi := ae_eq_indicator_of_ball h
  rw [eLpNorm_congr_ae hfi, eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet]
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  calc eLpNorm f 1 (volume.restrict S)
      ≤ eLpNorm f 3 (volume.restrict S) * (volume.restrict S) univ ^
          (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) :=
        eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num) hf.aestronglyMeasurable.restrict
    _ ≤ eLpNorm f 3 volume * volume S ^ (2 / 3 : ℝ) := by
        rw [Measure.restrict_apply_univ]
        have e : (1 / (1 : ℝ≥0∞).toReal - 1 / (3 : ℝ≥0∞).toReal) = (2 / 3 : ℝ) := by norm_num
        rw [e]
        gcongr
        exact Measure.restrict_le_self

theorem memLp_one_of_ball {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 3 volume)
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : MemLp f 1 volume :=
  (eLpNorm_one_le_of_ball hf h).trans_lt (ENNReal.mul_lt_top hf.eLpNorm_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne))

theorem integrable_of_ball {f : R3 → ℂ} {R : ℝ} (hf : MemLp f 3 volume)
    (h : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) R → f x = 0) : Integrable f :=
  memLp_one_iff_integrable.1 (memLp_one_of_ball hf h)

theorem memLp_ofReal_A {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    MemLp (fun x => (P.A j x : ℂ)) 3 volume := by
  have := (hP.1 j)
  exact this.ofReal

theorem ae_A_zero {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (1 / 2) → (P.A j x : ℂ) = 0 := by
  filter_upwards [hP.2.1 j] with x hx hm
  rw [hx hm, Complex.ofReal_zero]

theorem hDiff_ofReal (P₁ P₂ : MagPot) (j : Fin 3) :
    (fun x => (hDiff P₁ P₂ j x : ℂ)) = fun x => (P₁.A j x : ℂ) - P₂.A j x := by
  funext x; simp [hDiff]

theorem integrable_hDiff {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (j : Fin 3) :
    Integrable fun x => (hDiff P₁ P₂ j x : ℂ) := by
  rw [hDiff_ofReal]
  exact (integrable_of_ball (memLp_ofReal_A h₁ j) (ae_A_zero h₁ j)).sub
    (integrable_of_ball (memLp_ofReal_A h₂ j) (ae_A_zero h₂ j))

/-- **c1.** -/
theorem measurable_fourier_hDiff {ε₀ s t M : ℝ} {P₁ P₂ : MagPot}
    (h₁ : HabMagClass ε₀ s t M P₁) (h₂ : HabMagClass ε₀ s t M P₂) (j : Fin 3) :
    Measurable (𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ))) :=
  (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) (integrable_hDiff h₁ h₂ j)).measurable

theorem eLpNorm_A_le {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    eLpNorm (fun x => (P.A j x : ℂ)) 3 volume ≤ ENNReal.ofReal ε₀ := by
  refine le_trans ?_ hP.2.2.1
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => slobNorm s fun x => (P.A i x : ℂ))
    (fun _ _ => zero_le) (Finset.mem_univ j))
  exact le_self_add

/-- The constant of c2: `K = √3 · (|B(0,1/2)|^{2/3} · 2ε₀)`. -/
def classK (ε₀ : ℝ) : ℝ :=
  Real.sqrt 3 * (ENNReal.ofReal (2 * ε₀) *
    volume (Metric.closedBall (0 : R3) (1 / 2)) ^ (2 / 3 : ℝ)).toReal

theorem classK_nonneg (ε₀ : ℝ) : 0 ≤ classK ε₀ := by unfold classK; positivity

theorem norm_fourier_hDiff_le {ε₀ s t M : ℝ} (hε₀ : 0 ≤ ε₀) {P₁ P₂ : MagPot}
    (h₁ : HabMagClass ε₀ s t M P₁) (h₂ : HabMagClass ε₀ s t M P₂) (j : Fin 3) (k : R3) :
    ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ≤ (ENNReal.ofReal (2 * ε₀) *
      volume (Metric.closedBall (0 : R3) (1 / 2)) ^ (2 / 3 : ℝ)).toReal := by
  set H := fun x => (hDiff P₁ P₂ j x : ℂ)
  have hHi := integrable_hDiff h₁ h₂ j
  have hm1 := memLp_ofReal_A h₁ j
  have hm2 := memLp_ofReal_A h₂ j
  have hH3 : MemLp H 3 volume := by rw [show H = _ from hDiff_ofReal P₁ P₂ j]; exact hm1.sub hm2
  have hz : ∀ᵐ x ∂volume, x ∉ Metric.closedBall (0 : R3) (1 / 2) → H x = 0 := by
    filter_upwards [ae_A_zero h₁ j, ae_A_zero h₂ j] with x hx1 hx2 hm
    have e := congrFun (hDiff_ofReal P₁ P₂ j) x
    simp only [H] at e ⊢
    rw [e, hx1 hm, hx2 hm, sub_zero]
  have h3 : eLpNorm H 3 volume ≤ ENNReal.ofReal (2 * ε₀) := by
    rw [show H = _ from hDiff_ofReal P₁ P₂ j]
    calc eLpNorm (fun x => (P₁.A j x : ℂ) - P₂.A j x) 3 volume
        ≤ eLpNorm (fun x => (P₁.A j x : ℂ)) 3 volume +
            eLpNorm (fun x => (P₂.A j x : ℂ)) 3 volume :=
          eLpNorm_sub_le (f := fun x => (P₁.A j x : ℂ)) (g := fun x => (P₂.A j x : ℂ))
            (by norm_num)
      _ ≤ ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀ :=
          add_le_add (eLpNorm_A_le h₁ j) (eLpNorm_A_le h₂ j)
      _ = ENNReal.ofReal (2 * ε₀) := by
          rw [← ENNReal.ofReal_add hε₀ hε₀, two_mul]
  have h1 : eLpNorm H 1 volume ≤ ENNReal.ofReal (2 * ε₀) *
      volume (Metric.closedBall (0 : R3) (1 / 2)) ^ (2 / 3 : ℝ) :=
    (eLpNorm_one_le_of_ball hH3 hz).trans (by gcongr)
  have hfin : ENNReal.ofReal (2 * ε₀) * volume (Metric.closedBall (0 : R3) (1 / 2)) ^
      (2 / 3 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) measure_closedBall_lt_top.ne)
  calc ‖𝓕 H k‖ ≤ ∫ x, ‖H x‖ := Real.norm_fourier_le_integral_norm H k
    _ = (eLpNorm H 1 volume).toReal := by
        rw [integral_norm_eq_lintegral_eNorm hHi.1, eLpNorm_one_eq_lintegral_eNorm hHi.1]
    _ ≤ _ := ENNReal.toReal_mono hfin h1

/-- **c2.** `∑ⱼ |Ĥⱼ(k)|² ≤ (classK ε₀)²`. -/
theorem sum_norm_fourier_hDiff_sq_le {ε₀ s t M : ℝ} (hε₀ : 0 ≤ ε₀) {P₁ P₂ : MagPot}
    (h₁ : HabMagClass ε₀ s t M P₁) (h₂ : HabMagClass ε₀ s t M P₂) (k : R3) :
    ∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ^ 2 ≤ classK ε₀ ^ 2 := by
  set c := (ENNReal.ofReal (2 * ε₀) *
    volume (Metric.closedBall (0 : R3) (1 / 2)) ^ (2 / 3 : ℝ)).toReal
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  calc ∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ^ 2 ≤ ∑ _j : Fin 3, c ^ 2 :=
        Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_hDiff_le hε₀ h₁ h₂ j k) 2
    _ = classK ε₀ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, classK, mul_pow,
          Real.sq_sqrt (by norm_num)]
        simp [c]

theorem integrable_g0 {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    Integrable P.g0 := by
  refine integrable_of_ball (R := 3 / 4) hP.2.2.2.1 ?_
  exact hP.2.2.2.2.2.1

theorem integrable_g {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    Integrable (P.g j) :=
  integrable_of_ball (R := 3 / 4) (hP.2.2.2.2.1 j) (hP.2.2.2.2.2.2.1 j)

theorem continuous_fourier_of_integrable {f : R3 → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (by exact continuous_inner) hf

/-- **q1.** -/
theorem measurable_qHat_diff {ε₀ s t M : ℝ} {P₁ P₂ : MagPot}
    (h₁ : HabMagClass ε₀ s t M P₁) (h₂ : HabMagClass ε₀ s t M P₂) :
    Measurable (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) := by
  have h0 : Continuous (𝓕 (g0Diff P₁ P₂)) :=
    continuous_fourier_of_integrable ((integrable_g0 h₁).sub (integrable_g0 h₂))
  have hj : ∀ j, Continuous (𝓕 (gDiff P₁ P₂ j)) := fun j =>
    continuous_fourier_of_integrable ((integrable_g h₁ j).sub (integrable_g h₂ j))
  have hc : Continuous (qHat (g0Diff P₁ P₂) (gDiff P₁ P₂)) := by
    unfold qHat
    fun_prop
  exact hc.measurable

end MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D
