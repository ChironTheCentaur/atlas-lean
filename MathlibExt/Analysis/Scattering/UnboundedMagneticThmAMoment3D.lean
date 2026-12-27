/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeExport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticGaugeFourier3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticSrcHighData3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

/-!
# Unbounded magnetic stability, Theorem A inputs c3 and q2: the Fourier moments of the class

Rows c3 and q2 of `HANDOFF_ASSEMBLY.md` §5: for `0 < s' < s`, `s' < 1`, one `B` (depending only on
`s, s', ε₀`, resp. `t, s', M`) with

* `∫ |k|^{2s'} ∑ⱼ |Ĥⱼ(k)|² ≤ B`, `H = A₁ − A₂` (`curlMoment_le`, the third field of
  `CurlPairInput`), and
* `∫ |k|^{2s'} (|ĝ₀(k)|² + ∑ⱼ |ĝⱼ(k)|²) ≤ B` for the `q`-representation differences
  (`qMoment_le`, the second field of `QPairInput`),

for every pair in Haberman's class. From MS8 G5b (`exists_lintegral_moment_le`, which needs a
MEASURABLE function vanishing everywhere off the ball) through an a.e. representative
(`moment_le_ae`), and Minkowski for `slobNorm` up to a.e. equality (`slobNorm_sub_le_ae`).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D

open MeasureTheory Metric
open scoped ENNReal FourierTransform
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSrcSplit3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAWiring3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticThmAClassFacts3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- MS8 G5b for a.e.-strongly-measurable `f` vanishing a.e. off the ball. -/
theorem moment_le_ae {s s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1) (R : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ f : R3 → ℂ, AEStronglyMeasurable f → Integrable f →
      (∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) R → f x = 0) →
        ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) ≤
          C * slobNorm s f ^ (2 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_lintegral_moment_le hs' hss hs'1 R
  refine ⟨C, hC, fun f hf hi hz => ?_⟩
  set g := (closedBall (0 : R3) R).indicator hf.mk
  have hgm : Measurable g := hf.stronglyMeasurable_mk.measurable.indicator measurableSet_closedBall
  have hfg : f =ᵐ[volume] g :=
    (ae_eq_indicator_of_ball hz).trans (hf.ae_eq_mk.indicator (s := closedBall (0 : R3) R))
  have hg0 : ∀ x, R < ‖x‖ → g x = 0 := fun x hx =>
    Set.indicator_of_notMem (by rwa [mem_closedBall_zero_iff, not_le]) _
  rw [fourier_congr_ae hfg, slobNorm_congr_ae hfg]
  exact h g hgm (hi.congr hfg) hg0

theorem slobNorm_neg (σ : ℝ) (f : R3 → ℂ) : slobNorm σ (fun x => -f x) = slobNorm σ f := by
  unfold slobNorm
  congr 1
  · exact eLpNorm_neg f 3 volume
  · congr 1
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    rw [neg_sub_neg, eNorm_sub_rev]

/-- Minkowski for `slobNorm` (difference form), up to a.e. equality. -/
theorem slobNorm_sub_le_ae {f₁ f₂ : R3 → ℂ} (h₁ : AEStronglyMeasurable f₁)
    (h₂ : AEStronglyMeasurable f₂) (σ : ℝ) :
    slobNorm σ (fun x => f₁ x - f₂ x) ≤ slobNorm σ f₁ + slobNorm σ f₂ := by
  have he : (fun x => f₁ x - f₂ x) =ᵐ[volume] fun x =>
      AEStronglyMeasurable.mk f₁ h₁ x + (fun y => -AEStronglyMeasurable.mk f₂ h₂ y) x := by
    filter_upwards [h₁.ae_eq_mk, h₂.ae_eq_mk] with x e1 e2
    rw [e1, e2, sub_eq_add_neg]
  rw [slobNorm_congr_ae he, slobNorm_congr_ae h₁.ae_eq_mk, slobNorm_congr_ae h₂.ae_eq_mk,
    ← slobNorm_neg σ (AEStronglyMeasurable.mk f₂ h₂)]
  exact slobNorm_add_le' h₁.stronglyMeasurable_mk.measurable
    h₂.stronglyMeasurable_mk.measurable.neg σ

theorem enorm_rpow_two (z : ℂ) : ‖z‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.rpow_two, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

theorem measurable_moment_term {f : R3 → ℂ} (hf : Integrable f) (s' : ℝ) :
    Measurable fun k : R3 => ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 f k‖ₑ ^ (2 : ℝ) := by
  have hc := UnboundedMagneticThmAClassFacts3D.continuous_fourier_of_integrable hf
  exact (ENNReal.measurable_ofReal.comp (measurable_norm.pow_const _)).mul
    (hc.measurable.eNorm.pow_const _)

/-- **Row c3**: `∫ |k|^{2s'} ∑ⱼ |Ĥⱼ|² ≤ B` on the class, `H = A₁ − A₂`. -/
theorem curlMoment_le {ε₀ s t M s' : ℝ} (hs' : 0 < s') (hss : s' < s) (hs'1 : s' < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
        ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, h⟩ := moment_le_ae hs' hss hs'1 (1 / 2)
  set a := ENNReal.ofReal ε₀ + ENNReal.ofReal ε₀
  have hX : 3 * C * a ^ (2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp [a]))
  refine ⟨(3 * C * a ^ (2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun P₁ P₂ h₁ h₂ => ?_⟩
  rw [ENNReal.ofReal_toReal hX]
  have hj : ∀ j, ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
      ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ₑ ^ (2 : ℝ) ≤ C * a ^ (2 : ℝ) := fun j => by
    refine (h _ (integrable_hDiff h₁ h₂ j).aestronglyMeasurable (integrable_hDiff h₁ h₂ j) ?_).trans
      ?_
    · filter_upwards [ae_A_zero h₁ j, ae_A_zero h₂ j] with x e1 e2 hx
      simp only [hDiff, Complex.ofReal_sub, e1 hx, e2 hx, sub_zero]
    · gcongr
      rw [hDiff_ofReal]
      refine (slobNorm_sub_le_ae (memLp_ofReal_A h₁ j).aestronglyMeasurable
        (memLp_ofReal_A h₂ j).aestronglyMeasurable s).trans (add_le_add ?_ ?_)
      · exact (Finset.single_le_sum (f := fun i => slobNorm s fun x => (P₁.A i x : ℂ))
          (fun _ _ => zero_le) (Finset.mem_univ j)).trans h₁.2.2.1
      · exact (Finset.single_le_sum (f := fun i => slobNorm s fun x => (P₂.A i x : ℂ))
          (fun _ _ => zero_le) (Finset.mem_univ j)).trans h₂.2.2.1
  calc ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
        ENNReal.ofReal (∑ j, ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ ^ 2)
      = ∫⁻ k, ∑ j, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
          ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ₑ ^ (2 : ℝ) := by
        refine lintegral_congr fun k => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
        simp only [enorm_rpow_two]
    _ = ∑ j, ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) *
          ‖𝓕 (fun x => (hDiff P₁ P₂ j x : ℂ)) k‖ₑ ^ (2 : ℝ) :=
        lintegral_finsetSum _ fun j _ => measurable_moment_term (integrable_hDiff h₁ h₂ j) s'
    _ ≤ ∑ _j : Fin 3, C * a ^ (2 : ℝ) := Finset.sum_le_sum fun j _ => hj j
    _ = 3 * C * a ^ (2 : ℝ) := by simp [mul_assoc]

theorem ae_g0Diff_zero {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) :
    ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → g0Diff P₁ P₂ x = 0 := by
  filter_upwards [h₁.2.2.2.2.2.1, h₂.2.2.2.2.2.1] with x e1 e2 hx
  simp only [g0Diff, e1 hx, e2 hx, sub_zero]

theorem ae_gDiff_zero {ε₀ s t M : ℝ} {P₁ P₂ : MagPot} (h₁ : HabMagClass ε₀ s t M P₁)
    (h₂ : HabMagClass ε₀ s t M P₂) (j : Fin 3) :
    ∀ᵐ x ∂volume, x ∉ closedBall (0 : R3) (3 / 4) → gDiff P₁ P₂ j x = 0 := by
  filter_upwards [h₁.2.2.2.2.2.2.1 j, h₂.2.2.2.2.2.2.1 j] with x e1 e2 hx
  simp only [gDiff, e1 hx, e2 hx, sub_zero]

theorem slobNorm_g0_le {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) :
    slobNorm t P.g0 ≤ ENNReal.ofReal M :=
  le_self_add.trans hP.2.2.2.2.2.2.2.1

theorem slobNorm_g_le {ε₀ s t M : ℝ} {P : MagPot} (hP : HabMagClass ε₀ s t M P) (j : Fin 3) :
    slobNorm t (P.g j) ≤ ENNReal.ofReal M :=
  ((Finset.single_le_sum (f := fun i => slobNorm t (P.g i)) (fun _ _ => zero_le)
    (Finset.mem_univ j)).trans le_add_self).trans hP.2.2.2.2.2.2.2.1

/-- **Row q2**: `∫ |k|^{2s'} (|ĝ₀|² + ∑ⱼ |ĝⱼ|²) ≤ B` on the class (differences), `s' < t`. -/
theorem qMoment_le {ε₀ s t M s' : ℝ} (hs' : 0 < s') (hst : s' < t) (hs'1 : s' < 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ P₁ P₂ : MagPot, HabMagClass ε₀ s t M P₁ → HabMagClass ε₀ s t M P₂ →
      ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ENNReal.ofReal (‖𝓕 (g0Diff P₁ P₂) k‖ ^ 2 +
        ∑ j, ‖𝓕 (gDiff P₁ P₂ j) k‖ ^ 2) ≤ ENNReal.ofReal B := by
  obtain ⟨C, hC, h⟩ := moment_le_ae hs' hst hs'1 (3 / 4)
  set a := ENNReal.ofReal M + ENNReal.ofReal M
  have hX : 4 * C * a ^ (2 : ℝ) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) hC)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by simp [a]))
  refine ⟨(4 * C * a ^ (2 : ℝ)).toReal, ENNReal.toReal_nonneg, fun P₁ P₂ h₁ h₂ => ?_⟩
  rw [ENNReal.ofReal_toReal hX]
  have hi0 : Integrable (g0Diff P₁ P₂) := (integrable_g0 h₁).sub (integrable_g0 h₂)
  have hij : ∀ j, Integrable (gDiff P₁ P₂ j) := fun j => (integrable_g h₁ j).sub (integrable_g h₂ j)
  have h0 : ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (g0Diff P₁ P₂) k‖ₑ ^ (2 : ℝ) ≤
      C * a ^ (2 : ℝ) := by
    refine (h _ hi0.aestronglyMeasurable hi0 (ae_g0Diff_zero h₁ h₂)).trans ?_
    gcongr
    exact (slobNorm_sub_le_ae h₁.2.2.2.1.aestronglyMeasurable h₂.2.2.2.1.aestronglyMeasurable
      t).trans (add_le_add (slobNorm_g0_le h₁) (slobNorm_g0_le h₂))
  have hj : ∀ j, ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (gDiff P₁ P₂ j) k‖ₑ ^ (2 : ℝ) ≤
      C * a ^ (2 : ℝ) := fun j => by
    refine (h _ (hij j).aestronglyMeasurable (hij j) (ae_gDiff_zero h₁ h₂ j)).trans ?_
    gcongr
    exact (slobNorm_sub_le_ae (h₁.2.2.2.2.1 j).aestronglyMeasurable
      (h₂.2.2.2.2.1 j).aestronglyMeasurable t).trans
      (add_le_add (slobNorm_g_le h₁ j) (slobNorm_g_le h₂ j))
  calc ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ENNReal.ofReal (‖𝓕 (g0Diff P₁ P₂) k‖ ^ 2 +
        ∑ j, ‖𝓕 (gDiff P₁ P₂ j) k‖ ^ 2)
      = ∫⁻ k, (ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (g0Diff P₁ P₂) k‖ₑ ^ (2 : ℝ) +
          ∑ j, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (gDiff P₁ P₂ j) k‖ₑ ^ (2 : ℝ)) := by
        refine lintegral_congr fun k => ?_
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), mul_add, Finset.mul_sum]
        simp only [enorm_rpow_two]
    _ = (∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (g0Diff P₁ P₂) k‖ₑ ^ (2 : ℝ)) +
          ∑ j, ∫⁻ k, ENNReal.ofReal (‖k‖ ^ (2 * s')) * ‖𝓕 (gDiff P₁ P₂ j) k‖ₑ ^ (2 : ℝ) := by
        rw [lintegral_add_left (measurable_moment_term hi0 s'),
          lintegral_finsetSum _ fun j _ => measurable_moment_term (hij j) s']
    _ ≤ C * a ^ (2 : ℝ) + ∑ _j : Fin 3, C * a ^ (2 : ℝ) :=
        add_le_add h0 (Finset.sum_le_sum fun j _ => hj j)
    _ = 4 * C * a ^ (2 : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticThmAMoment3D
