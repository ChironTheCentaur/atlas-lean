/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticDyadicU1i3D

/-!
# Unbounded magnetic stability, MS2: Lemma U1(i) for full `u, v`

`habU1_full`: `τ |∫ A_{≤2^K} u conj v| ≤ C (‖A‖₃ + D_s(A)^{1/3}) X(u)^{1/2} X(v)^{1/2}` for Schwartz
`u, v` (not only their low-modulation parts), uniformly in `K`, `τ ≥ 8` and the frame. Haberman's
split (H:l.927-937): `u = Q_l u + Q_h u`; the `Q_h` terms by the high-modulation estimate and
Strichartz, the low–low term by `habU1i_slob`.
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem ofReal_mul_rpow_five {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal 5 ^ (1 / 2 : ℝ) := by
  have e : ENNReal.ofReal τ = ENNReal.ofReal (τ ^ 2) ^ (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hτ.le]
  rw [e, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2; field_simp

/-- A Hölder bound `‖∫ a f conj g‖ₑ ≤ ‖a‖₃ ‖g‖₆ ‖f‖₂`. -/
theorem enorm_integral_mul_conj_le {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, a x * f x * conj (g x)‖ₑ ≤
      eLpNorm a 3 volume * eLpNorm g 6 volume * eLpNorm f 2 volume := by
  calc ‖∫ x, a x * f x * conj (g x)‖ₑ ≤ ∫⁻ x, ‖a x‖ₑ * ‖g x‖ₑ * ‖f x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext x
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]; ring
    _ ≤ _ := lintegral_mul3_le ha hg hf

/-- The same with the `L⁶` factor on the left function. -/
theorem enorm_integral_mul_conj_le' {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (hf : AEStronglyMeasurable f volume) (hg : AEStronglyMeasurable g volume) :
    ‖∫ x, a x * f x * conj (g x)‖ₑ ≤
      eLpNorm a 3 volume * eLpNorm f 6 volume * eLpNorm g 2 volume := by
  calc ‖∫ x, a x * f x * conj (g x)‖ₑ ≤ ∫⁻ x, ‖a x‖ₑ * ‖f x‖ₑ * ‖g x‖ₑ := by
        refine (eNorm_integral_le_lintegral_eNorm _).trans (le_of_eq ?_)
        congr 1; funext x
        rw [eNorm_mul, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, ofReal_norm]
    _ ≤ _ := lintegral_mul3_le ha hf hg

theorem integrable_mul_conj_of {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (hf : AEStronglyMeasurable f volume)
    (hf6 : eLpNorm f 6 volume ≠ ⊤) (hg : AEStronglyMeasurable g volume)
    (hg2 : eLpNorm g 2 volume ≠ ⊤) : Integrable (fun x => a x * f x * conj (g x)) := by
  have hgc : AEStronglyMeasurable (fun x => conj (g x)) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg)
  have := integrable_mul_mul ha ha3 hf hf6 hgc (by rwa [eLpNorm_conj])
  exact this.congr (Filter.Eventually.of_forall fun x => by simp only; ring)

theorem integrable_mul_conj_of' {a f g : R3 → ℂ} (ha : AEStronglyMeasurable a volume)
    (ha3 : eLpNorm a 3 volume ≠ ⊤) (hf : AEStronglyMeasurable f volume)
    (hf2 : eLpNorm f 2 volume ≠ ⊤) (hg : AEStronglyMeasurable g volume)
    (hg6 : eLpNorm g 6 volume ≠ ⊤) : Integrable (fun x => a x * f x * conj (g x)) := by
  have hgc : AEStronglyMeasurable (fun x => conj (g x)) volume :=
    (Complex.continuous_conj.comp_aestronglyMeasurable hg)
  have := integrable_mul_mul ha ha3 hgc (by rwa [eLpNorm_conj]) hf hf2
  exact this.congr (Filter.Eventually.of_forall fun x => by simp only; ring)

/-- **Lemma U1(i), first half, for full `u, v`**: `τ ‖A_{≤2^K}‖_{τ,U} ≤ C ‖A‖_{W^{s,3}}`. -/
theorem habU1_full {a s : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < s)
    (h2 : 1 / 3 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD s A ≠ ⊤ → ∀ (K : ℕ) (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, lpLow ((2 : ℝ) ^ K) A x * u x * conj (v x)‖ₑ ≤
        C * (eLpNorm A 3 volume + slobD s A ^ (1 / 3 : ℝ)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set Lb := ∫⁻ z, ‖𝓕⁻ (lpBump : R3 → ℂ) z‖ₑ
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  refine ⟨dyConst s a + S5 * Lb * (C13 + L), ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨(dyConst_lt_top (by linarith) hs1).ne, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
      lintegral_fourierInv_lpBump_lt_top.ne) (ENNReal.add_ne_top.2 ⟨hC13, habLowConst_ne_top⟩)
  intro τ hτ8 F A hA hA3 hD K u v
  have hτ : 0 < τ := by linarith
  set B := lpLow ((2 : ℝ) ^ K) A
  set ul := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set uh := habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set vl := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set vh := habHighPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xv := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set A3 := eLpNorm A 3 volume
  set D3 := slobD s A ^ (1 / 3 : ℝ)
  have hN : (0 : ℝ) < 2 ^ K := by positivity
  have hBm : AEStronglyMeasurable B volume := (continuous_lpLow hN hA).aestronglyMeasurable
  have hB3 : eLpNorm B 3 volume ≤ Lb * A3 := eLpNorm_lpLow_le hN hA
  have hB3f : eLpNorm B 3 volume ≠ ⊤ :=
    (hB3.trans_lt (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3)).ne
  have hS := measurableSet_habLow τ F
  have fu := habPiece_facts hτ F hS subset_rfl (𝓕 u : 𝓢(R3, ℂ))
  have fv := habPiece_facts hτ F hS subset_rfl (𝓕 v : 𝓢(R3, ℂ))
  have huh2 : eLpNorm uh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 u : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 u : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hvh2 : eLpNorm vh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 v : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 v : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have huhm : AEStronglyMeasurable uh volume := (continuous_habHighPart τ F u).aestronglyMeasurable
  have hvhm : AEStronglyMeasurable vh volume := (continuous_habHighPart τ F v).aestronglyMeasurable
  have hv6 : eLpNorm (⇑v) 6 volume ≠ ⊤ := (v.memLp 6).eLpNorm_ne_top
  have I1 : Integrable (fun x => B x * uh x * conj (v x)) :=
    integrable_mul_conj_of' hBm hB3f huhm huh2 v.continuous.aestronglyMeasurable hv6
  have I2 : Integrable (fun x => B x * ul x * conj (vh x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 (ne_top_of_le_ne_top (habK_ne_top _ _) fu.2.1)
      hvhm hvh2
  have I3 : Integrable (fun x => B x * ul x * conj (vl x)) :=
    integrable_triple (integrable_piece hN lpBump hA) (memLp_habLowPart τ F u)
    (memLp_habLowPart τ F v)
  have hsplit : ∫ x, B x * u x * conj (v x) = (∫ x, B x * uh x * conj (v x)) +
      (∫ x, B x * ul x * conj (vh x)) + (∫ x, B x * ul x * conj (vl x)) := by
    have I12 : Integrable (fun x => B x * uh x * conj (v x) + B x * ul x * conj (vh x)) :=
      I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eu := habLowPart_add_habHighPart τ F u x
    have ev := habLowPart_add_habHighPart τ F v x
    dsimp only
    rw [← eu, ← ev, map_add]
    ring
  have huh : eLpNorm uh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F u)
  have hvh : eLpNorm vh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv :=
    rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F v)
  have T1 : ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ ≤
      S5 * Lb * C13 * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm (⇑v) 6 volume * eLpNorm uh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le hBm huhm v.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal τ * ((Lb * A3) * (C13 * Xv) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu)) := by
          gcongr
          exact h13 hτ F v
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Lb * C13 * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T2 : ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ ≤
      S5 * Lb * L * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ
        ≤ ENNReal.ofReal τ * (eLpNorm B 3 volume * eLpNorm ul 6 volume * eLpNorm vh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le' hBm fu.1 hvhm
      _ ≤ ENNReal.ofReal τ * ((Lb * A3) * (L * Xu) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv)) := by
          gcongr
          exact eLpNorm_habLowPart_six_le hτ F u
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Lb * L * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 := habU1i_slob ha14 ha3 h1 h2 hs1 hτ8 F hA hA3 hD K u v
  rw [hsplit]
  calc ENNReal.ofReal τ * ‖(∫ x, B x * uh x * conj (v x)) + (∫ x, B x * ul x * conj (vh x)) +
        (∫ x, B x * ul x * conj (vl x))‖ₑ
      ≤ ENNReal.ofReal τ * ‖∫ x, B x * uh x * conj (v x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vh x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, B x * ul x * conj (vl x)‖ₑ := by
        rw [← mul_add, ← mul_add]
        gcongr
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ S5 * Lb * C13 * A3 * (Xu * Xv) + S5 * Lb * L * A3 * (Xu * Xv) +
        dyConst s a * (A3 + D3) * (Xu * Xv) := add_le_add (add_le_add T1 T2) T3
    _ ≤ S5 * Lb * C13 * A3 * (Xu * Xv) + S5 * Lb * L * A3 * (Xu * Xv) +
        dyConst s a * (A3 + D3) * (Xu * Xv) + S5 * Lb * (C13 + L) * D3 * (Xu * Xv) := le_self_add
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
