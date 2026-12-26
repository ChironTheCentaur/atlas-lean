/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1Full3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticU1i3D

/-!
# Unbounded magnetic stability, MS4-uniform: the `t > 1/3` potential bounds on every frame

Kill test B2: when the low–low pairings of `A` vanish (true for `A − A_{≤N}`, `N ≥ τ`, by MR3a), the
`A·∇` and zero-order bounds of Lemma U1(i) need only `‖A‖₃` (`habGrad_of_lowLow`,
`habZero_of_lowLow`, `lowLow_sub_lpLow_eq_zero`).
-/

@[expose] public noncomputable section

open MeasureTheory Set FourierTransform
open scoped ENNReal SchwartzMap ComplexConjugate

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticUniformA3D
open Real LineDeriv

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The low–low pairing `∫ A · Q_l f · conj (Q_l h)`. -/
def lowLow (τ : ℝ) (F : HabFrame) (A : R3 → ℂ) (f h : 𝓢(R3, ℂ)) : ℂ :=
  ∫ x, A x * habLowPart τ F (𝓕 f : 𝓢(R3, ℂ)) x * conj (habLowPart τ F (𝓕 h : 𝓢(R3, ℂ)) x)

/-- **B2, gradient form**: if the low–low pairing vanishes, `|∫ A (∂_e u) conj w| ≤ C ‖A‖₃ XX`. -/
theorem habGrad_of_lowLow (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ},
      AEStronglyMeasurable A volume → eLpNorm A 3 volume ≠ ⊤ → ∀ (u w : 𝓢(R3, ℂ)),
      lowLow τ F A (∂_{e} u) w = 0 →
      ‖∫ x, A x * (∂_{e} u) x * conj (w x)‖ₑ ≤
        C * eLpNorm A 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) w ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  set Kb := eLpNorm (habBernKer e : R3 → ℂ) 1 volume
  set R80 := ENNReal.ofReal (80 * ‖e‖ ^ 2) ^ (1 / 2 : ℝ)
  have hKb : Kb ≠ ⊤ := ((habBernKer e).memLp 1).eLpNorm_ne_top
  refine ⟨R80 * C13 + ENNReal.ofReal (1 / 2) * S5 * Kb * L, ?_, ?_⟩
  · have hR : R80 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    have hS : S5 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top hR hC13, ?_⟩
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
      hKb) habLowConst_ne_top
  intro τ hτ8 F A hAm hA3f u w hll
  have hτ : 0 < τ := by linarith
  set du : 𝓢(R3, ℂ) := ∂_{e} u
  set dl := habLowPart τ F (𝓕 du : 𝓢(R3, ℂ))
  set dh := habHighPart τ F (𝓕 du : 𝓢(R3, ℂ))
  set wl := habLowPart τ F (𝓕 w : 𝓢(R3, ℂ))
  set wh := habHighPart τ F (𝓕 w : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xw := habX τ F (1 / 2) w ^ (1 / 2 : ℝ)
  set A3 := eLpNorm A 3 volume
  have hS := measurableSet_habLow τ F
  have fd := habPiece_facts hτ F hS subset_rfl (𝓕 du : 𝓢(R3, ℂ))
  have fw := habPiece_facts hτ F hS subset_rfl (𝓕 w : 𝓢(R3, ℂ))
  have hdh2 : eLpNorm dh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 du : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 du : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hwh2 : eLpNorm wh 2 volume ≠ ⊤ :=
    (memLp_fourierInv_two ((𝓕 w : 𝓢(R3, ℂ)).integrable.indicator hS.compl)
      (((𝓕 w : 𝓢(R3, ℂ)).memLp 2).indicator hS.compl.nullMeasurableSet)).eLpNorm_ne_top
  have hdhm : AEStronglyMeasurable dh volume :=
    (continuous_habHighPart τ F du).aestronglyMeasurable
  have hwhm : AEStronglyMeasurable wh volume :=
    (continuous_habHighPart τ F w).aestronglyMeasurable
  have hw6 : eLpNorm (⇑w) 6 volume ≠ ⊤ := (w.memLp 6).eLpNorm_ne_top
  have hdl6 : eLpNorm dl 6 volume ≠ ⊤ := ne_top_of_le_ne_top (habK_ne_top _ _) fd.2.1
  have I1 : Integrable (fun x => A x * dh x * conj (w x)) :=
    integrable_mul_conj_of' hAm hA3f hdhm hdh2 w.continuous.aestronglyMeasurable hw6
  have I2 : Integrable (fun x => A x * dl x * conj (wh x)) :=
    integrable_mul_conj_of hAm hA3f fd.1 hdl6 hwhm hwh2
  have I3 : Integrable (fun x => A x * dl x * conj (wl x)) :=
    integrable_mul_conj_of hAm hA3f fd.1 hdl6 fw.1 fw.2.2
  have hsplit : ∫ x, A x * du x * conj (w x) = (∫ x, A x * dh x * conj (w x)) +
      (∫ x, A x * dl x * conj (wh x)) + (∫ x, A x * dl x * conj (wl x)) := by
    have I12 : Integrable (fun x => A x * dh x * conj (w x) + A x * dl x * conj (wh x)) :=
      I1.add I2
    rw [← integral_add I1 I2, ← integral_add I12 I3]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have eu := habLowPart_add_habHighPart τ F du x
    have ev := habLowPart_add_habHighPart τ F w x
    dsimp only
    rw [← eu, ← ev, map_add]
    ring
  have T1 : ‖∫ x, A x * dh x * conj (w x)‖ₑ ≤ R80 * C13 * A3 * (Xu * Xw) := by
    calc ‖∫ x, A x * dh x * conj (w x)‖ₑ
        ≤ A3 * eLpNorm (⇑w) 6 volume * eLpNorm dh 2 volume :=
          enorm_integral_mul_conj_le hAm hdhm w.continuous.aestronglyMeasurable
      _ ≤ A3 * (C13 * Xw) * (R80 * Xu) := by
          gcongr
          · exact h13 hτ F w
          · exact rpow_half_le_of_sq_le (eLpNorm_habHighPart_deriv_two_sq_le hτ F u e)
      _ = _ := by ring
  have T2 : ‖∫ x, A x * dl x * conj (wh x)‖ₑ ≤
      ENNReal.ofReal (1 / 2) * S5 * Kb * L * A3 * (Xu * Xw) := by
    have hdl : eLpNorm dl 6 volume ≤ ENNReal.ofReal (τ / 2) * Kb * (L * Xu) :=
      (eLpNorm_habLowPart_deriv_six_le hτ F u e).trans
        (mul_le_mul' le_rfl (eLpNorm_habLowPart_six_le hτ F u))
    have hwh : eLpNorm wh 2 volume ≤ ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xw :=
      rpow_half_le_of_sq_le (eLpNorm_habHighPart_two_sq_le hτ F w)
    have hh : ENNReal.ofReal (τ / 2) = ENNReal.ofReal (1 / 2) * ENNReal.ofReal τ := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    calc ‖∫ x, A x * dl x * conj (wh x)‖ₑ
        ≤ A3 * eLpNorm dl 6 volume * eLpNorm wh 2 volume :=
          enorm_integral_mul_conj_le' hAm fd.1 hwhm
      _ ≤ A3 * (ENNReal.ofReal (τ / 2) * Kb * (L * Xu)) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xw) := by gcongr
      _ = ENNReal.ofReal (1 / 2) * (ENNReal.ofReal τ *
            ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * Kb * L * A3 * (Xu * Xw) := by
          rw [hh]; ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 : ∫ x, A x * dl x * conj (wl x) = 0 := hll
  rw [hsplit, T3, add_zero]
  calc ‖(∫ x, A x * dh x * conj (w x)) + (∫ x, A x * dl x * conj (wh x))‖ₑ
      ≤ ‖∫ x, A x * dh x * conj (w x)‖ₑ + ‖∫ x, A x * dl x * conj (wh x)‖ₑ := eNorm_add_le _ _
    _ ≤ R80 * C13 * A3 * (Xu * Xw) + ENNReal.ofReal (1 / 2) * S5 * Kb * L * A3 * (Xu * Xw) :=
        add_le_add T1 T2
    _ = _ := by ring

/-- **B2, zero-order form**: if the low–low pairing vanishes, `τ |∫ A u conj v| ≤ C ‖A‖₃ XX`. -/
theorem habZero_of_lowLow :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ},
      AEStronglyMeasurable A volume → eLpNorm A 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      lowLow τ F A u v = 0 →
      ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
        C * eLpNorm A 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  refine ⟨S5 * (C13 + L), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨hC13, habLowConst_ne_top⟩), ?_⟩
  intro τ hτ8 F A hBm hB3f u v hll
  have hτ : 0 < τ := by linarith
  set ul := habLowPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set uh := habHighPart τ F (𝓕 u : 𝓢(R3, ℂ))
  set vl := habLowPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set vh := habHighPart τ F (𝓕 v : 𝓢(R3, ℂ))
  set Xu := habX τ F (1 / 2) u ^ (1 / 2 : ℝ)
  set Xv := habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set A3 := eLpNorm A 3 volume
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
  have hul6 : eLpNorm ul 6 volume ≠ ⊤ := ne_top_of_le_ne_top (habK_ne_top _ _) fu.2.1
  have I1 : Integrable (fun x => A x * uh x * conj (v x)) :=
    integrable_mul_conj_of' hBm hB3f huhm huh2 v.continuous.aestronglyMeasurable hv6
  have I2 : Integrable (fun x => A x * ul x * conj (vh x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 hul6 hvhm hvh2
  have I3 : Integrable (fun x => A x * ul x * conj (vl x)) :=
    integrable_mul_conj_of hBm hB3f fu.1 hul6 fv.1 fv.2.2
  have hsplit : ∫ x, A x * u x * conj (v x) = (∫ x, A x * uh x * conj (v x)) +
      (∫ x, A x * ul x * conj (vh x)) + (∫ x, A x * ul x * conj (vl x)) := by
    have I12 : Integrable (fun x => A x * uh x * conj (v x) + A x * ul x * conj (vh x)) :=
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
  have T1 : ENNReal.ofReal τ * ‖∫ x, A x * uh x * conj (v x)‖ₑ ≤ S5 * C13 * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, A x * uh x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * (A3 * eLpNorm (⇑v) 6 volume * eLpNorm uh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le hBm huhm v.continuous.aestronglyMeasurable
      _ ≤ ENNReal.ofReal τ * (A3 * (C13 * Xv) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xu)) := by
          gcongr
          exact h13 hτ F v
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * C13 * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T2 : ENNReal.ofReal τ * ‖∫ x, A x * ul x * conj (vh x)‖ₑ ≤ S5 * L * A3 * (Xu * Xv) := by
    calc ENNReal.ofReal τ * ‖∫ x, A x * ul x * conj (vh x)‖ₑ
        ≤ ENNReal.ofReal τ * (A3 * eLpNorm ul 6 volume * eLpNorm vh 2 volume) :=
          by gcongr; exact enorm_integral_mul_conj_le' hBm fu.1 hvhm
      _ ≤ ENNReal.ofReal τ * (A3 * (L * Xu) *
            (ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ) * Xv)) := by
          gcongr
          exact eLpNorm_habLowPart_six_le hτ F u
      _ = (ENNReal.ofReal τ * ENNReal.ofReal (5 / τ ^ 2) ^ (1 / 2 : ℝ)) * L * A3 *
            (Xu * Xv) := by ring
      _ = _ := by rw [ofReal_mul_rpow_five hτ]
  have T3 : ∫ x, A x * ul x * conj (vl x) = 0 := hll
  rw [hsplit, T3, add_zero]
  calc ENNReal.ofReal τ * ‖(∫ x, A x * uh x * conj (v x)) + (∫ x, A x * ul x * conj (vh x))‖ₑ
      ≤ ENNReal.ofReal τ * ‖∫ x, A x * uh x * conj (v x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, A x * ul x * conj (vh x)‖ₑ := by
        rw [← mul_add]; gcongr; exact eNorm_add_le _ _
    _ ≤ S5 * C13 * A3 * (Xu * Xv) + S5 * L * A3 * (Xu * Xv) := add_le_add T1 T2
    _ = _ := by ring

/-- **B2, vanishing**: for `N ≥ τ`, the low–low pairing of `A − A_{≤N}` is `0` (MR3a). -/
theorem lowLow_sub_lpLow_eq_zero {τ N : ℝ} (hτ : 0 < τ) (hN : τ ≤ N) (F : HabFrame)
    {A : R3 → ℂ} (hA : Integrable A) (hA3 : MemLp A 3) (f h : 𝓢(R3, ℂ)) :
    lowLow τ F (A - lpLow N A) f h = 0 := by
  have hN0 : 0 < N := hτ.trans_le hN
  have hS := measurableSet_habLow τ F
  have ff := habPiece_facts hτ F hS subset_rfl (𝓕 f : 𝓢(R3, ℂ))
  have fh := habPiece_facts hτ F hS subset_rfl (𝓕 h : 𝓢(R3, ℂ))
  have hf6 := ne_top_of_le_ne_top (habK_ne_top _ _) ff.2.1
  have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN0 hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have I1 := integrable_mul_conj_of hA.1 hA3.eLpNorm_ne_top ff.1 hf6 fh.1 fh.2.2
  have I2 := integrable_mul_conj_of (continuous_lpLow hN0 hA).aestronglyMeasurable hB3 ff.1 hf6
    fh.1 fh.2.2
  have e := integral_sub I1 I2
  have e2 := integral_lpLow_habLow_eq hτ hN F hA f h
  simp only [habLowPart] at e e2
  simp only [lowLow, habLowPart, Pi.sub_apply, sub_mul]
  rw [e, e2, sub_self]

/-! ### High-frequency tail in `L³`: `‖A − A_{≤N}‖₃ ≤ W^{2/3} N^{-s} D_s(A)^{1/3}` -/

/-- Pointwise Hölder `(3/2, 3)` for `∫ k(y) (A(x-y) - A(x))` (no mean condition). -/
theorem enorm_integral_diff_le {s : ℝ} (hs : -1 < s) {k A : R3 → ℂ} (hk : Integrable k)
    (hA : AEStronglyMeasurable A volume) (x : R3) :
    ‖∫ y, k y * (A (x - y) - A x)‖ₑ ≤ kerW s k ^ (2 / 3 : ℝ) *
      (∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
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

theorem integral_lpKer {N : ℝ} (hN : 0 < N) : ∫ y, lpKer N y = 1 := by
  simp only [lpKer, kerDil]
  rw [integral_const_mul, integral_comp_smul_three hN, integral_fourierInv_schwartz,
    lpBump_apply, bumpF_eq_one (by simp)]
  rw [Complex.real_smul, mul_one, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity), Complex.ofReal_one]

/-- **High tail**: `‖A − A_{≤N}‖₃ ≤ W(𝓕⁻b)^{2/3} N^{-s} D_s(A)^{1/3}`. -/
theorem eLpNorm_sub_lpLow_le {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hN : 0 < N)
    {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (A - lpLow N A) 3 volume ≤
      kerW s (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) := by
  set k := lpKer N
  have hk : Integrable k := integrable_lpKer hN
  have hW : kerW s (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
    rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
  have hae : ∀ᵐ x ∂(volume : Measure R3), Integrable (fun y => k y * A (x - y)) := by
    have := hk.ae_convolution_exists (L := ContinuousLinearMap.mul ℂ ℂ) hA
    exact this.mono fun x hx => by simpa [ConvolutionExistsAt] using hx
  have heq : (A - lpLow N A) =ᵐ[volume] fun x => -∫ y, k y * (A (x - y) - A x) := by
    refine hae.mono fun x hx => ?_
    have h2 : Integrable (fun y => k y * A x) := hk.mul_const _
    simp only [Pi.sub_apply]
    rw [lpLow_eq_conv hN hA]
    simp_rw [mul_sub]
    rw [integral_sub hx h2, integral_mul_const, integral_lpKer hN, one_mul]
    ring
  rw [eLpNorm_congr_ae heq, show (fun x => -∫ y, k y * (A (x - y) - A x)) =
      -(fun x => ∫ y, k y * (A (x - y) - A x)) from rfl, eLpNorm_neg]
  have hAm := hA.aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x => ∫ y, k y * (A (x - y) - A x)) volume := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => k p.2) (volume.prod volume) :=
      hk.aestronglyMeasurable.comp_snd
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => A (p.1 - p.2)) (volume.prod volume) :=
      hAm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub volume volume)
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => A p.1) (volume.prod volume) :=
      hAm.comp_fst
    exact (h1.mul (h2.sub h3)).integral_prod_right'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hmeas]
  simp only [show (3 : ℝ≥0∞).toReal = 3 by norm_num]
  have hWN : kerW s k = ENNReal.ofReal (N ^ (-(3 * s) / 2)) * kerW s (𝓕⁻ (lpBump : R3 → ℂ)) :=
    kerW_kerDil hs0 hN _
  have hWNf : kerW s k ≠ ⊤ := by
    rw [hWN]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne
  calc (∫⁻ x, ‖∫ y, k y * (A (x - y) - A x)‖ₑ ^ (3 : ℝ)) ^ (1 / 3 : ℝ)
      ≤ (∫⁻ x, kerW s k ^ (2 : ℝ) *
          ∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) / ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ) := by
        gcongr with x
        calc ‖∫ y, k y * (A (x - y) - A x)‖ₑ ^ (3 : ℝ)
            ≤ (kerW s k ^ (2 / 3 : ℝ) * (∫⁻ y, ‖A (x - y) - A x‖ₑ ^ (3 : ℝ) /
                ‖y‖ₑ ^ (3 + 3 * s)) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) :=
              ENNReal.rpow_le_rpow (enorm_integral_diff_le hs0 hk hAm x) (by norm_num)
          _ = _ := by
              rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
                ← ENNReal.rpow_mul]
              norm_num
    _ = (kerW s k ^ (2 : ℝ) * slobD s A) ^ (1 / 3 : ℝ) := by
        rw [lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hWNf),
          lintegral_shift_slob]
    _ = kerW s k ^ (2 / 3 : ℝ) * slobD s A ^ (1 / 3 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]; norm_num
    _ = _ := by
        rw [hWN, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
          ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hN.le,
          show (-(3 * s) / 2 * (2 / 3) : ℝ) = -s by ring]
        ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
