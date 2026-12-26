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
open scoped ENNReal SchwartzMap ComplexConjugate ContDiff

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

/-- **Zero-order split**: `τ |∫ A u conj v| ≤ C ‖A‖₃ XX + τ |low–low pairing|`. -/
theorem habZero_split :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ},
      AEStronglyMeasurable A volume → eLpNorm A 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
        C * eLpNorm A 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) +
        ENNReal.ofReal τ * ‖lowLow τ F A u v‖ₑ := by
  obtain ⟨C13, hC13, h13⟩ := habLemma33_13
  set L := habLowConst
  set S5 := ENNReal.ofReal 5 ^ (1 / 2 : ℝ)
  refine ⟨S5 * (C13 + L), ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
    (ENNReal.add_ne_top.2 ⟨hC13, habLowConst_ne_top⟩), ?_⟩
  intro τ hτ8 F A hBm hB3f u v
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
  have T3 : ∫ x, A x * ul x * conj (vl x) = lowLow τ F A u v := rfl
  rw [hsplit, T3]
  calc ENNReal.ofReal τ * ‖(∫ x, A x * uh x * conj (v x)) + (∫ x, A x * ul x * conj (vh x)) +
        lowLow τ F A u v‖ₑ
      ≤ ENNReal.ofReal τ * ‖∫ x, A x * uh x * conj (v x)‖ₑ +
        ENNReal.ofReal τ * ‖∫ x, A x * ul x * conj (vh x)‖ₑ +
        ENNReal.ofReal τ * ‖lowLow τ F A u v‖ₑ := by
        rw [← mul_add, ← mul_add]; gcongr
        exact (eNorm_add_le _ _).trans (add_le_add (eNorm_add_le _ _) le_rfl)
    _ ≤ S5 * C13 * A3 * (Xu * Xv) + S5 * L * A3 * (Xu * Xv) +
        ENNReal.ofReal τ * ‖lowLow τ F A u v‖ₑ := by gcongr
    _ = _ := by ring

/-- **B2, zero-order form**: if the low–low pairing vanishes, `τ |∫ A u conj v| ≤ C ‖A‖₃ XX`. -/
theorem habZero_of_lowLow :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ},
      AEStronglyMeasurable A volume → eLpNorm A 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      lowLow τ F A u v = 0 →
      ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
        C * eLpNorm A 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habZero_split
  refine ⟨C, hC, fun hτ8 F A hAm hA3 u v hll => ?_⟩
  have := hb hτ8 F hAm hA3 u v
  rwa [hll, eNorm_zero, mul_zero, add_zero] at this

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

/-! ### B1: moving a derivative onto a band-limited potential (Fourier side) -/

theorem coe_eq_fourierInv_fourier (u : 𝓢(R3, ℂ)) :
    (⇑u : R3 → ℂ) = 𝓕⁻ (⇑(𝓕 u : 𝓢(R3, ℂ))) := by
  rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

theorem integrable_pair {A a b : R3 → ℂ} (hA : Integrable A) (ha : Integrable a)
    (hb : Integrable b) :
    Integrable (fun p : R3 × R3 => a p.1 * conj (b p.2) * 𝓕 A (p.2 - p.1)) := by
  have h0 : Integrable (fun p : R3 × R3 => a p.1 * conj (b p.2)) :=
    ha.mul_prod (Complex.conjCLE.toContinuousLinearMap.integrable_comp hb)
  refine h0.mul_bdd (c := ∫ v, ‖A v‖) ?_ ?_
  · exact ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hA).comp (by fun_prop :
        Continuous fun p : R3 × R3 => p.2 - p.1)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun p => Real.norm_fourier_le_integral_norm A _

/-- **B1, identity**: if `𝓕 D = 2πi⟨·, e⟩ 𝓕 A`, then
`∫ A (∂_e u) v̄ + ∫ A u conj(∂_e v) = −∫ D u v̄` (the weak derivative moves onto `A`). -/
theorem integral_deriv_pair (e : R3) {A D : R3 → ℂ} (hA : Integrable A) (hD : Integrable D)
    (hDF : ∀ w, 𝓕 D w = (2 * π * Complex.I) * (inner ℝ w e : ℝ) * 𝓕 A w) (u v : 𝓢(R3, ℂ)) :
    (∫ x, A x * (∂_{e} u) x * conj (v x)) + (∫ x, A x * u x * conj ((∂_{e} v) x)) =
      -∫ x, D x * u x * conj (v x) := by
  set U : R3 → ℂ := ⇑(𝓕 u : 𝓢(R3, ℂ))
  set V : R3 → ℂ := ⇑(𝓕 v : 𝓢(R3, ℂ))
  set dU : R3 → ℂ := ⇑(𝓕 (∂_{e} u) : 𝓢(R3, ℂ))
  set dV : R3 → ℂ := ⇑(𝓕 (∂_{e} v) : 𝓢(R3, ℂ))
  have hU : Integrable U := (𝓕 u : 𝓢(R3, ℂ)).integrable
  have hV : Integrable V := (𝓕 v : 𝓢(R3, ℂ)).integrable
  have hdU : Integrable dU := (𝓕 (∂_{e} u) : 𝓢(R3, ℂ)).integrable
  have hdV : Integrable dV := (𝓕 (∂_{e} v) : 𝓢(R3, ℂ)).integrable
  have e1 : ∫ x, A x * (∂_{e} u) x * conj (v x) =
      ∫ p : R3 × R3, dU p.1 * conj (V p.2) * 𝓕 A (p.2 - p.1) := by
    rw [← integral_mul_fourierInv_conj hA hdU hV, ← coe_eq_fourierInv_fourier,
      ← coe_eq_fourierInv_fourier]
  have e2 : ∫ x, A x * u x * conj ((∂_{e} v) x) =
      ∫ p : R3 × R3, U p.1 * conj (dV p.2) * 𝓕 A (p.2 - p.1) := by
    rw [← integral_mul_fourierInv_conj hA hU hdV, ← coe_eq_fourierInv_fourier,
      ← coe_eq_fourierInv_fourier]
  have e3 : ∫ x, D x * u x * conj (v x) =
      ∫ p : R3 × R3, U p.1 * conj (V p.2) * 𝓕 D (p.2 - p.1) := by
    rw [← integral_mul_fourierInv_conj hD hU hV, ← coe_eq_fourierInv_fourier,
      ← coe_eq_fourierInv_fourier]
  rw [e1, e2, e3, ← integral_add (integrable_pair hA hdU hV) (integrable_pair hA hU hdV),
    ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [dU, dV, U, V, fourier_lineDeriv_apply, hDF, map_mul, Complex.conj_ofReal]
  rw [Complex.conj_I, map_ofNat, inner_sub_left]
  push_cast
  ring

/-- A generic smooth frequency cut `mcut m N A = 𝓕⁻(m(N⁻¹·) 𝓕A)`, `m` Schwartz. -/
def mcut (m : 𝓢(R3, ℂ)) (N : ℝ) (A : R3 → ℂ) : R3 → ℂ := 𝓕⁻ (fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ)

theorem integrable_kerDil_schwartz {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) :
    Integrable (kerDil N (𝓕⁻ (m : R3 → ℂ))) := by
  have hk : Integrable (𝓕⁻ (m : R3 → ℂ)) := by
    rw [← SchwartzMap.fourierInv_coe]; exact (𝓕⁻ m : 𝓢(R3, ℂ)).integrable
  have : Integrable (fun y : R3 => 𝓕⁻ (m : R3 → ℂ) (N • y)) := hk.comp_smul hN.ne'
  exact this.const_mul _

theorem integrable_mcut {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (mcut m N A) := by
  have : mcut m N A = convolution (kerDil N (𝓕⁻ (m : R3 → ℂ))) A
      (ContinuousLinearMap.mul ℂ ℂ) volume := by
    funext x; rw [mcut, fourierInv_mul_fourier_eq_conv hN m.integrable hA, convolution_def]; rfl
  rw [this]; exact (integrable_kerDil_schwartz hN m).integrable_convolution _ hA

theorem fourier_mcut {N : ℝ} (hN : 0 < N) (m : 𝓢(R3, ℂ)) {A : R3 → ℂ} (hA : Integrable A) :
    𝓕 (mcut m N A) = fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ := by
  have hc : Continuous fun ξ : R3 => m (N⁻¹ • ξ) * 𝓕 A ξ :=
    (m.continuous.comp (continuous_const_smul _)).mul
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hA)
  have hF : 𝓕 (fun ξ : R3 => m (N⁻¹ • ξ) * 𝓕 A ξ) = fun x => mcut m N A (-x) := by
    funext x; rw [mcut, Real.fourierInv_eq_fourier_neg, neg_neg]
  refine hc.fourier_fourierInv_eq (integrable_piece hN m hA) ?_
  rw [hF]
  exact (Measure.measurePreserving_neg volume).integrable_comp_of_integrable
    (integrable_mcut hN m hA)

/-- Bernstein for a mean-zero Schwartz cut: if `m 0 = 0`,
`‖mcut m N A‖₃ ≤ W(𝓕⁻m)^{2/3} N^{-s} D_s(A)^{1/3}`. -/
theorem eLpNorm_mcut_le {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hN : 0 < N) (m : 𝓢(R3, ℂ))
    (hm0 : m 0 = 0) {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (mcut m N A) 3 volume ≤
      kerW s (𝓕⁻ (m : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (-s)) *
        slobD s A ^ (1 / 3 : ℝ) := by
  set k := 𝓕⁻ (m : R3 → ℂ)
  have hW : kerW s k < ⊤ := by
    simp only [k]; rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top hs0.le hs1 _
  have hkN := integrable_kerDil_schwartz hN m
  have h0 : ∫ y, kerDil N k y = 0 := by
    simp only [kerDil]
    rw [integral_const_mul, integral_comp_smul_three hN, integral_fourierInv_schwartz, hm0,
      smul_zero, mul_zero]
  rw [show mcut m N A = fun x => ∫ z, kerDil N k z * A (x - z) from
    funext (fourierInv_mul_fourier_eq_conv hN m.integrable hA)]
  have hWN : kerW s (kerDil N k) ≠ ⊤ := by
    rw [kerW_kerDil hs0 hN]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.ne
  refine (eLpNorm_conv_le_slob hs0 hkN h0 hWN hA.aestronglyMeasurable).trans (le_of_eq ?_)
  rw [kerW_kerDil hs0 hN, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.ofReal_rpow_of_pos (by positivity), ← Real.rpow_mul hN.le,
    show (-(3 * s) / 2 * (2 / 3) : ℝ) = -s by ring, mul_comm (ENNReal.ofReal _)]

/-- The derivative symbol of the dyadic bump: `η ↦ 2πi⟨η, e⟩ d(η)`, a Schwartz map. -/
def dBumpDerHat (e : R3) (η : R3) : ℂ := (2 * π * Complex.I) * (inner ℝ η e : ℝ) * dBumpF η

theorem contDiff_dBumpDerHat (e : R3) : ContDiff ℝ ∞ (dBumpDerHat e) := by
  unfold dBumpDerHat
  refine (contDiff_const.mul ?_).mul contDiff_dBumpF
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.inner ℝ contDiff_const))

theorem hasCompactSupport_dBumpDerHat (e : R3) : HasCompactSupport (dBumpDerHat e) := by
  change HasCompactSupport (fun η => ((2 * π * Complex.I) * (inner ℝ η e : ℝ)) * dBumpF η)
  exact hasCompactSupport_dBumpF.mul_left

def dBumpDer (e : R3) : 𝓢(R3, ℂ) :=
  (hasCompactSupport_dBumpDerHat e).toSchwartzMap (contDiff_dBumpDerHat e)

theorem dBumpDer_apply (e η : R3) : dBumpDer e η = dBumpDerHat e η := rfl

/-- **B1, the derivative of a dyadic piece**: `D = N · mcut (dBumpDer e) N A` has
`𝓕 D = 2πi⟨·, e⟩ 𝓕(lpPiece N A)` and `‖D‖₃ ≤ W^{2/3} N^{1-s} D_s(A)^{1/3}`. -/
def dPiece (e : R3) (N : ℝ) (A : R3 → ℂ) : R3 → ℂ := fun x => (N : ℂ) * mcut (dBumpDer e) N A x

theorem integrable_lpPiece {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (lpPiece N A) := integrable_mcut hN dBump hA

theorem fourier_lpPiece {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    𝓕 (lpPiece N A) = fun ξ => dBumpF (N⁻¹ • ξ) * 𝓕 A ξ := fourier_mcut hN dBump hA

theorem integrable_dPiece (e : R3) {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) :
    Integrable (dPiece e N A) := (integrable_mcut hN (dBumpDer e) hA).const_mul _

theorem fourier_dPiece (e : R3) {N : ℝ} (hN : 0 < N) {A : R3 → ℂ} (hA : Integrable A) (w : R3) :
    𝓕 (dPiece e N A) w =
      (2 * π * Complex.I) * (inner ℝ w e : ℝ) * 𝓕 (lpPiece N A) w := by
  have h1 : 𝓕 (dPiece e N A) w = (N : ℂ) * 𝓕 (mcut (dBumpDer e) N A) w := by
    rw [fourier_eq_phase, fourier_eq_phase, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [dPiece]; ring
  rw [h1, fourier_mcut hN _ hA, fourier_lpPiece hN hA]
  simp only [dBumpDer_apply, dBumpDerHat, inner_smul_left, RCLike.conj_to_real]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  push_cast
  field_simp

theorem eLpNorm_dPiece_le {s N : ℝ} (hs0 : -1 < s) (hs1 : s ≤ 1) (hN : 0 < N) (e : R3)
    {A : R3 → ℂ} (hA : Integrable A) :
    eLpNorm (dPiece e N A) 3 volume ≤
      kerW s (𝓕⁻ (dBumpDer e : R3 → ℂ)) ^ (2 / 3 : ℝ) * ENNReal.ofReal (N ^ (1 - s)) *
        slobD s A ^ (1 / 3 : ℝ) := by
  have hm0 : dBumpDer e 0 = 0 := by simp [dBumpDer_apply, dBumpDerHat]
  have hb := eLpNorm_mcut_le hs0 hs1 hN (dBumpDer e) hm0 hA
  have hs : dPiece e N A = (N : ℂ) • mcut (dBumpDer e) N A := rfl
  rw [hs, eLpNorm_const_smul]
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  rw [hn]
  calc ENNReal.ofReal N * eLpNorm (mcut (dBumpDer e) N A) 3 volume
      ≤ ENNReal.ofReal N * (kerW s (𝓕⁻ (dBumpDer e : R3 → ℂ)) ^ (2 / 3 : ℝ) *
          ENNReal.ofReal (N ^ (-s)) * slobD s A ^ (1 / 3 : ℝ)) := by gcongr
    _ = _ := by
        have : ENNReal.ofReal N * ENNReal.ofReal (N ^ (-s)) = ENNReal.ofReal (N ^ (1 - s)) := by
          rw [← ENNReal.ofReal_mul hN.le, sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]
        rw [← this]; ring

/-! ### Band-limited potentials and the low derivative symbol -/

/-- **Band bound**: for `m` Schwartz vanishing off `‖η‖ < 2`,
`τ |∫ mcut m N A · u · conj v| ≤ C (1 + N^{1-2a} + N^{1/3}) ‖mcut m N A‖₃ XX`. -/
theorem habZero_band {a : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 0 < N →
      ∀ (m : 𝓢(R3, ℂ)), (∀ η, 2 ≤ ‖η‖ → m η = 0) → ∀ {A : R3 → ℂ}, Integrable A →
      eLpNorm (mcut m N A) 3 volume ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖∫ x, mcut m N A x * u x * conj (v x)‖ₑ ≤
        C * ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) *
          eLpNorm (mcut m N A) 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C0, hC0, h0⟩ := habZero_split
  set CU := u1Const a (10 ^ 5 / (2 - 6 * a)) sectorConst
  refine ⟨C0 + ENNReal.ofReal CU, ENNReal.add_ne_top.2 ⟨hC0, ENNReal.ofReal_ne_top⟩, ?_⟩
  intro τ hτ8 F N hN m hm A hA hD3 u v
  set H : R3 → ℂ := fun ξ => m (N⁻¹ • ξ) * 𝓕 A ξ
  have hH : Integrable H := integrable_piece hN m hA
  have hHs : ∀ ξ, 2 * N < ‖ξ‖ → H ξ = 0 := by
    intro ξ hξ
    have : 2 ≤ ‖N⁻¹ • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hN.le)]
      rw [le_inv_mul_iff₀ hN]; linarith
    simp only [H, hm _ this, zero_mul]
  have hDm : AEStronglyMeasurable (mcut m N A) volume :=
    (continuous_fourierInv_of_integrable hH).aestronglyMeasurable
  have hb := h0 hτ8 F hDm hD3 u v
  have hU := habU1i_uncond ha14 ha3 hτ8 hN F hH hHs hD3 u v
  have hll : lowLow τ F (mcut m N A) u v = ∫ x, 𝓕⁻ H x *
      habLowPart τ F (𝓕 u : 𝓢(R3, ℂ)) x * conj (habLowPart τ F (𝓕 v : 𝓢(R3, ℂ)) x) := rfl
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set D3 := eLpNorm (mcut m N A) 3 volume
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) := by
    rw [← ENNReal.ofReal_one]; refine ENNReal.ofReal_le_ofReal ?_
    have := Real.rpow_nonneg hN.le (1 - 2 * a); have := Real.rpow_nonneg hN.le (1 / 3 : ℝ)
    linarith
  have hle : ENNReal.ofReal (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) ≤
      ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) := ENNReal.ofReal_le_ofReal (by linarith)
  calc ENNReal.ofReal τ * ‖∫ x, mcut m N A x * u x * conj (v x)‖ₑ
      ≤ C0 * D3 * X + ENNReal.ofReal τ * ‖lowLow τ F (mcut m N A) u v‖ₑ := hb
    _ ≤ C0 * D3 * X + ENNReal.ofReal (CU * (N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ))) * D3 * X := by
        rw [hll]; refine add_le_add le_rfl (hU.trans (le_of_eq ?_))
        simp only [X, D3]; rw [mul_assoc]; rfl
    _ ≤ C0 * ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) * D3 * X +
        ENNReal.ofReal CU * ENNReal.ofReal (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)) * D3 * X := by
        gcongr
        · exact le_mul_of_one_le_right' hone
        · rw [ENNReal.ofReal_mul' (by positivity)]; gcongr
    _ = _ := by ring

/-- The derivative symbol of the low bump: `η ↦ 2πi⟨η, e⟩ b(η)`. -/
def bumpDerHat (e : R3) (η : R3) : ℂ := (2 * π * Complex.I) * (inner ℝ η e : ℝ) * bumpF η

theorem contDiff_bumpDerHat (e : R3) : ContDiff ℝ ∞ (bumpDerHat e) := by
  unfold bumpDerHat
  refine (contDiff_const.mul ?_).mul contDiff_bumpF
  exact Complex.ofRealCLM.contDiff.comp ((contDiff_id.inner ℝ contDiff_const))

theorem hasCompactSupport_bumpDerHat (e : R3) : HasCompactSupport (bumpDerHat e) := by
  change HasCompactSupport (fun η => ((2 * π * Complex.I) * (inner ℝ η e : ℝ)) * bumpF η)
  exact hasCompactSupport_bumpF.mul_left

def bumpDer (e : R3) : 𝓢(R3, ℂ) :=
  (hasCompactSupport_bumpDerHat e).toSchwartzMap (contDiff_bumpDerHat e)

theorem bumpDer_apply (e η : R3) : bumpDer e η = bumpDerHat e η := rfl

theorem bumpDer_zero (e : R3) : bumpDer e 0 = 0 := by simp [bumpDer_apply, bumpDerHat]

theorem dBumpDer_zero (e : R3) : dBumpDer e 0 = 0 := by simp [dBumpDer_apply, dBumpDerHat]

theorem bumpDer_eq_zero (e : R3) {η : R3} (h : 2 ≤ ‖η‖) : bumpDer e η = 0 := by
  simp [bumpDer_apply, bumpDerHat, bumpF_eq_zero h]

theorem dBumpDer_eq_zero (e : R3) {η : R3} (h : 2 ≤ ‖η‖) : dBumpDer e η = 0 := by
  simp [dBumpDer_apply, dBumpDerHat, dBumpF_eq_zero h]

theorem fourier_dLow (e : R3) {A : R3 → ℂ} (hA : Integrable A) (w : R3) :
    𝓕 (mcut (bumpDer e) 1 A) w =
      (2 * π * Complex.I) * (inner ℝ w e : ℝ) * 𝓕 (lpLow 1 A) w := by
  rw [fourier_mcut one_pos _ hA, fourier_lpLow one_pos hA]
  simp only [bumpDer_apply, bumpDerHat, inv_one, one_smul]
  ring

/-- The derivative pairing `∫ A (∂_e u) v̄ + ∫ A u conj(∂_e v)` (`= −⟨∂_e A, u v̄⟩`). -/
def dPair (e : R3) (A : R3 → ℂ) (u v : 𝓢(R3, ℂ)) : ℂ :=
  (∫ x, A x * (∂_{e} u) x * conj (v x)) + ∫ x, A x * u x * conj ((∂_{e} v) x)

theorem integrable_pair_terms {A : R3 → ℂ} (hAm : AEStronglyMeasurable A volume)
    (hA3 : eLpNorm A 3 volume ≠ ⊤) (e : R3) (u v : 𝓢(R3, ℂ)) :
    Integrable (fun x => A x * (∂_{e} u) x * conj (v x)) ∧
      Integrable (fun x => A x * u x * conj ((∂_{e} v) x)) :=
  ⟨integrable_mul_conj_of hAm hA3 (∂_{e} u).continuous.aestronglyMeasurable
      ((∂_{e} u).memLp 6).eLpNorm_ne_top v.continuous.aestronglyMeasurable
      (v.memLp 2).eLpNorm_ne_top,
    integrable_mul_conj_of hAm hA3 u.continuous.aestronglyMeasurable (u.memLp 6).eLpNorm_ne_top
      (∂_{e} v).continuous.aestronglyMeasurable ((∂_{e} v).memLp 2).eLpNorm_ne_top⟩

theorem dPair_add {A B : R3 → ℂ} (hAm : AEStronglyMeasurable A volume)
    (hA3 : eLpNorm A 3 volume ≠ ⊤) (hBm : AEStronglyMeasurable B volume)
    (hB3 : eLpNorm B 3 volume ≠ ⊤) (e : R3) (u v : 𝓢(R3, ℂ)) :
    dPair e (A + B) u v = dPair e A u v + dPair e B u v := by
  obtain ⟨a1, a2⟩ := integrable_pair_terms hAm hA3 e u v
  obtain ⟨b1, b2⟩ := integrable_pair_terms hBm hB3 e u v
  simp only [dPair, Pi.add_apply, add_mul]
  rw [integral_add a1 b1, integral_add a2 b2]; ring

theorem dPair_sum {ι : Type*} (s : Finset ι) {A : ι → R3 → ℂ}
    (hAm : ∀ i ∈ s, AEStronglyMeasurable (A i) volume)
    (hA3 : ∀ i ∈ s, eLpNorm (A i) 3 volume ≠ ⊤) (e : R3) (u v : 𝓢(R3, ℂ)) :
    dPair e (∑ i ∈ s, A i) u v = ∑ i ∈ s, dPair e (A i) u v := by
  simp only [dPair, Finset.sum_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun i hi => (integrable_pair_terms (hAm i hi) (hA3 i hi) e u v).1,
    integral_finsetSum _ fun i hi => (integrable_pair_terms (hAm i hi) (hA3 i hi) e u v).2,
    Finset.sum_add_distrib]

/-- **High part of the derivative pairing**: for `N ≥ τ`,
`|dPair (A − A_{≤N})| ≤ C ‖A − A_{≤N}‖₃ XX`. -/
theorem dPair_high_le (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, τ ≤ N →
      ∀ {A : R3 → ℂ}, Integrable A → MemLp A 3 → ∀ (u v : 𝓢(R3, ℂ)),
      ‖dPair e (A - lpLow N A) u v‖ₑ ≤ C * eLpNorm (A - lpLow N A) 3 volume *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habGrad_of_lowLow e
  refine ⟨2 * C, ENNReal.mul_ne_top (by norm_num) hC, ?_⟩
  intro τ hτ8 F N hN A hA hA3 u v
  have hτ : 0 < τ := by linarith
  have hN0 : 0 < N := hτ.trans_le hN
  set G := A - lpLow N A
  have hGm : AEStronglyMeasurable G volume :=
    hA.1.sub (continuous_lpLow hN0 hA).aestronglyMeasurable
  have hG3 : eLpNorm G 3 volume ≠ ⊤ := by
    have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
      ((eLpNorm_lpLow_le hN0 hA).trans_lt
        (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
    exact ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  set Gc : R3 → ℂ := fun x => conj (G x)
  have hGcm : AEStronglyMeasurable Gc volume := Complex.continuous_conj.comp_aestronglyMeasurable hGm
  have hGc3 : eLpNorm Gc 3 volume = eLpNorm G 3 volume := eLpNorm_conj _ _ _
  have h1 := hb hτ8 F hGm hG3 u v (lowLow_sub_lpLow_eq_zero hτ hN F hA hA3 (∂_{e} u) v)
  have hll : lowLow τ F Gc (∂_{e} v) u = 0 := by
    have h0 := lowLow_sub_lpLow_eq_zero hτ hN F hA hA3 u (∂_{e} v)
    have : lowLow τ F Gc (∂_{e} v) u = conj (lowLow τ F G u (∂_{e} v)) := by
      simp only [lowLow, Gc, ← integral_conj, map_mul, Complex.conj_conj]
      congr 1; funext x; ring
    rw [this, h0, map_zero]
  have h2 := hb hτ8 F hGcm (by rw [hGc3]; exact hG3) v u hll
  have e2 : ∫ x, G x * u x * conj ((∂_{e} v) x) =
      conj (∫ x, Gc x * (∂_{e} v) x * conj (u x)) := by
    rw [← integral_conj]; congr 1; funext x; simp only [Gc, map_mul, Complex.conj_conj]; ring
  simp only [dPair]
  rw [e2]
  calc ‖(∫ x, G x * (∂_{e} u) x * conj (v x)) + conj (∫ x, Gc x * (∂_{e} v) x * conj (u x))‖ₑ
      ≤ ‖∫ x, G x * (∂_{e} u) x * conj (v x)‖ₑ + ‖∫ x, Gc x * (∂_{e} v) x * conj (u x)‖ₑ := by
        refine (eNorm_add_le _ _).trans (add_le_add le_rfl (le_of_eq ?_))
        rw [← ofReal_norm, ← ofReal_norm, Complex.norm_conj]
    _ ≤ C * eLpNorm G 3 volume * (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) *
          habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) +
        C * eLpNorm Gc 3 volume * (habX τ F (1 / 2) v ^ (1 / 2 : ℝ) *
          habX τ F (1 / 2) u ^ (1 / 2 : ℝ)) := add_le_add h1 h2
    _ = _ := by rw [hGc3]; ring

/-- **One dyadic piece**: `τ |dPair (P_N A)| ≤ C N^{1-t}(1 + N^{1-2a} + N^{1/3}) D_t(A)^{1/3} XX`. -/
theorem dPair_piece_le {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : -1 < t)
    (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {N : ℝ}, 0 < N →
      ∀ {A : R3 → ℂ}, Integrable A → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖dPair e (lpPiece N A) u v‖ₑ ≤
        C * ENNReal.ofReal (N ^ (1 - t) * (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ))) *
          slobD t A ^ (1 / 3 : ℝ) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habZero_band ha14 ha3
  set W := kerW t (𝓕⁻ (dBumpDer e : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hW : W ≠ ⊤ := by
    have : kerW t (𝓕⁻ (dBumpDer e : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top ht0.le ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨C * W, ENNReal.mul_ne_top hC hW, ?_⟩
  intro τ hτ8 F N hN A hA hD u v
  set M := mcut (dBumpDer e) N A
  have hM3 : eLpNorm M 3 volume ≤ W * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) :=
    eLpNorm_mcut_le ht0 ht1 hN _ (dBumpDer_zero e) hA
  have hM3f : eLpNorm M 3 volume ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (ENNReal.mul_ne_top hW ENNReal.ofReal_ne_top)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)) hM3
  have hid := integral_deriv_pair e (integrable_lpPiece hN hA) (integrable_dPiece e hN hA)
    (fourier_dPiece e hN hA) u v
  have hdp : dPair e (lpPiece N A) u v = -((N : ℂ) * ∫ x, M x * u x * conj (v x)) := by
    rw [dPair, hid, ← integral_const_mul]
    congr 2; funext x; simp only [dPiece, M]; ring
  have hband := hb hτ8 F hN (dBumpDer e) (fun η h => dBumpDer_eq_zero e h) hA hM3f u v
  have hn : ‖(N : ℂ)‖ₑ = ENNReal.ofReal N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hN.le]
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set P := 1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ)
  have hP : 0 ≤ P := by
    have := Real.rpow_nonneg hN.le (1 - 2 * a); have := Real.rpow_nonneg hN.le (1 / 3 : ℝ)
    simp only [P]; linarith
  rw [hdp, eNorm_neg, eNorm_mul, hn]
  calc ENNReal.ofReal τ * (ENNReal.ofReal N * ‖∫ x, M x * u x * conj (v x)‖ₑ)
      = ENNReal.ofReal N * (ENNReal.ofReal τ * ‖∫ x, M x * u x * conj (v x)‖ₑ) := by ring
    _ ≤ ENNReal.ofReal N * (C * ENNReal.ofReal P * eLpNorm M 3 volume * X) := by gcongr
    _ ≤ ENNReal.ofReal N * (C * ENNReal.ofReal P *
          (W * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ)) * X) := by gcongr
    _ = C * W * (ENNReal.ofReal N * ENNReal.ofReal (N ^ (-t)) * ENNReal.ofReal P) *
          slobD t A ^ (1 / 3 : ℝ) * X := by ring
    _ = _ := by
        rw [← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_mul (by positivity),
          show N ^ (1 - t) = N * N ^ (-t) by
            rw [sub_eq_add_neg, Real.rpow_add hN, Real.rpow_one]]

/-- **The low piece**: `τ |dPair (A_{≤1})| ≤ C D_t(A)^{1/3} XX`. -/
theorem dPair_low_le {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (ht0 : -1 < t)
    (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame)
      {A : R3 → ℂ}, Integrable A → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ENNReal.ofReal τ * ‖dPair e (lpLow 1 A) u v‖ₑ ≤ C * slobD t A ^ (1 / 3 : ℝ) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨C, hC, hb⟩ := habZero_band ha14 ha3
  set W := kerW t (𝓕⁻ (bumpDer e : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hW : W ≠ ⊤ := by
    have : kerW t (𝓕⁻ (bumpDer e : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top ht0.le ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨C * ENNReal.ofReal 3 * W, ENNReal.mul_ne_top (ENNReal.mul_ne_top hC
    ENNReal.ofReal_ne_top) hW, ?_⟩
  intro τ hτ8 F A hA hD u v
  set M := mcut (bumpDer e) 1 A
  have hM3 : eLpNorm M 3 volume ≤ W * ENNReal.ofReal ((1 : ℝ) ^ (-t)) *
      slobD t A ^ (1 / 3 : ℝ) := eLpNorm_mcut_le ht0 ht1 one_pos _ (bumpDer_zero e) hA
  rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at hM3
  have hM3f : eLpNorm M 3 volume ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top hW
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD)) hM3
  have hid := integral_deriv_pair e (integrable_lpLow one_pos hA)
    (integrable_mcut one_pos (bumpDer e) hA) (fourier_dLow e hA) u v
  have hband := hb hτ8 F one_pos (bumpDer e) (fun η h => bumpDer_eq_zero e h) hA hM3f u v
  rw [Real.one_rpow, Real.one_rpow, show (1 : ℝ) + 1 + 1 = 3 by norm_num] at hband
  rw [dPair, hid, eNorm_neg]
  calc ENNReal.ofReal τ * ‖∫ x, M x * u x * conj (v x)‖ₑ
      ≤ C * ENNReal.ofReal 3 * eLpNorm M 3 volume *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := hband
    _ ≤ C * ENNReal.ofReal 3 * (W * slobD t A ^ (1 / 3 : ℝ)) *
          (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by gcongr
    _ = _ := by ring

/-! ### Summing the pieces -/

theorem exists_dyadic_between {τ : ℝ} (hτ : 1 ≤ τ) :
    ∃ K : ℕ, τ ≤ (2 : ℝ) ^ K ∧ (2 : ℝ) ^ K ≤ 2 * τ := by
  have hex : ∃ K : ℕ, τ ≤ (2 : ℝ) ^ K := by
    obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt τ (by norm_num : (1 : ℝ) < 2)
    exact ⟨K, hK.le⟩
  classical
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simp; linarith
  · have hlt := Nat.find_min hex (Nat.sub_lt hpos one_pos)
    push Not at hlt
    have : (2 : ℝ) ^ Nat.find hex = 2 * 2 ^ (Nat.find hex - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [this]; linarith

theorem ofReal_div_tau {τ β : ℝ} (hτ : 0 < τ) {x Y : ℝ≥0∞}
    (h : ENNReal.ofReal τ * x ≤ Y * ENNReal.ofReal (τ ^ β)) :
    x ≤ Y * ENNReal.ofReal (τ ^ (β - 1)) := by
  have he : ENNReal.ofReal (τ ^ β) = ENNReal.ofReal τ * ENNReal.ofReal (τ ^ (β - 1)) := by
    rw [← ENNReal.ofReal_mul hτ.le, show τ ^ β = τ ^ (1 + (β - 1)) by ring_nf,
      Real.rpow_add hτ, Real.rpow_one]
  rw [he, show Y * (ENNReal.ofReal τ * ENNReal.ofReal (τ ^ (β - 1))) =
    ENNReal.ofReal τ * (Y * ENNReal.ofReal (τ ^ (β - 1))) by ring] at h
  exact (ENNReal.mul_le_mul_iff_right (by simpa using hτ) ENNReal.ofReal_ne_top).1 h

/-- The weighted dyadic sum: `Σ_{k<K} N_k^{1-t}(1 + N_k^{1-2a} + N_k^{1/3}) ≤ C τ^{2-2a-t}`
when `2^K ≤ 2τ` (`N_k = 2^{k+1}`). -/
theorem sum_piece_weights_le {a t τ : ℝ} (ha3 : a < 1 / 3) (hβ : 0 < 2 - 2 * a - t)
    (hτ : 0 < τ) {K : ℕ} (hK : (2 : ℝ) ^ K ≤ 2 * τ) :
    ∑ k ∈ Finset.range K, ((2 : ℝ) ^ (k + 1)) ^ (1 - t) *
        (1 + ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) ≤
      3 * 4 ^ (2 - 2 * a - t) / (2 ^ (2 - 2 * a - t) - 1) * τ ^ (2 - 2 * a - t) := by
  set β := 2 - 2 * a - t
  set r : ℝ := 2 ^ β
  have hr1 : 1 < r := Real.one_lt_rpow (by norm_num) hβ
  have hterm : ∀ k : ℕ, ((2 : ℝ) ^ (k + 1)) ^ (1 - t) *
      (1 + ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ)) ≤
      3 * r ^ (k + 1) := by
    intro k
    set N : ℝ := (2 : ℝ) ^ (k + 1)
    have hN1 : 1 ≤ N := one_le_pow₀ (by norm_num)
    have h1 : 1 ≤ N ^ (1 - 2 * a) := Real.one_le_rpow hN1 (by linarith)
    have h2 : N ^ (1 / 3 : ℝ) ≤ N ^ (1 - 2 * a) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hNr : r ^ (k + 1) = N ^ β := by
      simp only [r, N]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [hNr]
    have hNβ : N ^ (1 - t) * N ^ (1 - 2 * a) = N ^ β := by
      rw [← Real.rpow_add (by linarith)]; congr 1; simp only [β]; ring
    have h0 : 0 ≤ N ^ (1 - t) := Real.rpow_nonneg (by linarith) _
    calc N ^ (1 - t) * (1 + N ^ (1 - 2 * a) + N ^ (1 / 3 : ℝ))
        ≤ N ^ (1 - t) * (3 * N ^ (1 - 2 * a)) := by gcongr; linarith
      _ = 3 * N ^ β := by rw [← hNβ]; ring
  have hgeom0 : ∀ n : ℕ, (∑ k ∈ Finset.range n, r ^ (k + 1)) * (r - 1) ≤ r ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp; linarith
    | succ n ih =>
      rw [Finset.sum_range_succ, add_mul]
      have e1 : r ^ (n + 1 + 1) = r ^ (n + 1) * r := pow_succ r (n + 1)
      nlinarith
  have hgeom : ∑ k ∈ Finset.range K, r ^ (k + 1) ≤ r ^ (K + 1) / (r - 1) :=
    (le_div_iff₀ (by linarith)).2 (hgeom0 K)
  have hrK : r ^ (K + 1) ≤ 4 ^ β * τ ^ β := by
    have : r ^ (K + 1) = ((2 : ℝ) ^ (K + 1)) ^ β := by
      simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), mul_comm]
    rw [this, ← Real.mul_rpow (by norm_num) hτ.le]
    exact Real.rpow_le_rpow (by positivity) (by rw [pow_succ]; linarith) hβ.le
  calc _ ≤ ∑ k ∈ Finset.range K, 3 * r ^ (k + 1) := Finset.sum_le_sum fun k _ => hterm k
    _ = 3 * ∑ k ∈ Finset.range K, r ^ (k + 1) := by rw [Finset.mul_sum]
    _ ≤ 3 * (r ^ (K + 1) / (r - 1)) := by gcongr
    _ ≤ 3 * (4 ^ β * τ ^ β / (r - 1)) := by gcongr
    _ = _ := by ring

/-! ### The derivative pairing decays on every frame (`t > 1/3`) -/

/-- **Derivative pairing, every frame**: for `1/4 < a < 1/3` and `1 - 2a < t ≤ 1`,
`|∫ A ∂_e(u v̄)| ≤ C τ^{-(2a+t-1)} D_t(A)^{1/3} X(u)^½ X(v)^½`. -/
theorem habDPair_decay {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (hat : 1 - 2 * a < t)
    (ht1 : t ≤ 1) (e : R3) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖dPair e A u v‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-(2 * a + t - 1))) *
        slobD t A ^ (1 / 3 : ℝ) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  have ht0 : 0 < t := by linarith
  have hβ : 0 < 2 - 2 * a - t := by linarith
  obtain ⟨Ch, hCh, hh⟩ := dPair_high_le e
  obtain ⟨Cl, hCl, hl⟩ := dPair_low_le ha14 ha3 (by linarith) ht1 e
  obtain ⟨Cp, hCp, hp⟩ := dPair_piece_le ha14 ha3 (by linarith) ht1 e
  set Wb := kerW t (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW t (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  set CS : ℝ := 3 * 4 ^ (2 - 2 * a - t) / (2 ^ (2 - 2 * a - t) - 1)
  have hCS : 0 ≤ CS := by
    have : 1 < (2 : ℝ) ^ (2 - 2 * a - t) := Real.one_lt_rpow (by norm_num) hβ
    have : 0 < (4 : ℝ) ^ (2 - 2 * a - t) := by positivity
    simp only [CS]; positivity
  refine ⟨Ch * Wb + (Cl + Cp * ENNReal.ofReal CS), ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top hCh hWb, ENNReal.add_ne_top.2 ⟨hCl,
      ENNReal.mul_ne_top hCp ENNReal.ofReal_ne_top⟩⟩, ?_⟩
  intro τ hτ8 F A hA hA3 hD u v
  have hτ : 0 < τ := by linarith
  obtain ⟨K, hK1, hK2⟩ := exists_dyadic_between (by linarith : (1 : ℝ) ≤ τ)
  set N : ℝ := 2 ^ K
  have hN : 0 < N := by positivity
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set D3 := slobD t A ^ (1 / 3 : ℝ)
  set c := 2 * a + t - 1
  -- measurability and L³ facts
  have hD3f : D3 ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hD
  have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hBm : AEStronglyMeasurable (lpLow N A) volume :=
    (continuous_lpLow hN hA).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (A - lpLow N A) volume := hA.1.sub hBm
  have hG3 : eLpNorm (A - lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  have hsplit : dPair e A u v = dPair e (lpLow N A) u v + dPair e (A - lpLow N A) u v := by
    rw [← dPair_add hBm hB3 hGm hG3]; congr 1; abel
  -- the low frequencies, as pieces
  have hpc : ∀ k : ℕ, 𝓕⁻ (UnboundedMagneticUniformA3D.pieceH A k) = lpPiece (2 ^ (k + 1)) A :=
    fun k => rfl
  have hlow : 𝓕⁻ (UnboundedMagneticUniformA3D.lowH A) = lpLow 1 A := rfl
  have hdec := lpLow_eq_pieces A hA K
  rw [hlow] at hdec
  simp only [hpc] at hdec
  have hPm : ∀ k : ℕ, AEStronglyMeasurable (lpPiece (2 ^ (k + 1)) A) volume := fun k =>
    (continuous_fourierInv_of_integrable (integrable_piece (by positivity) dBump hA)).aestronglyMeasurable
  have hP3 : ∀ k : ℕ, eLpNorm (lpPiece (2 ^ (k + 1)) A) 3 volume ≠ ⊤ := fun k =>
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (by
        rw [← SchwartzMap.fourierInv_coe]; exact (kerW_lt_top (by linarith) ht1 _).ne))
      ENNReal.ofReal_ne_top) hD3f) (eLpNorm_lpPiece_le (by linarith) ht1 (by positivity) hA)
  have hL1m : AEStronglyMeasurable (lpLow 1 A) volume :=
    (continuous_lpLow one_pos hA).aestronglyMeasurable
  have hL13 : eLpNorm (lpLow 1 A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le one_pos hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hSm : AEStronglyMeasurable (∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A) volume :=
    Finset.aestronglyMeasurable_sum _ fun k _ => hPm k
  have hS3 : eLpNorm (∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A) 3 volume ≠ ⊤ :=
    (memLp_finsetSum' (Finset.range K) fun k _ =>
      (memLp_iff.2 (hP3 k).lt_top : MemLp (lpPiece (2 ^ (k + 1)) A) 3)).eLpNorm_ne_top
  have hlowdec : dPair e (lpLow N A) u v = dPair e (lpLow 1 A) u v +
      ∑ k ∈ Finset.range K, dPair e (lpPiece (2 ^ (k + 1)) A) u v := by
    rw [show lpLow N A = lpLow 1 A + ∑ k ∈ Finset.range K, lpPiece (2 ^ (k + 1)) A from hdec,
      dPair_add hL1m hL13 hSm hS3, dPair_sum _ (fun k _ => hPm k) (fun k _ => hP3 k)]
  -- τ times the low part
  set wt : ℕ → ℝ := fun k => ((2 : ℝ) ^ (k + 1)) ^ (1 - t) *
    (1 + ((2 : ℝ) ^ (k + 1)) ^ (1 - 2 * a) + ((2 : ℝ) ^ (k + 1)) ^ (1 / 3 : ℝ))
  have hwt0 : ∀ k, 0 ≤ wt k := fun k => by simp only [wt]; positivity
  have hsum := sum_piece_weights_le ha3 hβ hτ hK2
  have hτβ : 1 ≤ τ ^ (2 - 2 * a - t) := Real.one_le_rpow (by linarith) hβ.le
  have hLow : ENNReal.ofReal τ * ‖dPair e (lpLow N A) u v‖ₑ ≤
      (Cl + Cp * ENNReal.ofReal CS) * D3 * X * ENNReal.ofReal (τ ^ (2 - 2 * a - t)) := by
    rw [hlowdec]
    calc ENNReal.ofReal τ * ‖dPair e (lpLow 1 A) u v +
          ∑ k ∈ Finset.range K, dPair e (lpPiece (2 ^ (k + 1)) A) u v‖ₑ
        ≤ ENNReal.ofReal τ * ‖dPair e (lpLow 1 A) u v‖ₑ +
          ∑ k ∈ Finset.range K, ENNReal.ofReal τ * ‖dPair e (lpPiece (2 ^ (k + 1)) A) u v‖ₑ := by
          rw [← Finset.mul_sum, ← mul_add]; gcongr
          exact (eNorm_add_le _ _).trans (add_le_add le_rfl (eNorm_sum_le _ _))
      _ ≤ Cl * D3 * X + ∑ k ∈ Finset.range K, Cp * ENNReal.ofReal (wt k) * D3 * X := by
          refine add_le_add (hl hτ8 F hA hD u v) (Finset.sum_le_sum fun k _ => ?_)
          exact hp hτ8 F (by positivity) hA hD u v
      _ = Cl * D3 * X + Cp * ENNReal.ofReal (∑ k ∈ Finset.range K, wt k) * D3 * X := by
          rw [ENNReal.ofReal_sum_of_nonneg fun k _ => hwt0 k, Finset.mul_sum, Finset.sum_mul,
            Finset.sum_mul]
      _ ≤ Cl * D3 * X * ENNReal.ofReal (τ ^ (2 - 2 * a - t)) +
          Cp * ENNReal.ofReal (CS * τ ^ (2 - 2 * a - t)) * D3 * X := by
          refine add_le_add (le_mul_of_one_le_right' (by
            rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hτβ)) ?_
          gcongr
      _ = _ := by rw [ENNReal.ofReal_mul hCS]; ring
  have hLow' := ofReal_div_tau hτ hLow
  rw [show 2 - 2 * a - t - 1 = -c by simp only [c]; ring] at hLow'
  -- the high part
  have hHigh : ‖dPair e (A - lpLow N A) u v‖ₑ ≤ Ch * Wb * ENNReal.ofReal (τ ^ (-c)) * D3 * X := by
    calc ‖dPair e (A - lpLow N A) u v‖ₑ ≤ Ch * eLpNorm (A - lpLow N A) 3 volume * X :=
          hh hτ8 F hK1 hA hA3 u v
      _ ≤ Ch * (Wb * ENNReal.ofReal (N ^ (-t)) * D3) * X := by
          gcongr; exact eLpNorm_sub_lpLow_le (by linarith) ht1 hN hA
      _ ≤ Ch * (Wb * ENNReal.ofReal (τ ^ (-c)) * D3) * X := by
          gcongr
          calc N ^ (-t) ≤ τ ^ (-t) := Real.rpow_le_rpow_of_nonpos hτ hK1 (by linarith)
            _ ≤ τ ^ (-c) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp only [c]; linarith)
      _ = _ := by ring
  rw [hsplit]
  calc ‖dPair e (lpLow N A) u v + dPair e (A - lpLow N A) u v‖ₑ
      ≤ ‖dPair e (lpLow N A) u v‖ₑ + ‖dPair e (A - lpLow N A) u v‖ₑ := eNorm_add_le _ _
    _ ≤ (Cl + Cp * ENNReal.ofReal CS) * D3 * X * ENNReal.ofReal (τ ^ (-c)) +
        Ch * Wb * ENNReal.ofReal (τ ^ (-c)) * D3 * X := add_le_add hLow' hHigh
    _ = _ := by ring

/-! ### Q2u: the electric potential `q = g₀ + Σ ∂ⱼ gⱼ` on every frame -/

open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D in
/-- Product rule for MS0's `pd` on `u · conj v`. -/
theorem pd_mul_conj (j : Fin 3) (u v : 𝓢(R3, ℂ)) (x : R3) :
    pd j (fun y => u y * conj (v y)) x =
      (∂_{habE j} u) x * conj (v x) + u x * conj ((∂_{habE j} v) x) := by
  have hu : DifferentiableAt ℝ u x := (u.differentiableAt)
  have hv : DifferentiableAt ℝ (fun y => conj (v y)) x :=
    (Complex.conjCLE.toContinuousLinearMap.differentiableAt).comp x v.differentiableAt
  have hcv : fderiv ℝ (fun y => conj (v y)) x =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x
      v.differentiableAt.hasFDerivAt).fderiv
  simp only [pd]
  rw [fderiv_fun_mul hu hv, hcv, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    smul_eq_mul, habE]
  simp
  ring

/-- MS0's `q` paired against `b · conj v` (the KU interface `qPair`). -/
def qPair (g0 : R3 → ℂ) (g : Fin 3 → R3 → ℂ) (b : R3 → ℂ) (v : 𝓢(R3, ℂ)) : ℂ :=
  (∫ x, g0 x * b x * conj (v x)) -
    ∑ j, ∫ x, g j x *
      MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D.pd j
        (fun y => b y * conj (v y)) x

theorem qPair_schwartz (g0 : R3 → ℂ) {g : Fin 3 → R3 → ℂ}
    (hgm : ∀ j, AEStronglyMeasurable (g j) volume) (hg3 : ∀ j, eLpNorm (g j) 3 volume ≠ ⊤)
    (u v : 𝓢(R3, ℂ)) :
    qPair g0 g u v = (∫ x, g0 x * u x * conj (v x)) - ∑ j, dPair (habE j) (g j) u v := by
  simp only [qPair, pd_mul_conj, dPair]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨h1, h2⟩ := integrable_pair_terms (hgm j) (hg3 j) (habE j) u v
  rw [← integral_add h1 h2]
  congr 1; funext x; ring

/-- **Zero-order term, every frame**: `|∫ g₀ u v̄| ≤ C τ^{-1} (‖g₀‖₃ + D_t(g₀)^{1/3}) XX`. -/
theorem habZero_full_le {a t : ℝ} (ha14 : 1 / 4 < a) (ha3 : a < 1 / 3) (h1 : 1 - 2 * a < t)
    (h2 : 1 / 3 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame) {A : R3 → ℂ}, Integrable A →
      MemLp A 3 → slobD t A ≠ ⊤ → ∀ (u v : 𝓢(R3, ℂ)),
      ‖∫ x, A x * u x * conj (v x)‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-1 : ℝ)) *
        (eLpNorm A 3 volume + slobD t A ^ (1 / 3 : ℝ)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  obtain ⟨CL, hCL, hL⟩ := habU1_full ha14 ha3 h1 h2 ht1
  obtain ⟨CH, hCH, hH⟩ := habZero_of_lowLow
  set Wb := kerW t (𝓕⁻ (lpBump : R3 → ℂ)) ^ (2 / 3 : ℝ)
  have hWb : Wb ≠ ⊤ := by
    have : kerW t (𝓕⁻ (lpBump : R3 → ℂ)) < ⊤ := by
      rw [← SchwartzMap.fourierInv_coe]; exact kerW_lt_top (by linarith) ht1 _
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) this.ne
  refine ⟨CL + CH * Wb, ENNReal.add_ne_top.2 ⟨hCL, ENNReal.mul_ne_top hCH hWb⟩, ?_⟩
  intro τ hτ8 F A hA hA3 hD u v
  have hτ : 0 < τ := by linarith
  obtain ⟨K, hK1, -⟩ := exists_dyadic_between (by linarith : (1 : ℝ) ≤ τ)
  set N : ℝ := 2 ^ K
  have hN : 0 < N := by positivity
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set S := eLpNorm A 3 volume + slobD t A ^ (1 / 3 : ℝ)
  have hB3 : eLpNorm (lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_lpLow_le hN hA).trans_lt
      (ENNReal.mul_lt_top lintegral_fourierInv_lpBump_lt_top hA3.eLpNorm_lt_top)).ne
  have hBm : AEStronglyMeasurable (lpLow N A) volume :=
    (continuous_lpLow hN hA).aestronglyMeasurable
  have hGm : AEStronglyMeasurable (A - lpLow N A) volume := hA.1.sub hBm
  have hG3 : eLpNorm (A - lpLow N A) 3 volume ≠ ⊤ :=
    ((eLpNorm_sub_le (by norm_num)).trans_lt
      (ENNReal.add_lt_top.2 ⟨hA3.eLpNorm_lt_top, hB3.lt_top⟩)).ne
  have I1 := integrable_mul_conj_of hBm hB3 u.continuous.aestronglyMeasurable
    (u.memLp 6).eLpNorm_ne_top v.continuous.aestronglyMeasurable (v.memLp 2).eLpNorm_ne_top
  have I2 := integrable_mul_conj_of hGm hG3 u.continuous.aestronglyMeasurable
    (u.memLp 6).eLpNorm_ne_top v.continuous.aestronglyMeasurable (v.memLp 2).eLpNorm_ne_top
  have hsplit : ∫ x, A x * u x * conj (v x) = (∫ x, lpLow N A x * u x * conj (v x)) +
      ∫ x, (A - lpLow N A) x * u x * conj (v x) := by
    rw [← integral_add I1 I2]; congr 1; funext x; simp only [Pi.sub_apply]; ring
  have hlo := hL hτ8 F hA hA3 hD K u v
  have hhi := hH hτ8 F hGm hG3 u v (lowLow_sub_lpLow_eq_zero hτ hK1 F hA hA3 u v)
  have hG : eLpNorm (A - lpLow N A) 3 volume ≤ Wb * S := by
    calc _ ≤ Wb * ENNReal.ofReal (N ^ (-t)) * slobD t A ^ (1 / 3 : ℝ) :=
          eLpNorm_sub_lpLow_le (by linarith) ht1 hN hA
      _ ≤ Wb * 1 * slobD t A ^ (1 / 3 : ℝ) := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
            (one_le_pow₀ (by norm_num)) (by linarith))
      _ ≤ Wb * S := by rw [mul_one]; gcongr; exact le_add_self
  have hτb : ENNReal.ofReal τ * ‖∫ x, A x * u x * conj (v x)‖ₑ ≤
      (CL + CH * Wb) * S * X * ENNReal.ofReal (τ ^ (0 : ℝ)) := by
    rw [Real.rpow_zero, ENNReal.ofReal_one, mul_one, hsplit]
    calc ENNReal.ofReal τ * ‖(∫ x, lpLow N A x * u x * conj (v x)) +
          ∫ x, (A - lpLow N A) x * u x * conj (v x)‖ₑ
        ≤ ENNReal.ofReal τ * ‖∫ x, lpLow N A x * u x * conj (v x)‖ₑ +
          ENNReal.ofReal τ * ‖∫ x, (A - lpLow N A) x * u x * conj (v x)‖ₑ := by
          rw [← mul_add]; gcongr; exact eNorm_add_le _ _
      _ ≤ CL * S * X + CH * (Wb * S) * X := add_le_add hlo (hhi.trans (by gcongr))
      _ = _ := by ring
  have := ofReal_div_tau hτ hτb
  rw [show (0 : ℝ) - 1 = -1 by norm_num] at this
  calc _ ≤ _ := this
    _ = _ := by ring

/-- **Q2u (`habU2a_uniform`)**: for `1/3 < t ≤ 1` there are `C`, `c > 0` such that on every frame
and every `τ ≥ 8`, `|⟨q, u v̄⟩| ≤ C τ^{-c} M X(u)^½ X(v)^½`, `q = g₀ + Σⱼ ∂ⱼ gⱼ`,
`M = ‖g₀‖_{W^{t,3}} + Σⱼ ‖gⱼ‖_{W^{t,3}}` (MS0's `slobNorm`). -/
theorem habU2a_uniform {t : ℝ} (ht : 1 / 3 < t) (ht1 : t ≤ 1) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∃ c : ℝ, 0 < c ∧ ∀ {τ : ℝ}, 8 ≤ τ → ∀ (F : HabFrame)
      {g0 : R3 → ℂ} {g : Fin 3 → R3 → ℂ}, Integrable g0 → (∀ j, Integrable (g j)) →
      UnboundedMagneticStability3D.slobNorm t g0 ≠ ⊤ →
      (∀ j, UnboundedMagneticStability3D.slobNorm t (g j) ≠ ⊤) → ∀ (u v : 𝓢(R3, ℂ)),
      ‖qPair g0 g u v‖ₑ ≤ C * ENNReal.ofReal (τ ^ (-c)) *
        (UnboundedMagneticStability3D.slobNorm t g0 +
          ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)) *
        (habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)) := by
  set a : ℝ := (1 / 3 + max (1 / 4) ((1 - t) / 2)) / 2
  have hm1 : 1 / 4 ≤ max (1 / 4) ((1 - t) / 2) := le_max_left _ _
  have hm2 : (1 - t) / 2 ≤ max (1 / 4) ((1 - t) / 2) := le_max_right _ _
  have hm3 : max (1 / 4) ((1 - t) / 2) < 1 / 3 := max_lt (by norm_num) (by linarith)
  have ha14 : 1 / 4 < a := by simp only [a]; linarith
  have ha3 : a < 1 / 3 := by simp only [a]; linarith
  have hat : 1 - 2 * a < t := by simp only [a]; linarith
  obtain ⟨C0, hC0, h0⟩ := habZero_full_le ha14 ha3 hat ht ht1
  choose Cj hCj hj using fun j : Fin 3 => habDPair_decay ha14 ha3 hat ht1 (habE j)
  set c := 2 * a + t - 1
  have hc : 0 < c := by simp only [c]; linarith
  have hc1 : c ≤ 1 := by simp only [c]; linarith
  refine ⟨C0 + ∑ j, Cj j, ENNReal.add_ne_top.2 ⟨hC0, ENNReal.sum_ne_top.2 fun j _ => hCj j⟩,
    c, hc, ?_⟩
  intro τ hτ8 F g0 g hg0 hg hS0 hSj u v
  have hτ : 0 < τ := by linarith
  obtain ⟨h03, hD0⟩ := memLp_slobD_of_slobNorm hS0
  have hj3 := fun j => memLp_slobD_of_slobNorm (hSj j)
  have hgm : ∀ j, AEStronglyMeasurable (g j) volume := fun j => (hg j).1
  have hg3 : ∀ j, eLpNorm (g j) 3 volume ≠ ⊤ := fun j => (hj3 j).1.eLpNorm_ne_top
  set X := habX τ F (1 / 2) u ^ (1 / 2 : ℝ) * habX τ F (1 / 2) v ^ (1 / 2 : ℝ)
  set M := UnboundedMagneticStability3D.slobNorm t g0 +
    ∑ j, UnboundedMagneticStability3D.slobNorm t (g j)
  set E := ENNReal.ofReal (τ ^ (-c))
  have hE : ENNReal.ofReal (τ ^ (-1 : ℝ)) ≤ E :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hS0le : UnboundedMagneticStability3D.slobNorm t g0 ≤ M := le_self_add
  have hSjle : ∀ j, UnboundedMagneticStability3D.slobNorm t (g j) ≤ M := fun j =>
    (Finset.single_le_sum (f := fun j => UnboundedMagneticStability3D.slobNorm t (g j))
      (fun _ _ => zero_le) (Finset.mem_univ j)).trans le_add_self
  have hDj : ∀ j, slobD t (g j) ^ (1 / 3 : ℝ) ≤ M := fun j => le_add_self.trans (hSjle j)
  rw [qPair_schwartz g0 hgm hg3 u v]
  calc ‖(∫ x, g0 x * u x * conj (v x)) - ∑ j, dPair (habE j) (g j) u v‖ₑ
      ≤ ‖∫ x, g0 x * u x * conj (v x)‖ₑ + ∑ j, ‖dPair (habE j) (g j) u v‖ₑ :=
        eNorm_sub_le.trans (add_le_add le_rfl (eNorm_sum_le _ _))
    _ ≤ C0 * E * M * X + ∑ j, Cj j * E * M * X := by
        refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
        · calc _ ≤ C0 * ENNReal.ofReal (τ ^ (-1 : ℝ)) *
                (eLpNorm g0 3 volume + slobD t g0 ^ (1 / 3 : ℝ)) * X :=
                h0 hτ8 F hg0 h03 hD0 u v
            _ ≤ C0 * E * M * X := by gcongr; exact hS0le
        · calc _ ≤ Cj j * E * slobD t (g j) ^ (1 / 3 : ℝ) * X :=
                hj j hτ8 F (hg j) (hj3 j).1 (hj3 j).2 u v
            _ ≤ Cj j * E * M * X := by gcongr; exact hDj j
    _ = _ := by rw [add_mul, add_mul, add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]

end MathlibExt.Analysis.Scattering.UnboundedMagneticUniformQ3D
