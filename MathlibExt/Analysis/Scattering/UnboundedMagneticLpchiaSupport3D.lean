/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaLP3D

/-!
# Fourier support of a product (rung A2-3d-4c of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

`𝓕(u v)(ξ) = ∫ 𝓕u(ζ) 𝓕v(ξ − ζ) dζ` when `u` is continuous with `u, 𝓕u` integrable and `v` is
integrable (Fourier inversion for `u`, then Fubini). Hence `𝓕(u v)(ξ) = 0` when `𝓕v` vanishes on
`ξ − supp 𝓕u`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open MathlibExt.Analysis.Scattering.HabermanLpchiaL13D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2
open scoped ENNReal ContDiff SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem fourier_mul_eq_integral {u v : R3 → ℂ} (hu : Continuous u) (hu1 : Integrable u)
    (hFu : Integrable (𝓕 u)) (hv : Integrable v) (ξ : R3) :
    𝓕 (fun x => u x * v x) ξ = ∫ ζ, 𝓕 u ζ * 𝓕 v (ξ - ζ) := by
  have hinv := hu.fourierInv_fourier_eq hu1 hFu
  have hux : ∀ x, u x = ∫ ζ, (𝐞 (inner ℝ ζ x) : ℂ) * 𝓕 u ζ := fun x => by
    conv_lhs => rw [← hinv]
    rw [Real.fourierInv_eq]; simp_rw [Circle.smul_def, smul_eq_mul]
  have hint : Integrable (fun p : R3 × R3 =>
      (𝐞 (-inner ℝ p.1 ξ) : ℂ) * ((𝐞 (inner ℝ p.2 p.1) : ℂ) * 𝓕 u p.2) * v p.1)
      (volume.prod volume) := by
    have hprod : Integrable (fun p : R3 × R3 => v p.1 * 𝓕 u p.2) (volume.prod volume) :=
      hv.mul_prod hFu
    refine hprod.mono ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have hc : Continuous fun p : R3 × R3 =>
          (𝐞 (-inner ℝ p.1 ξ) : ℂ) * (𝐞 (inner ℝ p.2 p.1) : ℂ) := by
        have := Real.continuous_fourierChar; fun_prop
      refine ((hc.aestronglyMeasurable.mul hprod.aestronglyMeasurable).congr
        (Filter.Eventually.of_forall fun p => ?_))
      simp only [Pi.mul_apply]; ring
    · simp only [norm_mul, Circle.norm_coe, one_mul]; rw [mul_comm]
  calc 𝓕 (fun x => u x * v x) ξ
      = ∫ x, ∫ ζ, (𝐞 (-inner ℝ x ξ) : ℂ) * ((𝐞 (inner ℝ ζ x) : ℂ) * 𝓕 u ζ) * v x := by
        rw [Real.fourier_eq]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Circle.smul_def, smul_eq_mul]
        rw [hux x, ← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        ring
    _ = ∫ ζ, ∫ x, (𝐞 (-inner ℝ x ξ) : ℂ) * ((𝐞 (inner ℝ ζ x) : ℂ) * 𝓕 u ζ) * v x :=
        integral_integral_swap hint
    _ = ∫ ζ, 𝓕 u ζ * 𝓕 v (ξ - ζ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        simp only
        rw [Real.fourier_eq v (ξ - ζ), ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [Circle.smul_def, smul_eq_mul, inner_sub_right, real_inner_comm ζ x]
        rw [show -(inner ℝ x ξ - inner ℝ ζ x) = -inner ℝ x ξ + inner ℝ ζ x by ring,
          AddChar.map_add_eq_mul, Circle.coe_mul]
        ring

/-- **Support form**: `𝓕(u v)(ξ) = 0` if `𝓕v (ξ - ζ) = 0` wherever `𝓕u ζ ≠ 0`. -/
theorem fourier_mul_eq_zero {u v : R3 → ℂ} (hu : Continuous u) (hu1 : Integrable u)
    (hFu : Integrable (𝓕 u)) (hv : Integrable v) {ξ : R3}
    (hs : ∀ ζ, 𝓕 u ζ ≠ 0 → 𝓕 v (ξ - ζ) = 0) : 𝓕 (fun x => u x * v x) ξ = 0 := by
  rw [fourier_mul_eq_integral hu hu1 hFu hv]
  refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun ζ => ?_)
  by_cases h : 𝓕 u ζ = 0
  · simp [h]
  · simp [hs ζ h]

theorem integrable_fourier_cc {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    Integrable (𝓕 f) := by
  set S : 𝓢(R3, ℂ) := hfc.toSchwartzMap hf
  have : 𝓕 f = ((𝓕 S : 𝓢(R3, ℂ)) : R3 → ℂ) := by rw [SchwartzMap.fourier_coe]; rfl
  rw [this]; exact (𝓕 S : 𝓢(R3, ℂ)).integrable

/-- the standard-frame box `|⟨e₁,ξ⟩| ≤ μ, |⟨e₂,ξ⟩| ≤ l`. -/
def boxS (μ l : ℝ) : Set R3 := {ξ | |inner ℝ (ev 0) ξ| ≤ μ ∧ |inner ℝ (ev 1) ξ| ≤ l}

theorem phiB_div_eq_zero {a t : ℝ} (ha : 0 < a) (ht : 2 * a ≤ |t|) : phiB (t / a) = 0 :=
  phiB_eq_zero (by rw [abs_div, abs_of_pos ha, le_div_iff₀ ha]; linarith)

theorem phiB_div_eq_one {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ a) : phiB (t / a) = 1 :=
  phiB_eq_one (by rw [abs_div, abs_of_pos ha, div_le_one ha]; exact ht)

theorem fourier_planeConv_kB {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {f : R3 → ℂ}
    (hf : Integrable f) (hfm : Measurable f) (ξ : R3) :
    𝓕 (planeConv (scaleK μ l kB kB) f) ξ =
      ((phiB (inner ℝ (ev 0) ξ / μ) * phiB (inner ℝ (ev 1) ξ / l) : ℝ) : ℂ) * 𝓕 f ξ := by
  rw [fourier_planeConv_scaleK hμ hl integrable_kB integrable_kB measurable_kB measurable_kB hf
    hfm, fourier_kB, fourier_kB]; push_cast; ring

theorem lintegral_sq_eq_fourier3 {f : R3 → ℂ} (hf1 : Integrable f) (hf2 : MemLp f 2) :
    ∫⁻ z, ‖f z‖ₑ ^ 2 = ∫⁻ η, ‖𝓕 f η‖ₑ ^ 2 := by
  have h := eLpNorm_two_fourier hf1 hf2
  have e : ∀ g : R3 → ℂ, AEStronglyMeasurable g →
      eLpNorm g 2 volume ^ (2 : ℝ) = ∫⁻ z, ‖g z‖ₑ ^ 2 := fun g hg => by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
      ← ENNReal.rpow_mul]
    norm_num
  rw [← e f hf1.aestronglyMeasurable, ← e _ (memLp_two_fourier hf1 hf2).aestronglyMeasurable, h]

theorem measurableSet_boxS (μ l : ℝ) : MeasurableSet (boxS μ l) := by
  have h0 : Continuous fun ξ : R3 => |inner ℝ (ev 0) ξ| := by fun_prop
  have h1 : Continuous fun ξ : R3 => |inner ℝ (ev 1) ξ| := by fun_prop
  exact (measurableSet_le h0.measurable measurable_const).inter
    (measurableSet_le h1.measurable measurable_const)

/-- **Case (I) of d4**: a factor with plane frequencies `≤ (μ/4, l/4)` only sees `ĥ` on the
box `(4μ, 4l)`. -/
theorem lintegral_box_lowmul_le {μ l : ℝ} (hμ : 0 < μ) (hl : 0 < l) {f h : R3 → ℂ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hh : ContDiff ℝ ∞ h)
    (hhc : HasCompactSupport h) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) :
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (scaleK (μ / 8) (l / 8) kB kB) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (((∫ y, ‖scaleK (μ / 8) (l / 8) kB kB y‖) * M) ^ 2) *
        ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
  set L := scaleK (μ / 8) (l / 8) kB kB
  set W := scaleK (2 * μ) (2 * l) kB kB
  have hL : Integrable L := integrable_scaleK' (by positivity) (by positivity) integrable_kB
    integrable_kB
  have hW : Integrable W := integrable_scaleK' (by positivity) (by positivity) integrable_kB
    integrable_kB
  have hLm : Measurable L := measurable_scaleK measurable_kB measurable_kB
  have hWm : Measurable W := measurable_scaleK measurable_kB measurable_kB
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  set u := planeConv L f
  have hu : Continuous u := continuous_planeConv hL hf.continuous hM
  have hu1 : Integrable u := integrable_planeConv hL hLm hf1 hf.continuous.measurable
  have huM : ∀ x, ‖u x‖ ≤ (∫ y, ‖L y‖) * M := norm_planeConv_le hL hM
  have hFu : ∀ ζ, 𝓕 u ζ = ((phiB (inner ℝ (ev 0) ζ / (μ / 8)) *
      phiB (inner ℝ (ev 1) ζ / (l / 8)) : ℝ) : ℂ) * 𝓕 f ζ :=
    fourier_planeConv_kB (by positivity) (by positivity) hf1 hf.continuous.measurable
  have hFu1 : Integrable (𝓕 u) := by
    have e : 𝓕 u = fun ζ => ((phiB (inner ℝ (ev 0) ζ / (μ / 8)) *
        phiB (inner ℝ (ev 1) ζ / (l / 8)) : ℝ) : ℂ) * 𝓕 f ζ := funext hFu
    rw [e]
    refine (integrable_fourier_cc hf hfc).bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall
      fun ζ => ?_)
    · exact (Complex.continuous_ofReal.comp ((contDiff_phiB.continuous.comp (by fun_prop)).mul
        (contDiff_phiB.continuous.comp (by fun_prop)))).aestronglyMeasurable
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (phiB_nonneg _)
        (phiB_nonneg _))]
      simpa using mul_le_mul (phiB_le_one _) (phiB_le_one _) (phiB_nonneg _) zero_le_one
  set hn := planeConv W h
  have hn1 : Integrable hn := integrable_planeConv hW hWm hh1 hh.continuous.measurable
  have hFn : ∀ η, 𝓕 hn η = ((phiB (inner ℝ (ev 0) η / (2 * μ)) *
      phiB (inner ℝ (ev 1) η / (2 * l)) : ℝ) : ℂ) * 𝓕 h η :=
    fourier_planeConv_kB (by positivity) (by positivity) hh1 hh.continuous.measurable
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have hnM : ∀ x, ‖hn x‖ ≤ (∫ y, ‖W y‖) * Mh := norm_planeConv_le hW hMh
  -- Step A: on the box only `hn` matters.
  have hA : ∀ ξ ∈ boxS μ l, 𝓕 (fun x => u x * h x) ξ = 𝓕 (fun x => u x * hn x) ξ := by
    intro ξ hξ
    rw [fourier_mul_eq_integral hu hu1 hFu1 hh1, fourier_mul_eq_integral hu hu1 hFu1 hn1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    by_cases h0 : 𝓕 u ζ = 0
    · simp [h0]
    · have hz0 : |inner ℝ (ev 0) ζ| < 2 * (μ / 8) := by
        by_contra hc; rw [not_lt] at hc
        exact h0 (by rw [hFu, phiB_div_eq_zero (by positivity) hc]; simp)
      have hz1 : |inner ℝ (ev 1) ζ| < 2 * (l / 8) := by
        by_contra hc; rw [not_lt] at hc
        exact h0 (by rw [hFu, phiB_div_eq_zero (by positivity) hc]; simp)
      have e0 : phiB (inner ℝ (ev 0) (ξ - ζ) / (2 * μ)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 0) ξ) (inner ℝ (ev 0) ζ)
        linarith [hξ.1]
      have e1 : phiB (inner ℝ (ev 1) (ξ - ζ) / (2 * l)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 1) ξ) (inner ℝ (ev 1) ζ)
        linarith [hξ.2]
      show 𝓕 u ζ * 𝓕 h (ξ - ζ) = 𝓕 u ζ * 𝓕 hn (ξ - ζ)
      rw [hFn, e0, e1]; simp
  -- Step B: Plancherel and the sup bound.
  have hp1 : Integrable (fun x => u x * hn x) :=
    hn1.bdd_mul (c := (∫ y, ‖L y‖) * M) hu.aestronglyMeasurable
      (Filter.Eventually.of_forall huM)
  have hp2 : MemLp (fun x => u x * hn x) 2 := by
    refine memLp_two_of_bound hp1 (M := (∫ y, ‖L y‖) * M * ((∫ y, ‖W y‖) * Mh)) fun x => ?_
    rw [norm_mul]
    exact mul_le_mul (huM x) (hnM x) (norm_nonneg _) ((norm_nonneg _).trans (huM x))
  have hn2 : MemLp hn 2 := memLp_two_of_bound hn1 hnM
  calc ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => u x * h x) ξ‖ₑ ^ 2
      = ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => u x * hn x) ξ‖ₑ ^ 2 :=
        setLIntegral_congr_fun (measurableSet_boxS μ l) fun ξ hξ => by rw [hA ξ hξ]
    _ ≤ ∫⁻ ξ, ‖𝓕 (fun x => u x * hn x) ξ‖ₑ ^ 2 := setLIntegral_le_lintegral _ _
    _ = ∫⁻ x, ‖u x * hn x‖ₑ ^ 2 := (lintegral_sq_eq_fourier3 hp1 hp2).symm
    _ ≤ ∫⁻ x, ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ‖hn x‖ₑ ^ 2 := by
        refine lintegral_mono fun x => ?_
        rw [eNorm_mul, mul_pow]
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (huM x) 2)
    _ = ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ∫⁻ x, ‖hn x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) * ∫⁻ η, ‖𝓕 hn η‖ₑ ^ 2 := by
        rw [lintegral_sq_eq_fourier3 hn1 hn2]
    _ ≤ ENNReal.ofReal (((∫ y, ‖L y‖) * M) ^ 2) *
          ∫⁻ ξ in boxS (4 * μ) (4 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (zero_le')
        rw [← lintegral_indicator (measurableSet_boxS _ _)]
        refine lintegral_mono fun η => ?_
        rw [hFn, eNorm_mul]
        set c : ℝ := phiB (inner ℝ (ev 0) η / (2 * μ)) * phiB (inner ℝ (ev 1) η / (2 * l))
        by_cases hη : η ∈ boxS (4 * μ) (4 * l)
        · rw [Set.indicator_of_mem hη]
          have hb : ‖(c : ℂ)‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (phiB_nonneg _) (phiB_nonneg _)), ← ENNReal.ofReal_one]
            have h11 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) η / (2 * μ)))
              (phiB_le_one (inner ℝ (ev 1) η / (2 * l))) (phiB_nonneg _) zero_le_one
            rw [one_mul] at h11
            exact ENNReal.ofReal_le_ofReal h11
          calc (‖(c : ℂ)‖ₑ * ‖𝓕 h η‖ₑ) ^ 2 ≤ (1 * ‖𝓕 h η‖ₑ) ^ 2 := by gcongr
            _ = ‖𝓕 h η‖ₑ ^ 2 := by rw [one_mul]
        · rw [Set.indicator_of_notMem hη]
          have hz : c = 0 := by
            simp only [boxS, Set.mem_ofPred_eq, not_and_or, not_le] at hη
            rcases hη with hη | hη
            · simp only [c]
              rw [phiB_div_eq_zero (t := inner ℝ (ev 0) η) (by positivity) (by linarith),
                zero_mul]
            · simp only [c]
              rw [phiB_div_eq_zero (t := inner ℝ (ev 1) η) (by positivity) (by linarith),
                mul_zero]
          rw [hz]; simp

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
