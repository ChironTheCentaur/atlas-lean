/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaSupport3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaLine3D
public import MathlibExt.Analysis.Scattering.QuantumStarkLinearPotentialScattering3D

/-!
# Case (II) of d4: middle plane frequencies (rung A2-3d-4d of Lemma lpchia)

Plan: `haberman-mag-stab-3d/a2/LPCHIA_D4.md`. Theorem A is **possibly new**; this file is one step
of Lemma lpchia (arXiv 1512.01580), not the theorem.

For `μ ≤ 8κ` and `κ ≤ 8l`, the plane-frequency piece `P_κ f = planeConv (lpK κ) f` against `h`
on the box `boxS μ l` costs `C μ/κ · sup_b ‖∂̄f‖²_{L²(plane b)} · ‖1_{boxS 20κ 34l} ĥ‖²`:
slab Bernstein (D1), Cauchy–Schwarz on lines, line Bernstein (B2) and ellipticity (E).
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D

open MeasureTheory Real FourierTransform
open MathlibExt.Analysis.Scattering.HabermanMixedNorm3D
open MathlibExt.Analysis.Scattering.HabermanSliceSobolev3D
open scoped ENNReal ContDiff SchwartzMap

theorem continuous_pl' : Continuous pl := by unfold pl; fun_prop

/-- symbol of `lpK κ` as a function on `R3`. -/
def symLp (κ : ℝ) (ζ : R3) : ℝ :=
  phiB (inner ℝ (ev 0) ζ / κ) * phiB (inner ℝ (ev 1) ζ / κ) -
    phiB (inner ℝ (ev 0) ζ / (κ / 2)) * phiB (inner ℝ (ev 1) ζ / (κ / 2))

theorem abs_symLp_le (κ : ℝ) (ζ : R3) : |symLp κ ζ| ≤ 2 := by
  unfold symLp
  have h1 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) ζ / κ)) (phiB_le_one (inner ℝ (ev 1) ζ / κ))
    (phiB_nonneg _) zero_le_one
  have h2 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) ζ / (κ / 2)))
    (phiB_le_one (inner ℝ (ev 1) ζ / (κ / 2))) (phiB_nonneg _) zero_le_one
  have h3 := mul_nonneg (phiB_nonneg (inner ℝ (ev 0) ζ / κ)) (phiB_nonneg (inner ℝ (ev 1) ζ / κ))
  have h4 := mul_nonneg (phiB_nonneg (inner ℝ (ev 0) ζ / (κ / 2)))
    (phiB_nonneg (inner ℝ (ev 1) ζ / (κ / 2)))
  rw [abs_le]; constructor <;> linarith

theorem symLp_support {κ : ℝ} (hκ : 0 < κ) {ζ : R3} (h : symLp κ ζ ≠ 0) :
    |inner ℝ (ev 0) ζ| < 2 * κ ∧ |inner ℝ (ev 1) ζ| < 2 * κ := by
  constructor
  · by_contra hc; rw [not_lt] at hc
    apply h; unfold symLp
    rw [phiB_div_eq_zero (t := inner ℝ (ev 0) ζ) hκ hc,
      phiB_div_eq_zero (t := inner ℝ (ev 0) ζ) (by positivity) (by linarith)]; ring
  · by_contra hc; rw [not_lt] at hc
    apply h; unfold symLp
    rw [phiB_div_eq_zero (t := inner ℝ (ev 1) ζ) hκ hc,
      phiB_div_eq_zero (t := inner ℝ (ev 1) ζ) (by positivity) (by linarith)]; ring

theorem memLp_kB : MemLp kB 2 := by
  rw [show kB = _ from isBump_kB.kerOf_eq]; exact isBump_kB.kerS.memLp _ _

theorem planeConv_lpK_eq {κ : ℝ} (hκ : 0 < κ) {f : R3 → ℂ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (x : R3) :
    planeConv (lpK κ) f x = planeConv (scaleK κ κ kB kB) f x -
      planeConv (scaleK (κ / 2) (κ / 2) kB kB) f x := by
  have hb : ∀ K : ℝ × ℝ → ℂ, Integrable K → Measurable K →
      Integrable fun y => K y * f (x - pl y) := fun K hK hKm =>
    hK.mul_bdd (c := M) (hf.comp (continuous_const.sub continuous_pl')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => hM _)
  unfold planeConv lpK
  simp only [Pi.sub_apply, sub_mul]
  exact integral_sub (hb _ (integrable_scaleK' hκ hκ integrable_kB integrable_kB)
      (measurable_scaleK measurable_kB measurable_kB))
    (hb _ (integrable_scaleK' (by positivity) (by positivity) integrable_kB integrable_kB)
      (measurable_scaleK measurable_kB measurable_kB))

theorem fourier_planeConv_lpK {κ : ℝ} (hκ : 0 < κ) {f : R3 → ℂ} (hf : Continuous f)
    (hf1 : Integrable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (ζ : R3) :
    𝓕 (planeConv (lpK κ) f) ζ = (symLp κ ζ : ℂ) * 𝓕 f ζ := by
  have e : planeConv (lpK κ) f = fun x => planeConv (scaleK κ κ kB kB) f x -
      planeConv (scaleK (κ / 2) (κ / 2) kB kB) f x := funext (planeConv_lpK_eq hκ hf hM)
  have hk2 : (0 : ℝ) < κ / 2 := by positivity
  rw [e, QuantumStarkLinearPotentialScattering3D.fourier_sub_eq
      (integrable_planeConv (integrable_scaleK' hκ hκ integrable_kB integrable_kB)
        (measurable_scaleK measurable_kB measurable_kB) hf1 hf.measurable)
      (integrable_planeConv (integrable_scaleK' hk2 hk2 integrable_kB integrable_kB)
        (measurable_scaleK measurable_kB measurable_kB) hf1 hf.measurable),
    fourier_planeConv_kB hκ hκ hf1 hf.measurable, fourier_planeConv_kB hk2 hk2 hf1 hf.measurable]
  unfold symLp; push_cast; ring

/-- `P_κ f` is reproduced by the plane cut-off at scale `2κ`. -/
theorem planeConv_two_lpK {κ : ℝ} (hκ : 0 < κ) {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) :
    planeConv (scaleK (2 * κ) (2 * κ) kB kB) (planeConv (lpK κ) f) = planeConv (lpK κ) f := by
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hk : (0 : ℝ) < 2 * κ := by positivity
  have hW : Integrable (scaleK (2 * κ) (2 * κ) kB kB) :=
    integrable_scaleK' hk hk integrable_kB integrable_kB
  have hGc : Continuous (planeConv (lpK κ) f) :=
    continuous_planeConv (integrable_lpK hκ) hf.continuous hMf
  have hGM := norm_planeConv_le (integrable_lpK hκ) hMf
  have hG1 : Integrable (planeConv (lpK κ) f) :=
    integrable_planeConv (integrable_lpK hκ) (measurable_lpK κ) hf1 hf.continuous.measurable
  refine QuantumStarkLinearPotentialScattering3D.eq_of_fourier_eq
    (continuous_planeConv hW hGc hGM) hGc
    (integrable_planeConv hW (measurable_scaleK measurable_kB measurable_kB) hG1 hGc.measurable)
    hG1 fun ζ => ?_
  rw [fourier_planeConv_kB hk hk hG1 hGc.measurable,
    fourier_planeConv_lpK hκ hf.continuous hf1 hMf]
  by_cases h0 : symLp κ ζ = 0
  · simp [h0]
  · obtain ⟨a, b⟩ := symLp_support hκ h0
    rw [phiB_div_eq_one hk a.le, phiB_div_eq_one hk b.le]; simp

/-- (B2)+(E): `P_κ f` on a line costs `κ · κ⁻²`. -/
theorem lintegral_line_lpK_le {κ : ℝ} (hκ : 0 < κ) {f : R3 → ℂ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) {M : ℝ≥0∞} (hM : ∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M)
    (a b : ℝ) :
    ∫⁻ s, ‖planeConv (lpK κ) f (lpt s a b)‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * κ) * (∫⁻ t, ‖kB t‖ₑ ^ 2) * (∫⁻ t, ‖kB t‖ₑ) ^ 2 *
        (ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M) := by
  have hGm : Measurable (planeConv (lpK κ) f) :=
    measurable_planeConv (measurable_lpK κ) hf.continuous.measurable
  rw [← planeConv_two_lpK hκ hf hfc]
  refine (lintegral_line_planeConv_scaleK_le (by positivity) (by positivity) integrable_kB
    memLp_kB measurable_kB measurable_kB hGm a b).trans ?_
  gcongr
  exact (sliceP_lpK_le hκ hf hfc b).trans (by gcongr; exact hM b)

theorem lintegral_kB_sq_ne_top : ∫⁻ t, ‖kB t‖ₑ ^ 2 ≠ ⊤ := by
  have := isBump_kB.lintegral_kerOf_ne_top (q := 2) one_le_two
  simpa [kB, ENNReal.rpow_two] using this

theorem continuous_symLp (κ : ℝ) : Continuous (symLp κ) := by
  have hφ : Continuous phiB := contDiff_phiB.continuous
  unfold symLp; fun_prop

/-- **Case (II) of d4**: middle plane frequencies `μ ≤ 8κ`, `κ ≤ 8l`. -/
theorem lintegral_box_midmul_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ l κ : ℝ}, 0 < μ → 0 < l → 0 < κ →
    μ ≤ 8 * κ → κ ≤ 8 * l → ∀ {f h : R3 → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ h → HasCompactSupport h → ∀ {M : ℝ≥0∞}, (∀ b, sliceP 2 (dbar3 f) (hgt b) ≤ M) →
    ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => planeConv (lpK κ) f x * h x) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * μ / κ) * M * ∫⁻ ξ in boxS (20 * κ) (34 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
  obtain ⟨C1, hC1, hD1⟩ := lintegral_slab_le
  set K2 := ∫⁻ t, ‖kB t‖ₑ ^ 2
  set K1 := ∫⁻ t, ‖kB t‖ₑ
  have hK2 : K2 ≠ ⊤ := lintegral_kB_sq_ne_top
  have hK1 : K1 ≠ ⊤ := integrable_kB.hasFiniteIntegral.ne
  set k2 := K2.toReal
  set k1 := K1.toReal
  have hk2e : K2 = ENNReal.ofReal k2 := (ENNReal.ofReal_toReal hK2).symm
  have hk1e : K1 = ENNReal.ofReal k1 := (ENNReal.ofReal_toReal hK1).symm
  have hk2 : 0 ≤ k2 := ENNReal.toReal_nonneg
  have hk1 : 0 ≤ k1 := ENNReal.toReal_nonneg
  refine ⟨C1 * 2 * k2 * k1 ^ 2 * (2 / π) ^ 2, by positivity, ?_⟩
  intro μ l κ hμ hl hκ hμκ hκl f h hf hfc hh hhc M hM
  set G := planeConv (lpK κ) f
  obtain ⟨Mf, hMf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨Mh, hMh⟩ := hh.continuous.bounded_above_of_compact_support hhc
  have hf1 : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfc
  have hh1 : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  have hGc : Continuous G := continuous_planeConv (integrable_lpK hκ) hf.continuous hMf
  have hGM : ∀ x, ‖G x‖ ≤ (∫ y, ‖lpK κ y‖) * Mf := norm_planeConv_le (integrable_lpK hκ) hMf
  have hG1 : Integrable G :=
    integrable_planeConv (integrable_lpK hκ) (measurable_lpK κ) hf1 hf.continuous.measurable
  have hGm : Measurable G := hGc.measurable
  have hFG : ∀ ζ, 𝓕 G ζ = (symLp κ ζ : ℂ) * 𝓕 f ζ :=
    fourier_planeConv_lpK hκ hf.continuous hf1 hMf
  have hFG1 : Integrable (𝓕 G) := by
    rw [show 𝓕 G = fun ζ => (symLp κ ζ : ℂ) * 𝓕 f ζ from funext hFG]
    refine (integrable_fourier_cc hf hfc).bdd_mul (c := 2)
      (Complex.continuous_ofReal.comp (continuous_symLp κ)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ => ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_symLp_le κ ζ
  set W := scaleK (10 * κ) (17 * l) kB kB
  have hW : Integrable W := integrable_scaleK' (by positivity) (by positivity) integrable_kB
    integrable_kB
  have hWm : Measurable W := measurable_scaleK measurable_kB measurable_kB
  set hn := planeConv W h
  have hn1 : Integrable hn := integrable_planeConv hW hWm hh1 hh.continuous.measurable
  have hnm : Measurable hn := measurable_planeConv hWm hh.continuous.measurable
  have hFn : ∀ η, 𝓕 hn η = ((phiB (inner ℝ (ev 0) η / (10 * κ)) *
      phiB (inner ℝ (ev 1) η / (17 * l)) : ℝ) : ℂ) * 𝓕 h η :=
    fourier_planeConv_kB (by positivity) (by positivity) hh1 hh.continuous.measurable
  have hnM : ∀ x, ‖hn x‖ ≤ (∫ y, ‖W y‖) * Mh := norm_planeConv_le hW hMh
  -- Step A: on the box only `hn` matters.
  have hA : ∀ ξ ∈ boxS μ l, 𝓕 (fun x => G x * h x) ξ = 𝓕 (fun x => G x * hn x) ξ := by
    intro ξ hξ
    rw [fourier_mul_eq_integral hGc hG1 hFG1 hh1, fourier_mul_eq_integral hGc hG1 hFG1 hn1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    by_cases h0 : symLp κ ζ = 0
    · show 𝓕 G ζ * 𝓕 h (ξ - ζ) = 𝓕 G ζ * 𝓕 hn (ξ - ζ)
      rw [hFG, h0]; simp
    · obtain ⟨hz0, hz1⟩ := symLp_support hκ h0
      have e0 : phiB (inner ℝ (ev 0) (ξ - ζ) / (10 * κ)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 0) ξ) (inner ℝ (ev 0) ζ)
        linarith [hξ.1]
      have e1 : phiB (inner ℝ (ev 1) (ξ - ζ) / (17 * l)) = 1 := by
        refine phiB_div_eq_one (by positivity) ?_
        rw [inner_sub_right]
        have := abs_sub (inner ℝ (ev 1) ξ) (inner ℝ (ev 1) ζ)
        linarith [hξ.2]
      show 𝓕 G ζ * 𝓕 h (ξ - ζ) = 𝓕 G ζ * 𝓕 hn (ξ - ζ)
      rw [hFn, e0, e1]; simp
  have hp1 : Integrable (fun x => G x * hn x) :=
    hn1.bdd_mul (c := (∫ y, ‖lpK κ y‖) * Mf) hGc.aestronglyMeasurable
      (Filter.Eventually.of_forall hGM)
  have hpm : Measurable (fun x => G x * hn x) := hGm.mul hnm
  set B := ENNReal.ofReal (2 * κ) * K2 * K1 ^ 2 * (ENNReal.ofReal ((2 / (π * κ)) ^ 2) * M)
  have hΨ : Measurable fun q : (ℝ × ℝ) × ℝ => lpt q.2 q.1.1 q.1.2 := by unfold lpt; fun_prop
  -- Cauchy–Schwarz on lines, then (B2)+(E).
  have hmix : mixL2L1Line (fun x => G x * hn x) ≤ B * ∫⁻ x, ‖hn x‖ₑ ^ 2 := by
    unfold mixL2L1Line
    calc ∫⁻ p : ℝ × ℝ, (∫⁻ s, ‖G (lpt s p.1 p.2) * hn (lpt s p.1 p.2)‖ₑ) ^ 2
        ≤ ∫⁻ p : ℝ × ℝ, (∫⁻ s, ‖G (lpt s p.1 p.2)‖ₑ ^ 2) *
            ∫⁻ s, ‖hn (lpt s p.1 p.2)‖ₑ ^ 2 := by
          refine lintegral_mono fun p => ?_
          simp_rw [eNorm_mul]
          exact sq_lintegral_mul_le
            (hGm.comp (continuous_lpt_line p.1 p.2).measurable).eNorm.aemeasurable
            (hnm.comp (continuous_lpt_line p.1 p.2).measurable).eNorm.aemeasurable
      _ ≤ ∫⁻ p : ℝ × ℝ, B * ∫⁻ s, ‖hn (lpt s p.1 p.2)‖ₑ ^ 2 := by
          refine lintegral_mono fun p => ?_
          gcongr
          exact lintegral_line_lpK_le hκ hf hfc hM p.1 p.2
      _ = B * ∫⁻ p : ℝ × ℝ, ∫⁻ s, ‖hn (lpt s p.1 p.2)‖ₑ ^ 2 := by
          refine lintegral_const_mul _ ?_
          exact ((hnm.comp hΨ).eNorm.pow_const 2).lintegral_prod_right'
      _ = B * ∫⁻ x, ‖hn x‖ₑ ^ 2 := by rw [lintegral_eq_lines (hnm.eNorm.pow_const 2)]
  -- Plancherel and the cut-off.
  have hn2 : MemLp hn 2 := memLp_two_of_bound hn1 hnM
  have hPl : ∫⁻ x, ‖hn x‖ₑ ^ 2 ≤ ∫⁻ ξ in boxS (20 * κ) (34 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
    rw [lintegral_sq_eq_fourier3 hn1 hn2, ← lintegral_indicator (measurableSet_boxS _ _)]
    refine lintegral_mono fun η => ?_
    rw [hFn, eNorm_mul]
    set c : ℝ := phiB (inner ℝ (ev 0) η / (10 * κ)) * phiB (inner ℝ (ev 1) η / (17 * l))
    by_cases hη : η ∈ boxS (20 * κ) (34 * l)
    · rw [Set.indicator_of_mem hη]
      have hb : ‖(c : ℂ)‖ₑ ≤ 1 := by
        rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (phiB_nonneg _) (phiB_nonneg _)), ← ENNReal.ofReal_one]
        have h11 := mul_le_mul (phiB_le_one (inner ℝ (ev 0) η / (10 * κ)))
          (phiB_le_one (inner ℝ (ev 1) η / (17 * l))) (phiB_nonneg _) zero_le_one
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
  have key : ENNReal.ofReal (C1 * μ) * (ENNReal.ofReal (2 * κ) * K2 * K1 ^ 2 *
      ENNReal.ofReal ((2 / (π * κ)) ^ 2)) =
        ENNReal.ofReal (C1 * 2 * k2 * k1 ^ 2 * (2 / π) ^ 2 * μ / κ) := by
    rw [hk2e, hk1e, ← ENNReal.ofReal_pow hk1, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => G x * h x) ξ‖ₑ ^ 2
      = ∫⁻ ξ in boxS μ l, ‖𝓕 (fun x => G x * hn x) ξ‖ₑ ^ 2 :=
        setLIntegral_congr_fun (measurableSet_boxS μ l) fun ξ hξ => by rw [hA ξ hξ]
    _ ≤ ∫⁻ ξ in {ξ : R3 | |inner ℝ (ev 0) ξ| ≤ μ}, ‖𝓕 (fun x => G x * hn x) ξ‖ₑ ^ 2 :=
        lintegral_mono_set fun ξ hξ => hξ.1
    _ ≤ ENNReal.ofReal (C1 * μ) * mixL2L1Line (fun x => G x * hn x) := hD1 hμ hp1 hpm
    _ ≤ ENNReal.ofReal (C1 * μ) * (B * ∫⁻ ξ in boxS (20 * κ) (34 * l), ‖𝓕 h ξ‖ₑ ^ 2) := by
        gcongr; exact hmix.trans (by gcongr)
    _ = ENNReal.ofReal (C1 * 2 * k2 * k1 ^ 2 * (2 / π) ^ 2 * μ / κ) * M *
          ∫⁻ ξ in boxS (20 * κ) (34 * l), ‖𝓕 h ξ‖ₑ ^ 2 := by
        rw [← key]; ring

end MathlibExt.Analysis.Scattering.UnboundedMagneticLpchiaWeight3D
