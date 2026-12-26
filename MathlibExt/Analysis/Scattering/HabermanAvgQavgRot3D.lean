/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanAvgQavg3D
public import MathlibExt.Analysis.Scattering.HabermanRotationAverage3D

/-!
# MS4 Q3a: (qavg) at `p = 2` averaged over rotations, for `λ ≪ τ`

For a frame `F` and `ρ` the Haar probability on `O(3)`:
`ρ{U : habMod τ (F.map U) k ≤ ν} ≤ 8 (ν/|k|)²` for `0 < |k| ≤ τ/4`, `0 ≤ ν ≤ τ`
(`lintegral_rot_habMod_le`), and by Tonelli the low-modulation part of any `g` with
`λ/2 ≤ |2πξ| ≤ τ/4` on its support has mean square `≤ 32 (ν/λ)² ∫ |g|²` (`lintegral_rot_lowMod_le`):
Haberman's (qavg) at `p = 2` (H:l.444-485) without the `τ`-average.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace MathlibExt.Analysis.Scattering.HabermanAvgInterp3D

open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

theorem habMod_map (τ : ℝ) (F : HabFrame) (V : R3 ≃ₗᵢ[ℝ] R3) (k : R3) :
    habMod τ (F.map V) k = habMod τ F (V.symm k) := by
  have h1 : ∀ x, inner ℝ (V F.e1) x = inner ℝ F.e1 (V.symm x) := fun x => by
    rw [← V.inner_map_map F.e1 (V.symm x), V.apply_symm_apply]
  have h2 : k - τ • V F.e2 = V (V.symm k - τ • F.e2) := by
    rw [map_sub, map_smul, V.apply_symm_apply]
  simp only [habMod, HabFrame.map, perpSq, h1, h2, V.norm_map, V.symm_apply_apply]

theorem continuous_habMod (τ : ℝ) (F : HabFrame) : Continuous (habMod τ F) := by
  have hi : Continuous fun x : R3 => inner ℝ F.e1 x := continuous_const.inner continuous_id
  have hp : Continuous fun x : R3 => perpSq F.e1 (x - τ • F.e2) := by
    have hs : Continuous fun x : R3 => x - τ • F.e2 := continuous_id.sub continuous_const
    exact ((continuous_norm.comp hs).pow 2).sub
      (((continuous_const.inner continuous_id).comp hs).pow 2)
  exact hi.abs.max ((hp.sqrt.sub continuous_const).abs)

/-- **Rotation average of the low-modulation indicator** at a fixed frequency `k`. -/
theorem lintegral_rot_habMod_le (F : HabFrame) {τ ν : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν) (hντ : ν ≤ τ)
    {k : R3} (hk : 0 < ‖k‖) (hkτ : ‖k‖ ≤ τ / 4) :
    ∫⁻ U, {x : R3 | habMod τ F x ≤ ν}.indicator 1 ((rotU U).symm k) ∂rotRho ≤
      ENNReal.ofReal (8 * (ν / ‖k‖) ^ 2) := by
  have hS : MeasurableSet {x : R3 | habMod τ F x ≤ ν} :=
    measurableSet_le (continuous_habMod τ F).measurable measurable_const
  rw [lintegral_rot_apply _ (measurable_one.indicator hS) k, sphAvg, sph_univ]
  have hc : Measurable fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3) :=
    (continuous_subtype_val.const_smul ‖k‖).measurable
  have hpre : ∫⁻ ω, {x : R3 | habMod τ F x ≤ ν}.indicator 1 (‖k‖ • (ω : R3)) ∂sph =
      sph {ω : Metric.sphere (0 : R3) 1 | habMod τ F (‖k‖ • (ω : R3)) ≤ ν} := by
    have e : (fun ω : Metric.sphere (0 : R3) 1 => {x : R3 | habMod τ F x ≤ ν}.indicator
        (1 : R3 → ℝ≥0∞) (‖k‖ • (ω : R3))) =
          ((fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3)) ⁻¹'
            {x : R3 | habMod τ F x ≤ ν}).indicator (1 : Metric.sphere (0 : R3) 1 → ℝ≥0∞) := by
      funext ω
      exact (Set.indicator_comp_right (fun ω : Metric.sphere (0 : R3) 1 => ‖k‖ • (ω : R3))
        (g := (1 : R3 → ℝ≥0∞))).symm
    rw [e, lintegral_indicator_one (hc hS)]
    rfl
  rw [hpre]
  have hπ : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (ENNReal.ofReal (4 * Real.pi))⁻¹ *
        sph {ω : Metric.sphere (0 : R3) 1 | habMod τ F (‖k‖ • (ω : R3)) ≤ ν}
      ≤ (ENNReal.ofReal 12)⁻¹ * ENNReal.ofReal (96 * (ν / ‖k‖) ^ 2) := by
        gcongr
        · linarith
        · exact sph_habMod_le F hτ hk hkτ hν0 hντ
    _ = ENNReal.ofReal (8 * (ν / ‖k‖) ^ 2) := by
        rw [← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
        congr 1; ring

theorem continuous_rotU_inv_apply : Continuous fun p : Rot × R3 => rotU p.1⁻¹ p.2 := by
  have h : Continuous fun p : Rot × R3 => (p.1⁻¹ : Rot) :=
    (continuous_inv (G := Rot)).comp continuous_fst
  exact (continuous_subtype_val.comp h).clm_apply continuous_snd

/-- **(qavg) at `p = 2`, rotation-averaged** (`λ ≪ τ`): if `g` lives on `λ/2 ≤ |2πξ| ≤ τ/4`, the
low-modulation part `1_{habMod ≤ ν} g` in the rotated frame has mean square `≤ 32 (ν/λ)² ∫ |g|²`. -/
theorem lintegral_rot_lowMod_le (F : HabFrame) {τ ν lam : ℝ} (hτ : 0 < τ) (hν0 : 0 ≤ ν)
    (hντ : ν ≤ τ) (hlam : 0 < lam) {g : R3 → ℂ} (hg : Measurable g)
    (hsupp : ∀ ξ, g ξ ≠ 0 → lam / 2 ≤ ‖freq ξ‖ ∧ ‖freq ξ‖ ≤ τ / 4) :
    ∫⁻ U, ∫⁻ ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator
        (fun ξ => ‖g ξ‖ₑ ^ 2) ξ ∂volume ∂rotRho ≤
      ENNReal.ofReal (32 * (ν / lam) ^ 2) * ∫⁻ ξ, ‖g ξ‖ₑ ^ 2 := by
  set S : Set R3 := {x : R3 | habMod τ F x ≤ ν}
  have hS : MeasurableSet S := measurableSet_le (continuous_habMod τ F).measurable measurable_const
  set h : R3 → ℝ≥0∞ := fun ξ => ‖g ξ‖ₑ ^ 2
  have hh : Measurable h := hg.eNorm.pow_const 2
  have hpt : ∀ (U : Rot) ξ, {ξ | habMod τ (F.map (rotU U)) (freq ξ) ≤ ν}.indicator h ξ =
      S.indicator 1 ((rotU U).symm (freq ξ)) * h ξ := by
    intro U ξ
    by_cases hx : habMod τ F ((rotU U).symm (freq ξ)) ≤ ν
    · rw [indicator_of_mem (by simpa [habMod_map] using hx), indicator_of_mem (by exact hx),
        Pi.one_apply, one_mul]
    · rw [indicator_of_notMem (by simpa [habMod_map] using hx), indicator_of_notMem (by exact hx),
        zero_mul]
  simp_rw [hpt]
  have hfm : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
      S.indicator 1 ((rotU U).symm (freq ξ)) * h ξ) := by
    have hc : Continuous fun p : Rot × R3 => (rotU p.1).symm (freq p.2) :=
      continuous_rotU_inv_apply.comp (continuous_fst.prodMk
        (continuous_snd.const_smul (2 * Real.pi)))
    exact ((measurable_one.indicator hS).comp hc.measurable).mul (hh.comp measurable_snd)
  rw [lintegral_lintegral_swap hfm.aemeasurable, ← lintegral_const_mul _ hh]
  refine lintegral_mono fun ξ => ?_
  have hmU : Measurable fun U : Rot => S.indicator (1 : R3 → ℝ≥0∞) ((rotU U).symm (freq ξ)) :=
    (measurable_one.indicator hS).comp
      (continuous_rotU_inv_apply.comp (continuous_id.prodMk continuous_const)).measurable
  rw [lintegral_mul_const _ hmU]
  by_cases hg0 : g ξ = 0
  · simp [h, hg0]
  obtain ⟨hl, hu⟩ := hsupp ξ hg0
  have hk : 0 < ‖freq ξ‖ := by linarith
  refine mul_le_mul' ((lintegral_rot_habMod_le F hτ hν0 hντ hk hu).trans
    (ENNReal.ofReal_le_ofReal ?_)) le_rfl
  have h1 : ν / ‖freq ξ‖ ≤ 2 * (ν / lam) := by
    rw [div_le_iff₀ hk]
    calc ν = 2 * (ν / lam) * (lam / 2) := by field_simp
      _ ≤ 2 * (ν / lam) * ‖freq ξ‖ := mul_le_mul_of_nonneg_left hl (by positivity)
  have h0 : 0 ≤ ν / ‖freq ξ‖ := by positivity
  nlinarith [pow_le_pow_left₀ h0 h1 2]

/-- `√(perpSq e v) = ‖v − ⟨e,v⟩ e‖` for a unit `e`. -/
theorem sqrt_perpSq_eq {e : R3} (he : ‖e‖ = 1) (v : R3) :
    √(perpSq e v) = ‖v - inner ℝ e v • e‖ := by
  have h : ‖v - inner ℝ e v • e‖ ^ 2 = perpSq e v := by
    rw [perpSq, norm_sub_sq_real, inner_smul_right, norm_smul, he, Real.norm_eq_abs,
      real_inner_comm]
    simp only [mul_one, sq_abs]
    ring
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- **The modulation is 1-Lipschitz**: `|habMod τ F k − habMod τ F k'| ≤ ‖k − k'‖`. -/
theorem abs_habMod_sub_le (τ : ℝ) (F : HabFrame) (k k' : R3) :
    |habMod τ F k - habMod τ F k'| ≤ ‖k - k'‖ := by
  have hP : ∀ v w : R3, ‖(v - inner ℝ F.e1 v • F.e1) - (w - inner ℝ F.e1 w • F.e1)‖ ≤ ‖v - w‖ := by
    intro v w
    have e : (v - inner ℝ F.e1 v • F.e1) - (w - inner ℝ F.e1 w • F.e1) =
        (v - w) - inner ℝ F.e1 (v - w) • F.e1 := by
      rw [inner_sub_right, sub_smul]; abel
    rw [e, ← sqrt_perpSq_eq F.norm_e1, perpSq]
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    nlinarith [sq_nonneg (inner ℝ F.e1 (v - w))]
  have h1 : abs (|inner ℝ F.e1 k| - |inner ℝ F.e1 k'|) ≤ ‖k - k'‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [← inner_sub_right]
    exact (abs_real_inner_le_norm _ _).trans (by rw [F.norm_e1, one_mul])
  have h2 : abs (|√(perpSq F.e1 (k - τ • F.e2)) - τ| - |√(perpSq F.e1 (k' - τ • F.e2)) - τ|) ≤
      ‖k - k'‖ := by
    refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
    rw [sub_sub_sub_cancel_right, sqrt_perpSq_eq F.norm_e1, sqrt_perpSq_eq F.norm_e1]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    refine (hP _ _).trans (le_of_eq ?_)
    congr 1; abel
  exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le h1 h2)

end MathlibExt.Analysis.Scattering.HabermanAvgInterp3D
