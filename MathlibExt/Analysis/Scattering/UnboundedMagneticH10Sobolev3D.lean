/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D
public import Mathlib.Analysis.FunctionalSpaces.SobolevInequality

/-!
# Sobolev and Poincaré on `H¹₀(B)` without density (Theorem A example, kill test)

For `w ∈ L²(ℝ³)` with weak gradient `G ∈ L²` (tested on `IsTest`) and `w = 0` a.e. off `B`:

* `eLpNorm_six_le_weak`: `‖w‖_{L⁶} ≤ K Σⱼ ‖Gⱼ‖_{L²}` (Gagliardo–Nirenberg–Sobolev, `K` universal);
* `eLpNorm_two_le_weak`: `‖w‖_{L²} ≤ K' Σⱼ ‖Gⱼ‖_{L²}` (Poincaré).

Route: mollify (`moll`, smooth with compact support, `∂ⱼ(φ⋆w) = φ⋆Gⱼ`), apply Mathlib's GNS to the
mollifications, then pass to the limit along an a.e. convergent subsequence (Fatou). No density of
tests in `H¹₀(B)` (dilation) is needed.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D

open MeasureTheory Metric Filter Topology Module
open scoped ENNReal NNReal Convolution
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticSmoothTests3D

/-- `‖L‖ ≤ Σⱼ ‖L eⱼ‖` for `L : ℝ³ →L[ℝ] ℂ`. -/
theorem norm_clm_le_sum (L : E3 →L[ℝ] ℂ) : ‖L‖ ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ := by
  refine L.opNorm_le_bound (Finset.sum_nonneg fun j _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ j, v j • EuclideanSpace.single j (1 : ℝ) := by
    ext i; simp [Pi.single_apply]
  calc ‖L v‖ = ‖∑ j, v j • L (EuclideanSpace.single j 1)‖ := by
        conv_lhs => rw [hv]
        simp [map_sum, map_smul]
    _ ≤ ∑ j, ‖v j • L (EuclideanSpace.single j 1)‖ := norm_sum_le _ _
    _ ≤ ∑ j, ‖L (EuclideanSpace.single j 1)‖ * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul, mul_comm]
        exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v j) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_mul]

/-- **GNS on `ℝ³`, `p = 2`**: `‖u‖₆ ≤ K Σⱼ ‖∂ⱼu‖₂` for `C¹` compactly supported `u`. -/
theorem exists_gns_six : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ u : E3 → ℂ, ContDiff ℝ 1 u → HasCompactSupport u →
    eLpNorm u 6 volume ≤ K * ∑ j, eLpNorm (pd j u) 2 volume := by
  refine ⟨SNormLESNormFDerivOfEqConst ℂ (volume : Measure E3) 2, ENNReal.coe_ne_top, fun u hu hc => ?_⟩
  have hfr : finrank ℝ E3 = 3 := finrank_euclideanSpace_fin
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (μ := (volume : Measure E3)) (F := ℂ) hu hc (p := 2) (p' := 6)
    (by norm_num) (by rw [hfr]; norm_num) (by rw [hfr]; norm_num)
  have h6 : ((6 : ℝ≥0) : ℝ≥0∞) = 6 := rfl
  have h2 : ((2 : ℝ≥0) : ℝ≥0∞) = 2 := rfl
  rw [h6, h2] at h
  refine h.trans (mul_le_mul' le_rfl ?_)
  have hpc : ∀ j, Continuous (pd j u) := fun j =>
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  calc eLpNorm (fderiv ℝ u) 2 volume
      ≤ eLpNorm (∑ j, fun x => ‖pd j u x‖) 2 volume := by
        refine eLpNorm_mono (hu.continuous_fderiv one_ne_zero).aestronglyMeasurable fun x => ?_
        rw [Finset.sum_apply, Real.norm_of_nonneg (Finset.sum_nonneg fun j _ => norm_nonneg _)]
        exact norm_clm_le_sum _
    _ ≤ ∑ j, eLpNorm (fun x => ‖pd j u x‖) 2 volume := eLpNorm_sum_le (by norm_num)
    _ = ∑ j, eLpNorm (pd j u) 2 volume :=
        Finset.sum_congr rfl fun j _ => eLpNorm_norm _ (hpc j).aestronglyMeasurable

/-- A bump of outer radius below `r`. -/
def smallBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : E3) :=
  ⟨min r 1 / 4, min r 1 / 2, by positivity, by
    have : 0 < min r 1 := lt_min hr one_pos
    linarith⟩

theorem smallBump_rOut_lt (r : ℝ) (hr : 0 < r) : (smallBump r hr).rOut < r := by
  change min r 1 / 2 < r
  have := min_le_left r 1
  have : 0 < min r 1 := lt_min hr one_pos
  linarith

theorem smallBump_rOut_le (r : ℝ) (hr : 0 < r) : (smallBump r hr).rOut ≤ 1 := by
  change min r 1 / 2 ≤ 1
  have := min_le_right r 1
  linarith

/-- The mollifications of `w` by bumps of outer radius `≤ 1` are `C¹`, supported in
`closedBall 0 2`, with `∂ⱼ = φ ⋆ Gⱼ`. -/
theorem moll_props {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ} (hw : MemLp w 2 volume)
    (hweak : ∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x)
    (h0 : ∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) (φ : ContDiffBump (0 : E3))
    (hφ : φ.rOut ≤ 1) :
    ContDiff ℝ 1 (moll φ w) ∧ HasCompactSupport (moll φ w) ∧
      ∀ j, pd j (moll φ w) = moll φ (G j) := by
  have hloc : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have h0' : ∀ᵐ x ∂volume, x ∉ closedBall (0 : E3) 1 → w x = 0 :=
    h0.mono fun x hx hx' => hx fun hb => hx' (ball_subset_closedBall hb)
  refine ⟨φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hloc,
    HasCompactSupport.intro (isCompact_closedBall (0 : E3) 2) fun x hx => ?_,
    fun j => funext fun x => pd_moll_eq φ hloc hweak j x⟩
  rw [mem_closedBall_zero_iff, not_le] at hx
  exact moll_eq_zero_of_ae φ h0' (by linarith)

/-- **Sobolev on `H¹₀(B)`**: `‖w‖₆ ≤ K Σⱼ ‖Gⱼ‖₂`, `K` universal. -/
theorem exists_eLpNorm_six_le_weak : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ},
    MemLp w 2 volume → (∀ j, MemLp (G j) 2 volume) →
    (∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x) →
    (∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) →
    eLpNorm w 6 volume ≤ K * ∑ j, eLpNorm (G j) 2 volume := by
  obtain ⟨K, hK, hgns⟩ := exists_gns_six
  refine ⟨K, hK, fun {w G} hw hG hweak h0 => ?_⟩
  -- a sequence of bumps with `‖φₙ ⋆ w − w‖₂ ≤ 1/(n+1)`
  have hex : ∀ n : ℕ, ∃ r > 0, ∀ φ : ContDiffBump (0 : E3), φ.rOut < r →
      eLpNorm (moll φ w - w) 2 volume ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n =>
    exists_eLpNorm_moll_sub_le (by norm_num) (by norm_num) hw (by simp)
  choose r hr hrw using hex
  set φ : ℕ → ContDiffBump (0 : E3) := fun n => smallBump (r n) (hr n)
  set f : ℕ → E3 → ℂ := fun n => moll (φ n) w
  have hinv : Tendsto (fun n : ℕ => ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) := by
    have := ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    simpa [Function.comp_def, Nat.cast_add] using this
  have hlim : Tendsto (fun n => eLpNorm (f n - w) 2 volume) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hinv (fun n => zero_le)
      fun n => hrw n (φ n) (smallBump_rOut_lt _ _)
  obtain ⟨ns, -, hae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) hlim).exists_seq_tendsto_ae
  have hloc : LocallyIntegrable w volume := hw.locallyIntegrable (by norm_num)
  have hbd : ∀ n, eLpNorm (f n) 6 volume ≤ K * ∑ j, eLpNorm (G j) 2 volume := fun n => by
    obtain ⟨hc, hs, hpd⟩ := moll_props hw hweak h0 (φ n) (smallBump_rOut_le _ _)
    refine (hgns _ hc hs).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun j _ => ?_))
    rw [hpd j]
    exact eLpNorm_moll_le _ (by norm_num) (by norm_num) (hG j).aestronglyMeasurable
  calc eLpNorm w 6 volume ≤ atTop.liminf fun k => eLpNorm (f (ns k)) 6 volume :=
        Lp.eLpNorm_lim_le_liminf_eLpNorm
          (fun k => (continuous_moll (φ (ns k)) hloc).aestronglyMeasurable) w
          hw.aestronglyMeasurable hae
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall fun k => hbd _)

/-- **Poincaré on `H¹₀(B)`**: `‖w‖₂ ≤ K' Σⱼ ‖Gⱼ‖₂`, `K'` universal. -/
theorem exists_eLpNorm_two_le_weak : ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ {w : E3 → ℂ} {G : Fin 3 → E3 → ℂ},
    MemLp w 2 volume → (∀ j, MemLp (G j) 2 volume) →
    (∀ θ, IsTest θ → ∀ j, ∫ x, w x * pd j θ x = -∫ x, G j x * θ x) →
    (∀ᵐ x ∂volume, x ∉ ball (0 : E3) 1 → w x = 0) →
    eLpNorm w 2 volume ≤ K * ∑ j, eLpNorm (G j) 2 volume := by
  obtain ⟨K, hK, h6⟩ := exists_eLpNorm_six_le_weak
  set V := volume (ball (0 : E3) 1)
  have hV : V ≠ ⊤ := measure_ball_lt_top.ne
  refine ⟨V ^ ((1 : ℝ) / 2 - 1 / 6) * K, ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg
    (by norm_num) hV) hK, fun {w G} hw hG hweak h0 => ?_⟩
  set B := ball (0 : E3) 1
  have hind : w =ᵐ[volume] B.indicator w := by
    filter_upwards [h0] with x hx
    by_cases hxB : x ∈ B
    · rw [Set.indicator_of_mem hxB]
    · rw [Set.indicator_of_notMem hxB, hx hxB]
  have hres : eLpNorm w 2 volume = eLpNorm w 2 (volume.restrict B) := by
    rw [eLpNorm_congr_ae hind, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
  have hH := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict B) (p := 2) (q := 6)
    (by norm_num) (f := w) hw.aestronglyMeasurable.restrict
  rw [Measure.restrict_apply_univ] at hH
  have he : (1 / (2 : ℝ≥0∞).toReal - 1 / (6 : ℝ≥0∞).toReal) = ((1 : ℝ) / 2 - 1 / 6) := by norm_num
  rw [he] at hH
  rw [hres]
  refine hH.trans ?_
  rw [mul_comm, mul_assoc]
  exact mul_le_mul' le_rfl ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans (h6 hw hG hweak h0))

end MathlibExt.Analysis.Scattering.UnboundedMagneticH10Sobolev3D
