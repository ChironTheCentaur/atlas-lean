/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Phase3D
public import MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
public import MathlibExt.Analysis.Scattering.HabermanAvgQavgRot3D
public import MathlibExt.Analysis.Scattering.UnboundedMagneticPhaseDeriv3D

/-!
# The frame-dependent phase: linearity, measurability in the frame, and the frame average

Row q3 of Haberman's Theorem A. The phase of the q step is
`Φ_U = cauchyPhase (rotFrameZ U) (∑ j, rotFrameZ U j * G j)`, where the `G j` do not depend on
the frame `U`. Lemma h1 (`HabermanLemmaH1.lemma_h1`) is for a fixed `g`, so it is applied to each
`G j`; this file does the bookkeeping:

* `cauchyPhase_frameSum`: `cauchyPhase` is linear in `g` (continuous, bounded support);
* `continuous_cauchyPhase_rot`: `(U, x) ↦ cauchyPhase (rotFrameZ U) h x` is jointly continuous;
* `measurable_lintegral_pd_cauchyPhase`: the frame integral is measurable in `U`;
* `lintegral_pd_frameSum_le`: **the frame average**
  `∫_U ∫_{B̄₁} |∂ᵢ Φ_U|² ≤ 12 ∑ⱼ ∫ h1Bound(|ξ|) |𝓕 G j (ξ)|²`.
-/

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D

open MeasureTheory Filter Metric Set
open scoped ENNReal Topology FourierTransform
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonProp33Smooth3D
open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.UnboundedMagneticStability3D

/-- Linearity of the Cauchy phase over a frame sum. -/
theorem cauchyPhase_frameSum {ζ0 : Fin 3 → ℂ} (hu : IsUnitCR ζ0) (c : Fin 3 → ℂ)
    {G : Fin 3 → R3 → ℂ} (hG : ∀ j, Continuous (G j)) {ρ : ℝ}
    (hρ : ∀ j z, ρ < ‖z‖ → G j z = 0) (x : R3) :
    cauchyPhase ζ0 (fun y => ∑ j, c j * G j y) x = ∑ j, c j * cauchyPhase ζ0 (G j) x := by
  have hM : ∀ j, ∃ M, ∀ z, ‖G j z‖ ≤ M := fun j => bounded_of_radius (hG j) (hρ j)
  choose M hM using hM
  simp only [cauchyPhase_eq]
  have hi : ∀ j ∈ Finset.univ, Integrable
      (fun w : ℂ => c j * (w⁻¹ * G j (x - planeMap ζ0 w))) volume := fun j _ =>
    (integrable_kernel hu (hG j) (hρ j) (hM j) x).const_mul (c j)
  have e : (fun w : ℂ => w⁻¹ * ∑ j, c j * G j (x - planeMap ζ0 w)) =
      fun w => ∑ j, c j * (w⁻¹ * G j (x - planeMap ζ0 w)) := by
    funext w; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, integral_finsetSum _ hi, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]; ring

theorem reVec_rotFrameZ (U : Rot) : reVec (rotFrameZ U) = rotU U (bv 0) := by
  ext j; simp [reVec, rotFrameZ]

theorem imVec_rotFrameZ (U : Rot) : imVec (rotFrameZ U) = rotU U (bv 1) := by
  ext j; simp [imVec, rotFrameZ]

theorem continuous_planeMap_rot (w : ℂ) :
    Continuous fun U : Rot => planeMap (rotFrameZ U) w := by
  have e : (fun U : Rot => planeMap (rotFrameZ U) w) =
      fun U => w.re • rotU U (bv 0) + w.im • rotU U (bv 1) := by
    funext U; rw [planeMap_apply, reVec_rotFrameZ, imVec_rotFrameZ]
  rw [e]
  exact ((continuous_rotU_apply (bv 0)).const_smul (w.re : ℝ)).add
    ((continuous_rotU_apply (bv 1)).const_smul (w.im : ℝ))

/-- **Joint continuity of the frame Cauchy phase** in `(U, x)`. -/
theorem continuous_cauchyPhase_rot {h : R3 → ℂ} (hh : Continuous h) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → h z = 0) :
    Continuous fun p : Rot × R3 => cauchyPhase (rotFrameZ p.1) h p.2 := by
  obtain ⟨M, hM⟩ := bounded_of_radius hh hρ
  simp only [cauchyPhase_eq]
  refine continuous_iff_continuousAt.2 fun p0 => continuousAt_const.mul ?_
  set r := 2 * (‖p0.2‖ + 1) + 2 * ρ
  refine continuousAt_of_dominated (bound := fun w : ℂ =>
      M * (closedBall (0 : ℂ) r).indicator (fun w => ‖w‖⁻¹) w) ?_ ?_ (integrable_bound M r) ?_
  · exact Eventually.of_forall fun p => aestronglyMeasurable_kernel _ hh p.2
  · have hn : ∀ᶠ p : Rot × R3 in 𝓝 p0, ‖p.2‖ < ‖p0.2‖ + 1 :=
      (continuous_norm.comp continuous_snd).continuousAt.eventually_lt continuousAt_const
        (lt_add_one ‖p0.2‖)
    filter_upwards [hn] with p hp
    refine Eventually.of_forall fun w => ?_
    have := norm_kernel_le (isUnitCR_rotFrameZ p.1) (k := h) hρ hM (x := p.2) (r := r)
      (by simp only [r]; linarith) w
    simpa [smul_eq_mul] using this
  · refine Eventually.of_forall fun w => ?_
    refine (continuous_const.mul (hh.comp (continuous_snd.sub
      ((continuous_planeMap_rot w).comp continuous_fst)))).continuousAt

/-- A smooth `g` vanishing off `closedBall 0 ρ` has `pd j g` vanishing there too. -/
theorem pd_eq_zero_of_radius {g : R3 → ℂ} {ρ : ℝ} (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (j : Fin 3)
    (z : R3) (hz : ρ < ‖z‖) : pd j g z = 0 := by
  have hev : g =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
    have ho : IsOpen {y : R3 | ρ < ‖y‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [ho.mem_nhds hz] with y hy using hρ y hy
  simp [pd, hev.fderiv_eq]

theorem continuous_pd {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) (j : Fin 3) :
    Continuous (pd j g) :=
  (hg.continuous_fderiv (by simp)).clm_apply continuous_const

theorem hasCompactSupport_of_radius {g : R3 → ℂ} {ρ : ℝ} (hρ : ∀ z, ρ < ‖z‖ → g z = 0) :
    HasCompactSupport g :=
  HasCompactSupport.intro (isCompact_closedBall 0 ρ) fun z hz =>
    hρ z (by simpa [mem_closedBall_zero_iff, not_le] using hz)

/-- **Measurability in the frame** of `∫_{B̄₁} |∂ᵢ cauchyPhase_U g|²`. -/
theorem measurable_lintegral_pd_cauchyPhase {g : R3 → ℂ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) {ρ : ℝ}
    (hρ : ∀ z, ρ < ‖z‖ → g z = 0) (i : Fin 3) (R : ℝ) :
    Measurable fun U : Rot => ∫⁻ x in closedBall (0 : R3) R,
      ‖pd i (cauchyPhase (rotFrameZ U) g) x‖ₑ ^ 2 := by
  have e : ∀ U : Rot, pd i (cauchyPhase (rotFrameZ U) g) = cauchyPhase (rotFrameZ U) (pd i g) :=
    fun U => pd_cauchyPhase (isUnitCR_rotFrameZ U) hg (hasCompactSupport_of_radius hρ) i
  simp only [e]
  have hc := continuous_cauchyPhase_rot (continuous_pd hg i) (pd_eq_zero_of_radius hρ i)
  exact (hc.measurable.eNorm.pow_const 2).lintegral_prod_right'

/-- `|∑ⱼ cⱼ Xⱼ|² ≤ 12 ∑ⱼ |Xⱼ|²` when `|cⱼ| ≤ 2` (three terms). -/
theorem enorm_sq_frameSum_le (c X : Fin 3 → ℂ) (hc : ∀ j, ‖c j‖ ≤ 2) :
    ‖∑ j, c j * X j‖ₑ ^ 2 ≤ 12 * ∑ j, ‖X j‖ₑ ^ 2 := by
  have h1 : ‖∑ j, c j * X j‖ ≤ ∑ j, 2 * ‖X j‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc j) (norm_nonneg _))
  have hr : ‖∑ j, c j * X j‖ ^ 2 ≤ 12 * ∑ j, ‖X j‖ ^ 2 := by
    set n := ‖∑ j, c j * X j‖
    have hn : 0 ≤ n := norm_nonneg _
    simp only [Fin.sum_univ_three] at h1 ⊢
    have a0 := norm_nonneg (X 0); have a1 := norm_nonneg (X 1); have a2 := norm_nonneg (X 2)
    nlinarith [mul_self_le_mul_self hn h1, sq_nonneg (‖X 0‖ - ‖X 1‖),
      sq_nonneg (‖X 1‖ - ‖X 2‖), sq_nonneg (‖X 0‖ - ‖X 2‖)]
  have e1 : ‖∑ j, c j * X j‖ₑ ^ 2 = ENNReal.ofReal (‖∑ j, c j * X j‖ ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  have e2 : (12 : ℝ≥0∞) * ∑ j, ‖X j‖ₑ ^ 2 = ENNReal.ofReal (12 * ∑ j, ‖X j‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]
  rw [e1, e2]; exact ENNReal.ofReal_le_ofReal hr

theorem rotFrameZ_norm_le (U : Rot) (j : Fin 3) : ‖rotFrameZ U j‖ ≤ 2 := by
  have h : ∀ i : Fin 3, ‖(rotU U (bv i) j : ℂ)‖ ≤ 1 := fun i => by
    rw [Complex.norm_real]
    calc ‖rotU U (bv i) j‖ ≤ ‖rotU U (bv i)‖ := PiLp.norm_apply_le _ j
      _ = 1 := by rw [LinearIsometryEquiv.norm_map, norm_bv]
  calc ‖rotFrameZ U j‖ ≤ ‖(rotU U (bv 0) j : ℂ)‖ + ‖Complex.I * (rotU U (bv 1) j : ℂ)‖ :=
        norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_mul, Complex.norm_I, one_mul]; exact add_le_add (h 0) (h 1)
    _ = 2 := by norm_num

/-- The derivative of the frame phase is the frame sum of the derivatives of the `G j` phases. -/
theorem pd_cauchyPhase_frameSum {G : Fin 3 → R3 → ℂ} (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    {ρ : ℝ} (hρ : ∀ j z, ρ < ‖z‖ → G j z = 0) (U : Rot) (i : Fin 3) (x : R3) :
    pd i (cauchyPhase (rotFrameZ U) (fun y => ∑ j, rotFrameZ U j * G j y)) x =
      ∑ j, rotFrameZ U j * pd i (cauchyPhase (rotFrameZ U) (G j)) x := by
  have hu := isUnitCR_rotFrameZ U
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (fun y => ∑ j, rotFrameZ U j * G j y) :=
    ContDiff.sum fun j _ => contDiff_const.mul (hG j)
  have hsr : ∀ z : R3, ρ < ‖z‖ → (∑ j, rotFrameZ U j * G j z) = 0 := fun z hz => by
    simp [hρ _ z hz]
  rw [pd_cauchyPhase hu hsm (hasCompactSupport_of_radius hsr) i]
  have ep : pd i (fun y => ∑ j, rotFrameZ U j * G j y) =
      fun y => ∑ j, rotFrameZ U j * pd i (G j) y := by
    funext y
    rw [pd_sum (g := fun j y => rotFrameZ U j * G j y)
      (fun j => (contDiff_const.mul (hG j)).differentiable (by simp)) i y]
    exact Finset.sum_congr rfl fun j _ =>
      pd_const_mul' ((hG j).differentiable (by simp)) _ i y
  rw [ep, cauchyPhase_frameSum hu _ (fun j => continuous_pd (hG j) i)
    (fun j => pd_eq_zero_of_radius (hρ j) i) x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pd_cauchyPhase hu (hG j) (hasCompactSupport_of_radius (hρ j)) i]

/-- **The frame average of the phase derivative** (Lemma h1 applied to each `G j`):
`∫_U ∫_{B̄₁} |∂ᵢ Φ_U|² ≤ 12 ∑ⱼ ∫ h1Bound(|ξ|) |𝓕 G j (ξ)|²`, `Φ_U = Φ_U[∑ⱼ (U(e₁+ie₂))ⱼ G j]`. -/
theorem lintegral_pd_frameSum_le {G : Fin 3 → R3 → ℂ} (hG : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (G j))
    (hGs : ∀ j z, 1 < ‖z‖ → G j z = 0) (i : Fin 3) :
    ∫⁻ U, (∫⁻ x in closedBall (0 : R3) 1, ‖pd i (cauchyPhase (rotFrameZ U)
        (fun y => ∑ j, rotFrameZ U j * G j y)) x‖ₑ ^ 2) ∂rotRho ≤
      12 * ∑ j, ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 (G j) ξ‖ₑ ^ 2 := by
  have hm : ∀ j, Measurable fun U : Rot => ∫⁻ x in closedBall (0 : R3) 1,
      ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2 := fun j =>
    measurable_lintegral_pd_cauchyPhase (hG j) (hGs j) i 1
  have hx : ∀ (U : Rot) j, AEMeasurable (fun x =>
      ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) (volume.restrict (closedBall (0 : R3) 1)) :=
    fun U j => by
      have hc := (continuous_cauchyPhase_rot (continuous_pd (hG j) i)
        (pd_eq_zero_of_radius (hGs j) i)).comp (Continuous.prodMk_right U)
      rw [show (fun x => ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) =
          fun x => ‖cauchyPhase (rotFrameZ U) (pd i (G j)) x‖ₑ ^ 2 from by
        rw [pd_cauchyPhase (isUnitCR_rotFrameZ U) (hG j)
          (hasCompactSupport_of_radius (hGs j)) i]]
      exact (hc.measurable.eNorm.pow_const 2).aemeasurable
  calc ∫⁻ U, (∫⁻ x in closedBall (0 : R3) 1, ‖pd i (cauchyPhase (rotFrameZ U)
          (fun y => ∑ j, rotFrameZ U j * G j y)) x‖ₑ ^ 2) ∂rotRho
      ≤ ∫⁻ U, (12 * ∑ j, ∫⁻ x in closedBall (0 : R3) 1,
          ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) ∂rotRho := by
        refine lintegral_mono fun U => ?_
        rw [← lintegral_finsetSum' _ fun j _ => hx U j, ← lintegral_const_mul' _ _ (by simp)]
        refine lintegral_mono fun x => ?_
        rw [pd_cauchyPhase_frameSum hG hGs U i x]
        exact enorm_sq_frameSum_le _ _ fun j => rotFrameZ_norm_le U j
    _ = 12 * ∑ j, ∫⁻ U, (∫⁻ x in closedBall (0 : R3) 1,
          ‖pd i (cauchyPhase (rotFrameZ U) (G j)) x‖ₑ ^ 2) ∂rotRho := by
        rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ => hm j),
          lintegral_finsetSum _ fun j _ => hm j]
    _ ≤ 12 * ∑ j, ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * ‖𝓕 (G j) ξ‖ₑ ^ 2 := by
        gcongr with j
        exact lemma_h1 (hG j) (hasCompactSupport_of_radius (hGs j)) (hGs j) i

end MathlibExt.Analysis.Scattering.UnboundedMagneticQPhaseAvg3D
