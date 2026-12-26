/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanLemmaH1Ball3D

/-!
# Piece (d2): Lemma h1 for a frame-dependent datum

`HabermanLemmaH1.lemma_h1_ball` is for one `g`. Its proof is pointwise in the frequency, so it holds
for a family `g U` depending on the frame, as long as one measurable `W` dominates every `|𝓕 (g U)|`:

`∫_{O(3)} ∫_{|x| ≤ R} |∂ⱼ Φ_U (g U)|² dx dρ(U) ≤ ∫ h1Bound(R |ξ|) W(ξ)² dξ`   (`lemma_h1_ball_dep`).

No measurability in `U` of the left side is needed (only `lintegral_mono` is used on it).
-/

@[expose] public noncomputable section

open MeasureTheory Set Real Complex FourierTransform
open scoped ENNReal ContDiff

namespace MathlibExt.Analysis.Scattering.UnboundedMagneticDH1Dep3D

open MathlibExt.Analysis.Scattering.HabermanLemmaH1
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonPhase3D
open MathlibExt.Analysis.Scattering.BoundedMagneticCalderonStatement3D
open MathlibExt.Analysis.Scattering.HabermanAveragedBourgain3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticFrameAvg3D
open MathlibExt.Analysis.Scattering.UnboundedMagneticEskinRalston3D
open MathlibExt.Analysis.Scattering.HabermanDyadicSlob3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `lintegral_rot_phiK_le` for a frame-dependent `g U`, dominated by `2π |ξ| W(ξ)`. -/
theorem lintegral_rot_phiK_le_dep {g : Rot → R3 → ℂ} (hg : ∀ U, Continuous (g U))
    (hgi : ∀ U, Integrable (g U)) (hM : ∀ U, ∃ M, ∀ x, ‖g U x‖ ≤ M) {W : R3 → ℝ≥0∞}
    (hW : Measurable W) (hgf : ∀ U ξ, ‖𝓕 (g U) ξ‖ₑ ≤ ENNReal.ofReal (2 * π * ‖ξ‖) * W ξ) :
    ∫⁻ U, (∫⁻ x, ‖phiK (rotFrameZ U) (g U) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (4 * π ^ 2 * h1Bound ‖ξ‖) * W ξ ^ 2 := by
  have hsq : ∀ U, (∫⁻ x, ‖phiK (rotFrameZ U) (g U) x‖ₑ ^ 2) =
      ∫⁻ ξ, ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ₑ ^ 2 * ‖𝓕 (g U) ξ‖ₑ ^ 2 := fun U => by
    obtain ⟨M, hMU⟩ := hM U
    exact lintegral_phiK_sq (hg U) (hgi U) hMU
  simp_rw [hsq]
  have hpt : ∀ (U : Rot) (ξ : R3), ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ₑ ^ 2 * ‖𝓕 (g U) ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) *
        (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2) := by
    intro U ξ
    have h := hgf U ξ
    have h2 : ‖𝓕 (g U) ξ‖ₑ ^ 2 ≤ (ENNReal.ofReal (2 * π * ‖ξ‖) * W ξ) ^ 2 := by gcongr
    calc ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ₑ ^ 2 * ‖𝓕 (g U) ξ‖ₑ ^ 2
        ≤ ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ₑ ^ 2 * (ENNReal.ofReal (2 * π * ‖ξ‖) * W ξ) ^ 2 := by
          gcongr
      _ = _ := by
          rw [enorm_sq_eq, mul_pow, ← ENNReal.ofReal_pow (by positivity), ← mul_assoc,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
  have hmeas : Measurable (Function.uncurry fun (U : Rot) (ξ : R3) =>
      ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) *
        (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2)) := by
    have hc1 : Continuous fun p : Rot × R3 =>
        ‖p.2‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ p.1) p.2)‖ ^ 2 :=
      ((continuous_norm.comp continuous_snd).pow 2).mul
        ((continuous_fourier_kapC.comp continuous_projC_rotFrameZ).norm.pow 2)
    exact hc1.measurable.ennreal_ofReal.mul
      (((hW.comp measurable_snd).pow_const 2).const_mul _)
  calc ∫⁻ U, (∫⁻ ξ, ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ₑ ^ 2 * ‖𝓕 (g U) ξ‖ₑ ^ 2) ∂rotRho
      ≤ ∫⁻ U, (∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) *
          (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2)) ∂rotRho :=
        lintegral_mono fun U => lintegral_mono fun ξ => hpt U ξ
    _ = ∫⁻ ξ, (∫⁻ U, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) *
          (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2) ∂rotRho) :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ = ∫⁻ ξ, (∫⁻ U, ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 kapC (projC (rotFrameZ U) ξ)‖ ^ 2) ∂rotRho) *
          (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2) := by
        refine lintegral_congr fun ξ => ?_
        refine lintegral_mul_const _ ?_
        exact (continuous_const.mul ((continuous_fourier_kapC.comp
          (continuous_projC_rotFrameZ.comp (continuous_id.prodMk continuous_const))).norm.pow 2)
          ).measurable.ennreal_ofReal
    _ ≤ ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * (ENNReal.ofReal (4 * π ^ 2) * W ξ ^ 2) :=
        lintegral_mono fun ξ => by gcongr; exact lintegral_rot_symbol_le ξ
    _ = ∫⁻ ξ, ENNReal.ofReal (4 * π ^ 2 * h1Bound ‖ξ‖) * W ξ ^ 2 := by
        refine lintegral_congr fun ξ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul' (by positivity), mul_comm (h1Bound ‖ξ‖)]

/-- **Lemma h1, frame-dependent datum, unit ball.** -/
theorem lemma_h1_dep {g : Rot → R3 → ℂ} (hg : ∀ U, ContDiff ℝ ∞ (g U))
    (hgc : ∀ U, HasCompactSupport (g U)) (hgs : ∀ U y, 1 < ‖y‖ → g U y = 0) (j : Fin 3)
    {W : R3 → ℝ≥0∞} (hW : Measurable W) (hgW : ∀ U ξ, ‖𝓕 (g U) ξ‖ₑ ≤ W ξ) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * W ξ ^ 2 := by
  have hpc : ∀ U, Continuous (pd j (g U)) := fun U =>
    ((hg U).continuous_fderiv (by simp)).clm_apply continuous_const
  have hpcs : ∀ U, HasCompactSupport (pd j (g U)) := fun U =>
    ((hgc U).fderiv (𝕜 := ℝ)).comp_left
      (g := fun L : R3 →L[ℝ] ℂ => L (EuclideanSpace.single j 1)) (by simp)
  have hpi : ∀ U, Integrable (pd j (g U)) := fun U =>
    (hpc U).integrable_of_hasCompactSupport (hpcs U)
  have hM : ∀ U, ∃ M, ∀ x, ‖pd j (g U) x‖ ≤ M := fun U =>
    (hpc U).bounded_above_of_compact_support (hpcs U)
  set c : ℝ≥0∞ := ENNReal.ofReal (((2 * π)⁻¹) ^ 2) with hc
  have hpt : ∀ U : Rot, (∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ≤
        c * ∫⁻ x, ‖phiK (rotFrameZ U) (pd j (g U)) x‖ₑ ^ 2 := by
    intro U
    have hζ := isUnitCR_rotFrameZ U
    rw [pd_cauchyPhase hζ (hg U) (hgc U) j, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_closedBall fun x hx => le_of_eq ?_).trans
      (setLIntegral_le_lintegral _ _)
    rw [cauchyPhase_eq_phiK hζ (fun y hy => pd_eq_zero_of_vanish (hgs U) j hy)
      (by simpa using hx), eNorm_mul, mul_pow]
    congr 1
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
  have hgf : ∀ U ξ, ‖𝓕 (pd j (g U)) ξ‖ₑ ≤ ENNReal.ofReal (2 * π * ‖ξ‖) * W ξ := by
    intro U ξ
    calc ‖𝓕 (pd j (g U)) ξ‖ₑ = ENNReal.ofReal ‖𝓕 (pd j (g U)) ξ‖ := (ofReal_norm _).symm
      _ ≤ ENNReal.ofReal (2 * π * ‖ξ‖ * ‖𝓕 (g U) ξ‖) :=
          ENNReal.ofReal_le_ofReal (norm_fourier_pd_le (hg U) (hgc U) j ξ)
      _ = ENNReal.ofReal (2 * π * ‖ξ‖) * ‖𝓕 (g U) ξ‖ₑ := by
          rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
      _ ≤ _ := by gcongr; exact hgW U ξ
  calc ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho
      ≤ ∫⁻ U, c * (∫⁻ x, ‖phiK (rotFrameZ U) (pd j (g U)) x‖ₑ ^ 2) ∂rotRho := lintegral_mono hpt
    _ = c * ∫⁻ U, (∫⁻ x, ‖phiK (rotFrameZ U) (pd j (g U)) x‖ₑ ^ 2) ∂rotRho :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ c * ∫⁻ ξ, ENNReal.ofReal (4 * π ^ 2 * h1Bound ‖ξ‖) * W ξ ^ 2 := by
        gcongr
        exact lintegral_rot_phiK_le_dep hpc hpi hM hW hgf
    _ = ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * W ξ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun ξ => ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        have hp : π ≠ 0 := Real.pi_ne_zero
        field_simp
        ring

/-- **d2: Lemma h1 on the ball of radius `R ≥ 1`, frame-dependent datum.** -/
theorem lemma_h1_ball_dep {g : Rot → R3 → ℂ} (hg : ∀ U, ContDiff ℝ ∞ (g U))
    (hgc : ∀ U, HasCompactSupport (g U)) (hgs : ∀ U y, 1 < ‖y‖ → g U y = 0) (j : Fin 3)
    {W : R3 → ℝ≥0∞} (hW : Measurable W) (hgW : ∀ U ξ, ‖𝓕 (g U) ξ‖ₑ ≤ W ξ) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * W ξ ^ 2 := by
  have hR0 : 0 < R := by linarith
  set gR : Rot → R3 → ℂ := fun U z => g U (R • z)
  have hgR : ∀ U, ContDiff ℝ ∞ (gR U) := fun U => (hg U).comp (contDiff_const_smul R)
  have hgRc : ∀ U, HasCompactSupport (gR U) := fun U => (hgc U).comp_smul hR0.ne'
  have hgRs : ∀ U y, 1 < ‖y‖ → gR U y = 0 := fun U y hy => by
    apply hgs
    rw [norm_smul, Real.norm_of_nonneg hR0.le]
    nlinarith
  set c : ℝ≥0∞ := ENNReal.ofReal (R ^ 3)⁻¹
  have hc0 : c ≠ 0 := by simp [c]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hRi : 0 < R⁻¹ := inv_pos.2 hR0
  set WR : R3 → ℝ≥0∞ := fun ξ => c * W (R⁻¹ • ξ)
  have hWR : Measurable WR := (hW.comp (measurable_const_smul R⁻¹)).const_mul c
  have hgRW : ∀ U ξ, ‖𝓕 (gR U) ξ‖ₑ ≤ WR ξ := by
    intro U ξ
    simp only [gR, WR]
    rw [fourier_dil hR0, eNorm_smul]
    have : ‖((R ^ 3)⁻¹ : ℝ)‖ₑ = c := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [this]; gcongr; exact hgW U _
  have h1 := lemma_h1_dep hgR hgRc hgRs j hWR hgRW
  have hL : ∀ U : Rot, ∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) (gR U)) x‖ₑ ^ 2 =
      c * ∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2 := by
    intro U
    set F : R3 → ℝ≥0∞ := (Metric.closedBall (0 : R3) R).indicator
      (fun x => ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2)
    have hB : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : R3) r) :=
      fun r => Metric.isClosed_closedBall.measurableSet
    rw [← lintegral_indicator (hB 1), ← lintegral_indicator (hB R)]
    rw [← lintegral_comp_smul_pos hR0 F]
    refine lintegral_congr fun x => ?_
    simp only [F]
    have hmem : x ∈ Metric.closedBall (0 : R3) 1 ↔ R • x ∈ Metric.closedBall (0 : R3) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR0.le]
      constructor
      · intro h; nlinarith
      · intro h; nlinarith
    by_cases hx : x ∈ Metric.closedBall (0 : R3) 1
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx),
        pd_cauchyPhase_dil (isUnitCR_rotFrameZ U) (hg U) (hgc U) hR0]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.2 h))]
  have hRt : ∫⁻ ξ, ENNReal.ofReal (h1Bound ‖ξ‖) * WR ξ ^ 2 =
      c * ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * W ξ ^ 2 := by
    set f : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal (h1Bound (R * ‖η‖)) * W η ^ 2
    have hsub := lintegral_comp_smul_pos hRi f
    have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound ‖ξ‖) * WR ξ ^ 2 = c ^ 2 * f (R⁻¹ • ξ) := by
      intro ξ
      have hn : R * ‖R⁻¹ • ξ‖ = ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hRi.le, ← mul_assoc, mul_inv_cancel₀ hR0.ne', one_mul]
      simp only [f, WR, hn, mul_pow]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (by simp [hct]), hsub]
    have hcc : c ^ 2 * ENNReal.ofReal ((R⁻¹) ^ 3)⁻¹ = c := by
      simp only [c, inv_pow, inv_inv]
      rw [sq, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    rw [← mul_assoc, hcc]
  have hLU : ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) 1,
      ‖pd j (cauchyPhase (rotFrameZ U) (gR U)) x‖ₑ ^ 2) ∂rotRho =
      c * ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho := by
    simp_rw [hL]; rw [lintegral_const_mul' _ _ hct]
  rw [hLU, hRt] at h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h1

/-- **d2, support radius `a`.** For `g U` vanishing off the ball of radius `a > 0` and `R ≥ a`, the same
bound holds: `∫_U ∫_{|x| ≤ R} |∂ⱼ Φ_U (g U)|² ≤ ∫ h1Bound(R |ξ|) W(ξ)²`. -/
theorem lemma_h1_ball_dep_rad {g : Rot → R3 → ℂ} (hg : ∀ U, ContDiff ℝ ∞ (g U))
    (hgc : ∀ U, HasCompactSupport (g U)) {a : ℝ} (ha : 0 < a)
    (hgs : ∀ U y, a < ‖y‖ → g U y = 0) (j : Fin 3)
    {W : R3 → ℝ≥0∞} (hW : Measurable W) (hgW : ∀ U ξ, ‖𝓕 (g U) ξ‖ₑ ≤ W ξ) {R : ℝ} (hR : a ≤ R) :
    ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho ≤
      ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * W ξ ^ 2 := by
  set ga : Rot → R3 → ℂ := fun U z => g U (a • z)
  have hga : ∀ U, ContDiff ℝ ∞ (ga U) := fun U => (hg U).comp (contDiff_const_smul a)
  have hgac : ∀ U, HasCompactSupport (ga U) := fun U => (hgc U).comp_smul ha.ne'
  have hgas : ∀ U y, 1 < ‖y‖ → ga U y = 0 := fun U y hy => by
    apply hgs
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    nlinarith
  set c : ℝ≥0∞ := ENNReal.ofReal (a ^ 3)⁻¹
  have hc0 : c ≠ 0 := by simp [c]; positivity
  have hct : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hai : 0 < a⁻¹ := inv_pos.2 ha
  set Wa : R3 → ℝ≥0∞ := fun ξ => c * W (a⁻¹ • ξ)
  have hWa : Measurable Wa := (hW.comp (measurable_const_smul a⁻¹)).const_mul c
  have hgaW : ∀ U ξ, ‖𝓕 (ga U) ξ‖ₑ ≤ Wa ξ := by
    intro U ξ
    simp only [ga, Wa]
    rw [fourier_dil ha, eNorm_smul]
    have : ‖((a ^ 3)⁻¹ : ℝ)‖ₑ = c := by
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [this]; gcongr; exact hgW U _
  have hRa : 1 ≤ R / a := by rw [le_div_iff₀ ha]; linarith
  have h1 := lemma_h1_ball_dep hga hgac hgas j hWa hgaW hRa
  have hL : ∀ U : Rot, ∫⁻ x in Metric.closedBall (0 : R3) (R / a),
      ‖pd j (cauchyPhase (rotFrameZ U) (ga U)) x‖ₑ ^ 2 =
      c * ∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2 := by
    intro U
    set F : R3 → ℝ≥0∞ := (Metric.closedBall (0 : R3) R).indicator
      (fun x => ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2)
    have hB : ∀ r : ℝ, MeasurableSet (Metric.closedBall (0 : R3) r) :=
      fun r => Metric.isClosed_closedBall.measurableSet
    rw [← lintegral_indicator (hB (R / a)), ← lintegral_indicator (hB R)]
    rw [← lintegral_comp_smul_pos ha F]
    refine lintegral_congr fun x => ?_
    simp only [F]
    have hmem : x ∈ Metric.closedBall (0 : R3) (R / a) ↔
        a • x ∈ Metric.closedBall (0 : R3) R := by
      simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ha.le]
      rw [le_div_iff₀ ha, mul_comm]
    by_cases hx : x ∈ Metric.closedBall (0 : R3) (R / a)
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx),
        pd_cauchyPhase_dil (isUnitCR_rotFrameZ U) (hg U) (hgc U) ha]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (hmem.2 h))]
  have hRt : ∫⁻ ξ, ENNReal.ofReal (h1Bound (R / a * ‖ξ‖)) * Wa ξ ^ 2 =
      c * ∫⁻ ξ, ENNReal.ofReal (h1Bound (R * ‖ξ‖)) * W ξ ^ 2 := by
    set f : R3 → ℝ≥0∞ := fun η => ENNReal.ofReal (h1Bound (R * ‖η‖)) * W η ^ 2
    have hsub := lintegral_comp_smul_pos hai f
    have hpt : ∀ ξ : R3, ENNReal.ofReal (h1Bound (R / a * ‖ξ‖)) * Wa ξ ^ 2 =
        c ^ 2 * f (a⁻¹ • ξ) := by
      intro ξ
      have hn : R * ‖a⁻¹ • ξ‖ = R / a * ‖ξ‖ := by
        rw [norm_smul, Real.norm_of_nonneg hai.le]; ring
      simp only [f, Wa, hn, mul_pow]
      ring
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ (by simp [hct]), hsub]
    have hcc : c ^ 2 * ENNReal.ofReal ((a⁻¹) ^ 3)⁻¹ = c := by
      simp only [c, inv_pow, inv_inv]
      rw [sq, mul_assoc, ← ENNReal.ofReal_mul (by positivity),
        inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, mul_one]
    rw [← mul_assoc, hcc]
  have hLU : ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) (R / a),
      ‖pd j (cauchyPhase (rotFrameZ U) (ga U)) x‖ₑ ^ 2) ∂rotRho =
      c * ∫⁻ U, (∫⁻ x in Metric.closedBall (0 : R3) R,
        ‖pd j (cauchyPhase (rotFrameZ U) (g U)) x‖ₑ ^ 2) ∂rotRho := by
    simp_rw [hL]; rw [lintegral_const_mul' _ _ hct]
  rw [hLU, hRt] at h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hct).1 h1

end MathlibExt.Analysis.Scattering.UnboundedMagneticDH1Dep3D
