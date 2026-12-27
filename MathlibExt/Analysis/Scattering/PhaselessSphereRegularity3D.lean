/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Exterior regularity of the volume potential (3D)

For `v = helmholtzVolumeRaw k η u` with `X ⊆ closedBall 0 ρ`, at every point `‖x₀‖ > ρ`:
`v` has Fréchet derivative `k² ∫ η u • G'(x₀ - y)` (`hasFDerivAt_raw_exterior`); each partial
`x ↦ ∂_w v(x)` has Fréchet derivative `k² ∫ η u • G''(x₀ - y) w` (`hasFDerivAt_partial_raw`); and
the trace `Σ_j ∂_{b_j} ∂_{b_j} v = -k² v` (`sum_partial2_raw`).

The first two lemmas and the two continuity lemmas are copies of private lemmas of
`HelmholtzPDERadiation` (main), made public here so that this file only adds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessSphere3D

open MeasureTheory Filter Topology Metric Set ContinuousLinearMap
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.DiffractionTomographyConvergence
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.MultiAngleFarFieldTomography
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

theorem continuousOn_greenFDeriv1' (k : ℝ) :
    ContinuousOn (greenFDeriv1 k) {z : R3 | z ≠ 0} := fun _ hz =>
  (hasFDerivAt_greenFDeriv1 k hz).continuousAt.continuousWithinAt

theorem continuousOn_greenFDeriv2_apply' (k : ℝ) (v : R3) :
    ContinuousOn (fun z : R3 => greenFDeriv2 k z v) {z : R3 | z ≠ 0} := by
  intro z hz
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hnorm_c : ContinuousAt (fun x : R3 => ‖x‖) z := continuous_norm.continuousAt
  have hgs_c : ContinuousAt (fun x : R3 => greenScalar k ‖x‖) z :=
    (hasFDerivAt_helmholtzGreen3D k hz).continuousAt
  have hh1_c : ContinuousAt (fun x : R3 => greenH1 k ‖x‖) z :=
    ((hasDerivAt_greenH1 k hpos).continuousAt).comp hnorm_c
  have hinv_c : ContinuousAt (fun x : R3 => ((‖x‖ : ℝ) : ℂ)⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp hnorm_c).inv₀
      (Complex.ofReal_ne_zero.mpr hpos.ne')
  have hinv2_c : ContinuousAt (fun x : R3 => (((‖x‖ ^ 2 : ℝ) : ℂ))⁻¹) z :=
    (Complex.continuous_ofReal.continuousAt.comp (hnorm_c.pow 2)).inv₀
      (Complex.ofReal_ne_zero.mpr (sq_pos_of_pos hpos).ne')
  have hh1d_c : ContinuousAt (fun x : R3 => greenH1Deriv k ‖x‖) z := by
    unfold greenH1Deriv
    exact (((continuousAt_const.sub (continuousAt_const.mul hinv_c)).add
      (continuousAt_const.mul hinv2_c)).mul hgs_c).mul hinv_c
  have hinner_c : ContinuousAt (fun x : R3 => (⟪x, v⟫ : ℂ)) z :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_id.inner continuous_const).continuousAt
  have h1 : ContinuousAt (fun x : R3 => greenH1 k ‖x‖ • innerCLM v) z :=
    hh1_c.smul continuousAt_const
  have h2 : ContinuousAt (fun x : R3 =>
      (greenH1Deriv k ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x) z :=
    ((hh1d_c.mul hinv_c).mul hinner_c).smul innerCLM.continuous.continuousAt
  have heq : (fun x : R3 => greenFDeriv2 k x v) =
      fun x : R3 => greenH1 k ‖x‖ • innerCLM v +
        (greenH1Deriv k ‖x‖ * ((‖x‖ : ℝ) : ℂ)⁻¹ * (⟪x, v⟫ : ℂ)) • innerCLM x := by
    ext x w
    unfold greenFDeriv2
    simp only [add_apply, smul_apply, csmulRight_apply, innerCLM_apply_apply, smul_eq_mul]
  rw [heq]
  exact (h1.add h2).continuousWithinAt

theorem hasFDerivAt_raw_exterior (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (_hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x : R3} (hx : R < ‖x‖) :
    HasFDerivAt (helmholtzVolumeRaw k η u)
      (((k ^ 2 : ℝ) : ℂ) • ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) x := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hdist : ∀ x' ∈ Metric.ball x δ, ∀ y ∈ X, δ ≤ ‖x' - y‖ := by
    intro x' hx' y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hx'x : ‖x' - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx'
    have htri : ‖x‖ ≤ ‖x' - y‖ + ‖x' - x‖ + ‖y‖ := by
      have heq : x = (x' - y) - (x' - x) + y := by abel
      have hsub := norm_sub_le (x' - y) (x' - x)
      calc ‖x‖ = ‖(x' - y) - (x' - x) + y‖ := congrArg norm heq
        _ ≤ ‖(x' - y) - (x' - x)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (‖x' - y‖ + ‖x' - x‖) + ‖y‖ := by gcongr
    dsimp only [δ] at htri hx'x ⊢
    linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  let F : R3 → R3 → ℂ := fun x' y => helmholtzGreen3D k (x' - y) * ((η : L2R 3) y * u y)
  let F' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x' y =>
    ((η : L2R 3) y * u y) • greenFDeriv1 k (x' - y)
  have hF_meas : ∀ᶠ x' in 𝓝 x, AEStronglyMeasurable (F x') μX :=
    Eventually.of_forall fun x' =>
      ((measurable_helmholtzGreen3D k).comp
        (measurable_const.sub measurable_id)).aestronglyMeasurable.mul hρ_int.aestronglyMeasurable
  have hF_int : Integrable (F x) μX := by
    refine (hρ_int.norm.const_mul (4 * Real.pi * δ)⁻¹).mono'
      (hF_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    dsimp only [F]
    rw [norm_mul, helmholtzGreen3D_eq_greenScalar]
    exact mul_le_mul_of_nonneg_right
      (norm_greenScalar_le k hδ (hdist x (Metric.mem_ball_self hδ) y hy)) (norm_nonneg _)
  have hF'_meas : AEStronglyMeasurable (F' x) μX := by
    have hg1 : AEStronglyMeasurable (fun y : R3 => greenFDeriv1 k (x - y)) μX := by
      have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy => by
        intro h0
        dsimp only at h0
        have hle := hdist x (Metric.mem_ball_self hδ) y hy
        rw [h0, norm_zero] at hle; linarith
      exact ((continuousOn_greenFDeriv1' k).comp (continuous_const.sub continuous_id).continuousOn
        hsub).aestronglyMeasurable hX
    exact hρ_int.aestronglyMeasurable.smul hg1
  have hbound : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ,
      ‖F' x' y‖ ≤ ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹)) * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    dsimp only [F']
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x' hx' y hy))
      (norm_nonneg _)
  have hdiff : ∀ᵐ y ∂μX, ∀ x' ∈ Metric.ball x δ, HasFDerivAt (F · y) (F' x' y) x' := by
    filter_upwards [ae_restrict_mem hX] with y hy x' hx'
    have hne : x' - y ≠ 0 := by
      intro h0
      have hle := hdist x' hx' y hy
      rw [h0, norm_zero] at hle; linarith
    have hG := (hasFDerivAt_helmholtzGreen3D k hne).comp x' ((hasFDerivAt_id x').sub_const y)
    have hmul := hG.mul_const ((η : L2R 3) y * u y)
    rw [ContinuousLinearMap.comp_id] at hmul
    exact hmul
  have hmain := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x hδ)
    hF_meas hF_int hF'_meas hbound (hρ_int.norm.const_mul _) hdiff
  exact hmain.const_smul ((k ^ 2 : ℝ) : ℂ)

/-- The second-derivative kernel of `v` in direction `w`, at `x₀`. -/
def raw2 (k : ℝ) {X : Set R3} {hX : MeasurableSet X} (η : SupportedL2 X hX) (u : LInfR3 X)
    (w x₀ : R3) : R3 →L[ℝ] ℂ :=
  ((k ^ 2 : ℝ) : ℂ) • ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) w

theorem hasFDerivAt_partial_raw (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (w : R3) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    HasFDerivAt (fun x : R3 => fderiv ℝ (helmholtzVolumeRaw k η u) x w) (raw2 k η u w x₀) x₀ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x₀‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hball_out : ∀ x ∈ Metric.ball x₀ δ, R < ‖x‖ := by
    intro x hx
    have hxx₀ : ‖x₀ - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    have htri : ‖x₀‖ ≤ ‖x‖ + ‖x₀ - x‖ := by
      calc ‖x₀‖ = ‖x + (x₀ - x)‖ := by congr 1; abel
        _ ≤ ‖x‖ + ‖x₀ - x‖ := norm_add_le _ _
    dsimp only [δ] at htri hxx₀
    linarith
  have hdist : ∀ x ∈ Metric.ball x₀ δ, ∀ y ∈ X, δ ≤ ‖x - y‖ := by
    intro x hx y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
    have hxx₀ : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have htri : ‖x₀‖ ≤ ‖x - y‖ + ‖x - x₀‖ + ‖y‖ := by
      have heq : x₀ = (x - y) - (x - x₀) + y := by abel
      have hsub := norm_sub_le (x - y) (x - x₀)
      calc ‖x₀‖ = ‖(x - y) - (x - x₀) + y‖ := congrArg norm heq
        _ ≤ ‖(x - y) - (x - x₀)‖ + ‖y‖ := norm_add_le _ _
        _ ≤ (‖x - y‖ + ‖x - x₀‖) + ‖y‖ := by gcongr
    dsimp only [δ] at htri hxx₀ ⊢
    linarith
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) * ‖w‖
  let G : R3 → R3 → ℂ := fun x y => ((η : L2R 3) y * u y) * greenFDeriv1 k (x - y) w
  let G' : R3 → R3 → (R3 →L[ℝ] ℂ) := fun x y =>
    ((η : L2R 3) y * u y) • greenFDeriv2 k (x - y) w
  have hG_meas : ∀ᶠ x in 𝓝 x₀, AEStronglyMeasurable (G x) μX := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
      dsimp only at h0
      have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
    have hg1_cont : ContinuousOn (fun y : R3 => greenFDeriv1 k (x - y) w) X :=
      (ContinuousLinearMap.apply ℝ ℂ w).continuous.comp_continuousOn
        ((continuousOn_greenFDeriv1' k).comp (continuous_const.sub continuous_id).continuousOn
          hsub)
    exact hρ_int.aestronglyMeasurable.mul (hg1_cont.aestronglyMeasurable hX)
  have hG_int : Integrable (G x₀) μX := by
    refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * ‖w‖)).mono'
      (hG_meas.self_of_nhds) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    dsimp only [G]
    rw [norm_mul, mul_comm]
    have h1 : ‖greenFDeriv1 k (x₀ - y) w‖ ≤ (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * ‖w‖ := by
      calc ‖greenFDeriv1 k (x₀ - y) w‖
          ≤ ‖greenFDeriv1 k (x₀ - y)‖ * ‖w‖ := (greenFDeriv1 k (x₀ - y)).le_opNorm w
        _ ≤ (4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * ‖w‖ := by
            gcongr; exact norm_greenFDeriv1_le k hδ (hdist x₀ (Metric.mem_ball_self hδ) y hy)
    exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hG'_meas : AEStronglyMeasurable (G' x₀) μX := by
    have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
      dsimp only at h0
      have hle := hdist x₀ (Metric.mem_ball_self hδ) y hy; rw [h0, norm_zero] at hle; linarith
    exact hρ_int.aestronglyMeasurable.smul
      (((continuousOn_greenFDeriv2_apply' k w).comp
        (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)
  have hG'_bound : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ,
      ‖G' x y‖ ≤ C2 * ‖(η : L2R 3) y * u y‖ := by
    filter_upwards [ae_restrict_mem hX] with y hy x hx
    dsimp only [G', C2]
    rw [norm_smul, mul_comm]
    have h2 : ‖greenFDeriv2 k (x - y) w‖ ≤
        (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) * ‖w‖ := by
      calc ‖greenFDeriv2 k (x - y) w‖
          ≤ ‖greenFDeriv2 k (x - y)‖ * ‖w‖ := (greenFDeriv2 k (x - y)).le_opNorm w
        _ ≤ (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) * ‖w‖ := by
            gcongr; exact norm_greenFDeriv2_le k hδ (hdist x hx y hy)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hG_diff : ∀ᵐ y ∂μX, ∀ x ∈ Metric.ball x₀ δ, HasFDerivAt (G · y) (G' x y) x := by
    filter_upwards [ae_restrict_mem hX] with y hy x hx
    have hne : x - y ≠ 0 := fun h0 => by
      have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
    have h1 := ((ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp x
      ((hasFDerivAt_greenFDeriv1 k hne).comp x ((hasFDerivAt_id x).sub_const y)))
    have heq_d : (ContinuousLinearMap.apply ℝ ℂ w).comp
        ((greenFDeriv2 k (x - y)).comp (ContinuousLinearMap.id ℝ R3)) =
        greenFDeriv2 k (x - y) w := by
      ext w'
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        ContinuousLinearMap.id_apply]
      exact greenFDeriv2_symm k (x - y) w' w
    rw [heq_d] at h1
    have h2 := h1.const_mul ((η : L2R 3) y * u y)
    exact h2
  have hmain := (hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds x₀ hδ)
    hG_meas hG_int hG'_meas hG'_bound (hρ_int.norm.const_mul C2) hG_diff).const_smul
    ((k ^ 2 : ℝ) : ℂ)
  refine hmain.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
  rw [(hasFDerivAt_raw_exterior k hR hXsub η u (hball_out x hx)).fderiv]
  have hF1_int :
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) μX := by
    have hsub : MapsTo (fun y : R3 => x - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
      dsimp only at h0
      have hle := hdist x hx y hy; rw [h0, norm_zero] at hle; linarith
    refine (hρ_int.norm.const_mul ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹))).mono'
      (hρ_int.aestronglyMeasurable.smul
        (((continuousOn_greenFDeriv1' k).comp (continuous_const.sub continuous_id).continuousOn
          hsub).aestronglyMeasurable hX)) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_greenFDeriv1_le k hδ (hdist x hx y hy)) (norm_nonneg _)
  change (((k ^ 2 : ℝ) : ℂ) • ∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv1 k (x - y)) w =
    ((k ^ 2 : ℝ) : ℂ) • ∫ y in X, G x y
  rw [smul_apply, ContinuousLinearMap.integral_apply hF1_int w]
  rfl

/-! ### Bounds off the ball and the trace identity -/

/-- `δ ≤ ‖x - y‖` for `y ∈ X ⊆ closedBall 0 R` and `R + δ ≤ ‖x‖`. -/
theorem le_norm_sub_of_mem {X : Set R3} {R δ : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    {x y : R3} (hx : R + δ ≤ ‖x‖) (hy : y ∈ X) : δ ≤ ‖x - y‖ := by
  have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hXsub hy
  have := norm_sub_norm_le x y
  linarith

/-- A kernel bounded by `B` on `X - x` gives `‖∫_X η u • K(x - y)‖ ≤ B ∫_X ‖η u‖`. -/
theorem norm_integral_smul_kernel_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Set R3} {hX : MeasurableSet X} {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (K : R3 → F) {x : R3} {B : ℝ}
    (hK : ∀ y ∈ X, ‖K (x - y)‖ ≤ B) :
    ‖∫ y in X, ((η : L2R 3) y * u y) • K (x - y)‖ ≤ B * ∫ y in X, ‖(η : L2R 3) y * u y‖ := by
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int := (integrable_eta_mul_u_X hXfin η u).1
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hρ_int.norm.const_mul B) ?_
  filter_upwards [ae_restrict_mem hX] with y hy
  rw [norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hK y hy) (norm_nonneg _)

/-- Uniform bound on the first derivative off the ball. -/
theorem norm_fderiv_raw_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {δ : ℝ} (hδ : 0 < δ) {x : R3} (hx : R + δ ≤ ‖x‖) :
    ‖fderiv ℝ (helmholtzVolumeRaw k η u) x‖ ≤
      k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (|k| + δ⁻¹) * ∫ y in X, ‖(η : L2R 3) y * u y‖) := by
  rw [(hasFDerivAt_raw_exterior k hR hXsub η u (by linarith)).fderiv, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  gcongr
  exact norm_integral_smul_kernel_le hXsub η u (greenFDeriv1 k) fun y hy =>
    norm_greenFDeriv1_le k hδ (le_norm_sub_of_mem hXsub hx hy)

/-- Uniform bound on the potential off the ball. -/
theorem norm_raw_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {δ : ℝ} (hδ : 0 < δ) {x : R3} (hx : R + δ ≤ ‖x‖) :
    ‖helmholtzVolumeRaw k η u x‖ ≤
      k ^ 2 * ((4 * Real.pi * δ)⁻¹ * ∫ y in X, ‖(η : L2R 3) y * u y‖) := by
  unfold helmholtzVolumeRaw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  gcongr
  have h := norm_integral_smul_kernel_le hXsub η u (helmholtzGreen3D k) (x := x)
    (B := (4 * Real.pi * δ)⁻¹) fun y hy => by
      rw [helmholtzGreen3D_eq_greenScalar]
      exact norm_greenScalar_le k hδ (le_norm_sub_of_mem hXsub hx hy)
  simpa only [smul_eq_mul, mul_comm] using h

/-- Uniform bound on the second-derivative kernel off the ball. -/
theorem norm_raw2_le (k : ℝ) {X : Set R3} {hX : MeasurableSet X}
    {R : ℝ} (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) (w : R3) {δ : ℝ} (hδ : 0 < δ) {x : R3}
    (hx : R + δ ≤ ‖x‖) :
    ‖raw2 k η u w x‖ ≤ k ^ 2 * ((4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2) *
      ‖w‖ * ∫ y in X, ‖(η : L2R 3) y * u y‖) := by
  unfold raw2
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg k)]
  gcongr
  exact norm_integral_smul_kernel_le hXsub η u (fun z => greenFDeriv2 k z w) fun y hy =>
    ((greenFDeriv2 k (x - y)).le_opNorm w).trans (by
      gcongr; exact norm_greenFDeriv2_le k hδ (le_norm_sub_of_mem hXsub hx hy))

/-- **Trace identity.** `Σ_j (∂_{b_j} ∂_{b_j} v)(x₀) = -k² v(x₀)` off the ball. -/
theorem sum_raw2_basis (k : ℝ) (b : OrthonormalBasis (Fin 3) ℝ R3) {X : Set R3}
    {hX : MeasurableSet X} {R : ℝ} (hR : 0 < R) (hXsub : X ⊆ Metric.closedBall (0 : R3) R)
    (η : SupportedL2 X hX) (u : LInfR3 X) {x₀ : R3} (hx₀ : R < ‖x₀‖) :
    ∑ j : Fin 3, raw2 k η u (b j) x₀ (b j) = -((k : ℂ) ^ 2) * helmholtzVolumeRaw k η u x₀ := by
  set μX : Measure R3 := (volume : Measure R3).restrict X
  set δ : ℝ := (‖x₀‖ - R) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hx : R + δ ≤ ‖x₀‖ := by dsimp only [δ]; linarith
  have hdist : ∀ y ∈ X, δ ≤ ‖x₀ - y‖ := fun y hy => le_norm_sub_of_mem hXsub hx hy
  have hXfin : volume X ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hXsub) measure_closedBall_lt_top).ne
  have hρ_int : Integrable (fun y : R3 => (η : L2R 3) y * u y) μX :=
    (integrable_eta_mul_u_X hXfin η u).1
  set C2 : ℝ := (4 * Real.pi * δ)⁻¹ * (k ^ 2 + 4 * |k| * δ⁻¹ + 4 * δ⁻¹ ^ 2)
  have hG'_int : ∀ j : Fin 3,
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) μX := by
    intro j
    have hsub : MapsTo (fun y : R3 => x₀ - y) X {z : R3 | z ≠ 0} := fun y hy h0 => by
      dsimp only at h0
      have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
    refine (hρ_int.norm.const_mul C2).mono'
      (hρ_int.aestronglyMeasurable.smul
        (((continuousOn_greenFDeriv2_apply' k (b j)).comp
          (continuous_const.sub continuous_id).continuousOn hsub).aestronglyMeasurable hX)) ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    rw [norm_smul, mul_comm]
    have h2 : ‖greenFDeriv2 k (x₀ - y) (b j)‖ ≤ C2 := by
      calc ‖greenFDeriv2 k (x₀ - y) (b j)‖
          ≤ ‖greenFDeriv2 k (x₀ - y)‖ * ‖b j‖ := (greenFDeriv2 k (x₀ - y)).le_opNorm (b j)
        _ = ‖greenFDeriv2 k (x₀ - y)‖ := by rw [b.orthonormal.1 j, mul_one]
        _ ≤ C2 := norm_greenFDeriv2_le k hδ (hdist y hy)
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hint_diag : ∀ j : Fin 3,
      Integrable (fun y : R3 => ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j)) μX :=
    fun j =>
      ((hG'_int j).apply_continuousLinearMap (b j)).congr
        (Eventually.of_forall fun _ => by dsimp only; rw [smul_apply, smul_eq_mul])
  have heval : ∀ j : Fin 3,
      (∫ y in X, ((η : L2R 3) y * u y) • greenFDeriv2 k (x₀ - y) (b j)) (b j) =
        ∫ y in X, ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j) := fun j =>
    ContinuousLinearMap.integral_apply (hG'_int j) (b j)
  simp only [raw2, smul_apply, smul_eq_mul, heval]
  rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun j _ => hint_diag j)]
  have htrace :
      (∫ y in X, ∑ j : Fin 3, ((η : L2R 3) y * u y) * greenFDeriv2 k (x₀ - y) (b j) (b j)) =
        -((k : ℂ) ^ 2) * ∫ y in X, helmholtzGreen3D k (x₀ - y) * ((η : L2R 3) y * u y) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hX] with y hy
    have hne : x₀ - y ≠ 0 := fun h0 => by
      have hle := hdist y hy; rw [h0, norm_zero] at hle; linarith
    rw [← Finset.mul_sum, trace_greenFDeriv2 k b hne]
    ring
  rw [htrace]
  unfold helmholtzVolumeRaw
  push_cast
  ring

end MathlibExt.Analysis.Scattering.PhaselessSphere3D
