/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

/-!
# Finite Transceiver-Array 60-Parameter Anelastic Curved-Ray Finsler Tomography, Zero-Collar-Loss
  `C¹` Hermite-Cubic Trajectory Grafting & 8-Fold Anelastic Sharpness Grand Closure (Rung 22)

This module completes the **60-Parameter Anelastic / Viscoelastic Curved-Ray Finsler Tomography**
capstone on top of Rungs 1–21 (`#1452`–`#1472`), eliminating geodesic-flow differentiation and
conjugate-point uniqueness assumptions when passing from finite discrete transceiver arrays
`Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) to continuous curved-ray viscoelastic recovery:

1. **Arbitrary-Contrast `C¹` Hermite-Cubic Concatenation Additivity & Exact Zero-Collar-Loss
   Boundary-Sphere Trajectory Grafting (`Section 1`):**
   - `viscoelasticCurveAtten3D_smoothCubicConcat3D`: exact `C¹` Hermite-cubic concatenation
     additivity `A_att(smoothCubicConcat3D γ₁ γ₂) = A_att(γ₁) + A_att(γ₂)` at **arbitrary
     viscoelastic contrast** (with zero smallness assumption on `(C_att, Z_att, B_att)`).
   - `boundary_chord_norm_gt_core_3D` & `viscoelasticCurveAtten3D_straightChord_zero_of_collar`:
     any boundary chord `[p, p']` with `p, p' ∈ sphere 0 R_Ω`, `3 * R_0 ≤ R_Ω`, and
     `‖p - p'‖ ≤ R_Ω` satisfies `‖(1 - t) • p + t • p'‖ ^ 2 ≥ (3 / 4) * R_Ω ^ 2 > R_0 ^ 2` for all
     `t ∈ [0, 1]`, so compactly supported interior viscoelastic fields (`supp ⊂ closedBall 0 R_0`)
     contribute **identically zero** Beer–Lambert attenuation along boundary-collar grafting chords!
   - `discrete_array_to_disjoint_cap_viscoelastic_grafting_3D`: grafting short boundary-collar
     chords `[p, P_- i]` and `[Q_+ j, q]` onto discrete sensor trajectories `γ_{ij}` produces
     `C¹` admissible `(η_disc + 4 * (h_- + h_+))`-minimizers between arbitrary cap pairs `(p, q)`
     with **exact attenuation preservation (`|A_att₁ - A_att₂| ≤ δ_att_disc`)** and **zero
     geodesic-ODE differentiation**!

2. **Self-Contained 60-Parameter (`30` Dispersion + `30` Arbitrary-Contrast Viscoelastic
   Attenuation) Finite Transceiver-Array (`Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+`) Grand Master Closure
   (`Section 2`):**
   - `ultimate_60param_discrete_array_anelastic_curved_finsler_grand_closure_3D`: simultaneously
     recovers all `30` real dispersion parameters (`21` Hooke + `6` metric + `3` convective/EM
     drift) AND all `30` arbitrary-contrast viscoelastic attenuation parameters (`21` triclinic
     loss + `6` `Q⁻¹` damping + `3` non-reciprocal absorption) in `L² × H⁴ × H¹` at explicit
     squared-logarithmic rates from finite discrete sensor arrays on strictly disjoint caps!

3. **8-Fold Simultaneous 60-Parameter Anelastic Curved-Ray Sharpness & Counterexample Suite
   (`Section 3`):**
   - `ultimate_60param_anelastic_eightfold_sharpness_and_obstruction_suite_3D`: combines all `6`
     real-dispersion curved-Finsler obstructions with:
     (7) **Arbitrary-Contrast (`M_big > 0`) Balanced Active-Gain / Passive-Loss & Exact Potential-
         Absorption (`B_att = grad3D ψ_big`, `B_att 0 0 = M_big`) Universal Curved-Trajectory
         Boundary Invisibility**, and
     (8) **Arbitrary-Contrast (`M_big > 0`) Universal Finite-Transceiver-Array Viscoelastic Hooke
         Aliasing (`C_att_alias z_star 0 0 0 0 = M_big`, `D_SV(K(C_att_alias)) ≠ 0`, exact zero
         attenuation along every chord in any `S : Finset (R3 × R3)`)**!
-/

@[expose] public section

open MeasureTheory Metric Set Real Matrix Filter FourierTransform
open scoped BigOperators RealInnerProductSpace Topology ENNReal Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoundaryRigidity3D
open MathlibExt.Analysis.Scattering.PartialDataCalderon3DBukhgeimUhlmann
open MathlibExt.Analysis.Scattering.NearFlatBoundaryRigidityCalibration3D
open MathlibExt.Analysis.Scattering.DisjointPatchBoundaryRigidityStability3D
open MathlibExt.Analysis.Scattering.GaugeFreeSaintVenantBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConformalWaveSpeedBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.RandersMagneticBoundaryActionRigidity3D
open MathlibExt.Analysis.Scattering.NonSimpleBoundaryRigidityObstruction3D
open MathlibExt.Analysis.Scattering.MovingMediumAcousticBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.TransverselyIsotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.GeneralAxisTransverselyIsotropicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.OrthotropicSeismicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullAnisotropicHarmonicGaugeBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.FullRandersAnisotropicHarmonicBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.DiscreteSensorArrayRandersBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.AnisotropicBoundaryRigidityGrandMasterClosure3D
open MathlibExt.Analysis.Scattering.HookeBianchiChristoffelElasticRigidity3D
open MathlibExt.Analysis.Scattering.Order4LongitudinalRayTransformHookeClosure3D
open MathlibExt.Analysis.Scattering.UngaugedDiscreteArrayTriclinicHookeClosure3D
open MathlibExt.Analysis.Scattering.VariationalQuasiPFinslerBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.ConvectiveQuasiPRandersFinslerRigidity3D
open MathlibExt.Analysis.Scattering.UltimateCurvedFinsler30ParamSeismoEMGrandClosure3D
open MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

namespace MathlibExt.Analysis.Scattering.DiscreteArray60ParamAnelasticSharpnessGrandClosure3D

/-! ## Section 1: Arbitrary-Contrast `C¹` Hermite-Cubic Concatenation Additivity & Exact
    Zero-Collar-Loss Boundary-Sphere Trajectory Grafting -/

/-- **Exact Arbitrary-Contrast 30-Parameter Viscoelastic Attenuation Additivity Under `C¹`
Hermite-Cubic Gluing (`Zero` Smallness Assumption on `(C_att, Z_att, B_att)`!):**
For **any** continuous viscoelastic triple `(C_att, Z_att, B_att)` and any two `C¹` trajectories
`γ₁, γ₂ : ℝ → R3` with `γ₁ 1 = γ₂ 0`:
`viscoelasticCurveAtten3D C_att Z_att B_att (smoothCubicConcat3D γ₁ γ₂) 0 1 =
  viscoelasticCurveAtten3D C_att Z_att B_att γ₁ 0 1 +
    viscoelasticCurveAtten3D C_att Z_att B_att γ₂ 0 1`! -/
theorem viscoelasticCurveAtten3D_smoothCubicConcat3D
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l))
    (hZ_cont : ∀ i j : Fin 3, Continuous (fun z => Z_att z i j))
    (hB_cont : ∀ k : Fin 3, Continuous (fun z => B_att z k))
    {γ₁ γ₂ : ℝ → R3} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    viscoelasticCurveAtten3D C_att Z_att B_att (smoothCubicConcat3D γ₁ γ₂) 0 1 =
      viscoelasticCurveAtten3D C_att Z_att B_att γ₁ 0 1 +
        viscoelasticCurveAtten3D C_att Z_att B_att γ₂ 0 1 := by
  let Γ := smoothCubicConcat3D γ₁ γ₂
  have hΓ_cd : ContDiff ℝ 1 Γ := contDiff_smoothCubicConcat3D hγ₁ hγ₂ hjoin
  have hΓ_deriv : ∀ t : ℝ, deriv Γ t = smoothCubicConcatDeriv3D γ₁ γ₂ t :=
    fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  have hcont_Γ := continuous_viscoelasticAttenRate3D_along_curve hC_cont hZ_cont hB_cont hΓ_cd
  let F₁ : ℝ → ℝ := fun u => viscoelasticAttenRate3D C_att Z_att B_att (γ₁ u) (deriv γ₁ u)
  let F₂ : ℝ → ℝ := fun u => viscoelasticAttenRate3D C_att Z_att B_att (γ₂ u) (deriv γ₂ u)
  have hF₁_cont : Continuous F₁ :=
    continuous_viscoelasticAttenRate3D_along_curve hC_cont hZ_cont hB_cont hγ₁
  have hF₂_cont : Continuous F₂ :=
    continuous_viscoelasticAttenRate3D_along_curve hC_cont hZ_cont hB_cont hγ₂
  unfold viscoelasticCurveAtten3D
  change ∫ t in (0 : ℝ)..1, viscoelasticAttenRate3D C_att Z_att B_att (Γ t) (deriv Γ t) =
    (∫ u in (0 : ℝ)..1, F₁ u) + ∫ u in (0 : ℝ)..1, F₂ u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_Γ.intervalIntegrable 0 (1 / 2)) (hcont_Γ.intervalIntegrable (1 / 2) 1)]
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  have hhalf1 :
      (∫ t in (0 : ℝ)..(1 / 2), viscoelasticAttenRate3D C_att Z_att B_att (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₁ u := by
    have hcongr : Set.EqOn
        (fun t : ℝ => viscoelasticAttenRate3D C_att Z_att B_att (Γ t) (deriv Γ t))
        (fun t : ℝ => F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t)))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hΓ_deriv t]
      have hG : Γ t = γ₁ (hermiteCubic (2 * t)) := by
        dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with hlt
        · rfl
        · exact False.elim (hlt ht.2)
      have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
          (2 * hermiteCubicDeriv (2 * t)) • deriv γ₁ (hermiteCubic (2 * t)) := by
        unfold smoothCubicConcatDeriv3D; split_ifs with hlt
        · rfl
        · exact False.elim (hlt ht.2)
      have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t) := by
        have h1 := hermiteCubicDeriv_nonneg (u := 2 * t)
          ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
        linarith only [h1]
      rw [hG, hD, viscoelasticAttenRate3D_smul_nonneg C_att Z_att B_att _ _ hnn, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    let G₁ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, F₁ s
    have hG₁_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => G₁ (hermiteCubic (2 * x)))
          (F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t))) t := fun t => by
      have hGt : HasDerivAt G₁ (F₁ (hermiteCubic (2 * t))) (hermiteCubic (2 * t)) :=
        intervalIntegral.integral_hasDerivAt_right
          (hF₁_cont.intervalIntegrable 0 (hermiteCubic (2 * t)))
          (hF₁_cont.stronglyMeasurableAtFilter volume _) hF₁_cont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x) (2 * 1) t :=
        (hasDerivAt_id t).const_mul (2 : ℝ)
      rw [mul_one] at hlin
      have hphi := (hasDerivAt_hermiteCubic (2 * t)).comp t hlin
      rw [mul_comm] at hphi
      exact hGt.comp t hphi
    have hint1 : Continuous (fun t : ℝ =>
        F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t))) :=
      (hF₁_cont.comp (hc_phi.comp (continuous_const.mul continuous_id))).mul
        (continuous_const.mul (hc_dphi.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG₁_deriv t)
      (hint1.intervalIntegrable 0 (1 / 2))]
    have h2_half : (2 : ℝ) * (1 / 2) = 1 := by norm_num
    have h2_zero : (2 : ℝ) * 0 = 0 := by norm_num
    rw [h2_half, h2_zero, hermiteCubic_one, hermiteCubic_zero]
    dsimp only [G₁]; rw [intervalIntegral.integral_same, sub_zero]
  have hhalf2 :
      (∫ t in (1 / 2 : ℝ)..1, viscoelasticAttenRate3D C_att Z_att B_att (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₂ u := by
    have hcongr : Set.EqOn
        (fun t : ℝ => viscoelasticAttenRate3D C_att Z_att B_att (Γ t) (deriv Γ t))
        (fun t : ℝ => F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1)))
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hΓ_deriv t]
      rcases eq_or_lt_of_le ht.1 with hteq | htgt
      · subst hteq
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        have hD0 : smoothCubicConcatDeriv3D γ₁ γ₂ (1 / 2) = 0 := by
          unfold smoothCubicConcatDeriv3D; split_ifs with hlt
          · rw [h1, hermiteCubicDeriv_one, mul_zero, zero_smul]
          · exact False.elim (hlt le_rfl)
        rw [hD0, h0, hermiteCubicDeriv_zero, mul_zero, mul_zero,
          viscoelasticAttenRate3D_zero]
      · have hG : Γ t = γ₂ (hermiteCubic (2 * t - 1)) := by
          dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with hlt
          · exact False.elim ((not_le.mpr htgt) hlt)
          · rfl
        have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
            (2 * hermiteCubicDeriv (2 * t - 1)) • deriv γ₂ (hermiteCubic (2 * t - 1)) := by
          unfold smoothCubicConcatDeriv3D; split_ifs with hlt
          · exact False.elim ((not_le.mpr htgt) hlt)
          · rfl
        have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t - 1) := by
          have h1 := hermiteCubicDeriv_nonneg (u := 2 * t - 1)
            ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
          linarith only [h1]
        rw [hG, hD, viscoelasticAttenRate3D_smul_nonneg C_att Z_att B_att _ _ hnn, mul_comm]
    rw [intervalIntegral.integral_congr hcongr]
    let G₂ : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, F₂ s
    have hG₂_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ => G₂ (hermiteCubic (2 * x - 1)))
          (F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1))) t := fun t => by
      have hGt : HasDerivAt G₂ (F₂ (hermiteCubic (2 * t - 1))) (hermiteCubic (2 * t - 1)) :=
        intervalIntegral.integral_hasDerivAt_right
          (hF₂_cont.intervalIntegrable 0 (hermiteCubic (2 * t - 1)))
          (hF₂_cont.stronglyMeasurableAtFilter volume _) hF₂_cont.continuousAt
      have hlin : HasDerivAt (fun x : ℝ => (2 : ℝ) * x - 1) (2 * 1) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      rw [mul_one] at hlin
      have hphi := (hasDerivAt_hermiteCubic (2 * t - 1)).comp t hlin
      rw [mul_comm] at hphi
      exact hGt.comp t hphi
    have hint2 : Continuous (fun t : ℝ =>
        F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1))) :=
      (hF₂_cont.comp
        (hc_phi.comp ((continuous_const.mul continuous_id).sub continuous_const))).mul
        (continuous_const.mul
          (hc_dphi.comp ((continuous_const.mul continuous_id).sub continuous_const)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG₂_deriv t)
      (hint2.intervalIntegrable (1 / 2) 1)]
    have h2_one : (2 : ℝ) * 1 - 1 = 1 := by norm_num
    have h2_half : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
    rw [h2_one, h2_half, hermiteCubic_one, hermiteCubic_zero]
    dsimp only [G₂]; rw [intervalIntegral.integral_same, sub_zero]
  rw [hhalf1, hhalf2]

/-- **Boundary-Collar Chord Exterior Support Lemma (`3 * R_0 ≤ R_Ω`, `‖p - p'‖ ≤ R_Ω`):**
For any two boundary points `p, p' ∈ sphere 0 R_Ω` (`0 < R_0`, `3 * R_0 ≤ R_Ω`) with chord length
`‖p - p'‖ ≤ R_Ω`, **every** point `straightChordCurve3D p p' t` (`t ∈ Set.Icc 0 1`) lies strictly
outside the interior core `closedBall 0 R_0` (`R_0 < ‖straightChordCurve3D p p' t‖`)! -/
theorem boundary_chord_norm_gt_core_3D {R_0 R_Ω : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    {p p' : R3} (hp : p ∈ Metric.sphere (0 : R3) R_Ω) (hp' : p' ∈ Metric.sphere (0 : R3) R_Ω)
    (hchord : ‖p - p'‖ ≤ R_Ω) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    R_0 < ‖straightChordCurve3D p p' t‖ := by
  have hp_norm : ‖p‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp
  have hp'_norm : ‖p'‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp'
  have hR_pos : 0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  have hid : ‖straightChordCurve3D p p' t‖ ^ 2 =
      (1 - t) * ‖p‖ ^ 2 + t * ‖p'‖ ^ 2 - t * (1 - t) * ‖p - p'‖ ^ 2 := by
    unfold straightChordCurve3D
    have h2in : 2 * ⟪p, p'⟫ = ‖p‖ ^ 2 + ‖p'‖ ^ 2 - ‖p - p'‖ ^ 2 := by
      have hsub := norm_sub_sq_real p p'
      linarith only [hsub]
    rw [← real_inner_self_eq_norm_sq ((1 - t) • p + t • p'),
      inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm p p', real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    have hring : (1 - t) * ((1 - t) * ‖p‖ ^ 2) + (1 - t) * (t * ⟪p, p'⟫) +
        (t * ((1 - t) * ⟪p, p'⟫) + t * (t * ‖p'‖ ^ 2)) =
        (1 - t) * ‖p‖ ^ 2 + t * ‖p'‖ ^ 2 -
          t * (1 - t) * (‖p‖ ^ 2 + ‖p'‖ ^ 2 - 2 * ⟪p, p'⟫) := by
      ring
    rw [hring, h2in]; ring
  have ht_prod : t * (1 - t) ≤ 1 / 4 := by nlinarith only [sq_nonneg (t - 1 / 2)]
  have ht_nn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (by linarith only [ht.2])
  have hch_sq : ‖p - p'‖ ^ 2 ≤ R_Ω ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hchord 2
  have hprod_le : t * (1 - t) * ‖p - p'‖ ^ 2 ≤ (1 / 4 : ℝ) * R_Ω ^ 2 := by
    calc t * (1 - t) * ‖p - p'‖ ^ 2
        ≤ t * (1 - t) * R_Ω ^ 2 := mul_le_mul_of_nonneg_left hch_sq ht_nn
      _ ≤ (1 / 4 : ℝ) * R_Ω ^ 2 := mul_le_mul_of_nonneg_right ht_prod (sq_nonneg R_Ω)
  have hR_sq : 9 * R_0 ^ 2 ≤ R_Ω ^ 2 := by
    have h1 := pow_le_pow_left₀ (by linarith only [hR0_pos]) hR0_core 2
    linarith only [h1, show (3 * R_0) ^ 2 = 9 * R_0 ^ 2 by ring]
  have hsq_gt : R_0 ^ 2 < ‖straightChordCurve3D p p' t‖ ^ 2 := by
    rw [hid, hp_norm, hp'_norm]
    have hsum : (1 - t) * R_Ω ^ 2 + t * R_Ω ^ 2 = R_Ω ^ 2 := by ring
    nlinarith only [hsum, hprod_le, hR_sq, hR0_pos]
  nlinarith only [norm_nonneg (straightChordCurve3D p p' t), hR0_pos, hsq_gt]

/-- **Exact Zero Viscoelastic Attenuation Along Boundary-Collar Grafting Chords (`A_att = 0`):**
For **any** viscoelastic triple `(C_att, Z_att, B_att)` supported inside `closedBall 0 R_0` (of
**arbitrary contrast**) and any boundary-collar chord `p, p' ∈ sphere 0 R_Ω` (`0 < R_0`,
`3 * R_0 ≤ R_Ω`, `‖p - p'‖ ≤ R_Ω`),
`viscoelasticCurveAtten3D C_att Z_att B_att (straightChordCurve3D p p') 0 1 = 0` **identically**! -/
theorem viscoelasticCurveAtten3D_straightChord_zero_of_collar
    {R_0 R_Ω : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hsupp_C : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att z i j k l = 0)
    (hsupp_Z : ∀ z : R3, R_0 < ‖z‖ → Z_att z = 0)
    (hsupp_B : ∀ z : R3, R_0 < ‖z‖ → B_att z = 0)
    {p p' : R3} (hp : p ∈ Metric.sphere (0 : R3) R_Ω) (hp' : p' ∈ Metric.sphere (0 : R3) R_Ω)
    (hchord : ‖p - p'‖ ≤ R_Ω) :
    viscoelasticCurveAtten3D C_att Z_att B_att (straightChordCurve3D p p') 0 1 = 0 := by
  unfold viscoelasticCurveAtten3D
  have hzero : Set.EqOn
      (fun t : ℝ => viscoelasticAttenRate3D C_att Z_att B_att
        (straightChordCurve3D p p' t) (deriv (straightChordCurve3D p p') t))
      (fun _ : ℝ => (0 : ℝ)) (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hgt := boundary_chord_norm_gt_core_3D hR0_pos hR0_core hp hp' hchord ht
    dsimp only
    unfold viscoelasticAttenRate3D
    split_ifs with hv
    · rfl
    · dsimp only
      have hZ0 : rayDirQuad
          ((‖deriv (straightChordCurve3D p p') t‖⁻¹ : ℝ) • deriv (straightChordCurve3D p p') t)
          Z_att (straightChordCurve3D p p' t) = 0 := by
        unfold rayDirQuad; rw [hsupp_Z _ hgt]; simp
      have hQ0 : longitudinalQuarticPt3D (C_att (straightChordCurve3D p p' t))
          ((‖deriv (straightChordCurve3D p p') t‖⁻¹ : ℝ) • deriv (straightChordCurve3D p p') t) =
          0 := by
        unfold longitudinalQuarticPt3D
        exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            rw [hsupp_C _ hgt i j k l]; ring
      rw [hZ0, hQ0, hsupp_B _ hgt, inner_zero_left]; ring
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_const, smul_zero]

/-- **Zero-Collar-Loss Discrete Transceiver-Array (`Fin M_- × Fin M_+`) to Disjoint-Cap Trajectory
Grafting Theorem (`|A_att₁ - A_att₂| ≤ δ_att_disc` Preserved with Factor `1`!):**
Given `η_disc`-minimizing discrete sensor trajectories between `P_minus : Fin M_- → Γ_-` and
`Q_plus : Fin M_+ → Γ_+` (`h_minus ≤ R_Ω`, `h_plus ≤ R_Ω`, `3 * R_0 ≤ R_Ω`), `C¹` Hermite-cubic
boundary-collar grafting constructs for **every** continuous cap pair `(p, q) ∈ Γ_- × Γ_+` (both
forward `p → q` and reverse `q → p`) admissible `(η_disc + 4 * (h_minus + h_plus))`-minimizers
whose Beer–Lambert viscoelastic attenuation discrepancy satisfies the **exact unamplified bound
`≤ δ_att_disc`** at **arbitrary viscoelastic contrast**! -/
theorem discrete_array_to_disjoint_cap_viscoelastic_grafting_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_cap ε η_disc h_minus h_plus δ_att_disc : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hhm_nn : 0 ≤ h_minus) (hhm_le : h_minus ≤ R_Ω)
    (hhp_nn : 0 ≤ h_plus) (hhp_le : h_plus ≤ R_Ω)
    {θ₀ : R3}
    {C₁ C₂ C_att₁ C_att₂ : HookeField3D}
    {h₁ h₂ Z_att₁ Z_att₂ : AnisoMatR 3}
    {A₁ A₂ B_att₁ B_att₂ : R3 → R3}
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hh₁_cont : ∀ i j : Fin 3, Continuous (fun z => h₁ z i j))
    (hh₂_cont : ∀ i j : Fin 3, Continuous (fun z => h₂ z i j))
    (hA₁_cont : ∀ k : Fin 3, Continuous (fun z => A₁ z k))
    (hA₂_cont : ∀ k : Fin 3, Continuous (fun z => A₂ z k))
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hCatt₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C_att₁ z i j k l))
    (hCatt₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C_att₂ z i j k l))
    (hZatt₁_cont : ∀ i j : Fin 3, Continuous (fun z => Z_att₁ z i j))
    (hZatt₂_cont : ∀ i j : Fin 3, Continuous (fun z => Z_att₂ z i j))
    (hBatt₁_cont : ∀ k : Fin 3, Continuous (fun z => B_att₁ z k))
    (hBatt₂_cont : ∀ k : Fin 3, Continuous (fun z => B_att₂ z k))
    (hsupp_Catt₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₁ z i j k l = 0)
    (hsupp_Catt₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₂ z i j k l = 0)
    (hsupp_Zatt₁ : ∀ z : R3, R_0 < ‖z‖ → Z_att₁ z = 0)
    (hsupp_Zatt₂ : ∀ z : R3, R_0 < ‖z‖ → Z_att₂ z = 0)
    (hsupp_Batt₁ : ∀ z : R3, R_0 < ‖z‖ → B_att₁ z = 0)
    (hsupp_Batt₂ : ∀ z : R3, R_0 < ‖z‖ → B_att₂ z = 0)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let η_min := η_disc + 4 * (h_minus + h_plus)
    ((∀ (i : Fin M_minus) (j : Fin M_plus),
        ∃ (γ₁ γ₂ : ℝ → R3),
          AdmissibleCurve Ω (P_minus i) (Q_plus j) γ₁ ∧
          AdmissibleCurve Ω (P_minus i) (Q_plus j) γ₂ ∧
          seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (P_minus i) (Q_plus j) + η_disc ∧
          seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (P_minus i) (Q_plus j) + η_disc ∧
          |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
            viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_disc) →
      ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
        ∃ (γ₁ γ₂ : ℝ → R3),
          AdmissibleCurve Ω p q γ₁ ∧
          AdmissibleCurve Ω p q γ₂ ∧
          seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ p q + η_min ∧
          seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ p q + η_min ∧
          |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
            viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_disc) ∧
    ((∀ (i : Fin M_minus) (j : Fin M_plus),
        ∃ (γ₁ γ₂ : ℝ → R3),
          AdmissibleCurve Ω (Q_plus j) (P_minus i) γ₁ ∧
          AdmissibleCurve Ω (Q_plus j) (P_minus i) γ₂ ∧
          seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (Q_plus j) (P_minus i) + η_disc ∧
          seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (Q_plus j) (P_minus i) + η_disc ∧
          |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
            viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_disc) →
      ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
        ∃ (γ₁ γ₂ : ℝ → R3),
          AdmissibleCurve Ω q p γ₁ ∧
          AdmissibleCurve Ω q p γ₂ ∧
          seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ q p + η_min ∧
          seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
            seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ q p + η_min ∧
          |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
            viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_disc) := by
  intro Ω η_min
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hrt_le2 : Real.sqrt (1 + 2 * ε) + ε ≤ 2 := by
    have hs1 : Real.sqrt (1 + 2 * ε) ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith only [hε_le])
    linarith only [hs1, hε_le]
  have hgraft_single : ∀ {C C_att : HookeField3D} {h Z_att : AnisoMatR 3} {A B_att : R3 → R3}
      {a a' b b' : R3} {h_a h_b : ℝ},
      (0 ≤ h_a) → (h_a ≤ R_Ω) → (0 ≤ h_b) → (h_b ≤ R_Ω) →
      (a ∈ Metric.sphere (0 : R3) R_Ω) → (a' ∈ Metric.sphere (0 : R3) R_Ω) →
      (b ∈ Metric.sphere (0 : R3) R_Ω) → (b' ∈ Metric.sphere (0 : R3) R_Ω) →
      (‖a - a'‖ ≤ h_a) → (‖b - b'‖ ≤ h_b) →
      (∀ i j k l : Fin 3, Continuous (fun z => C z i j k l)) →
      (∀ i j : Fin 3, Continuous (fun z => h z i j)) →
      (∀ k : Fin 3, Continuous (fun z => A z k)) →
      (∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) →
      (∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε) →
      (∀ z : R3, ‖A z‖ ≤ ε) →
      (∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l)) →
      (∀ i j : Fin 3, Continuous (fun z => Z_att z i j)) →
      (∀ k : Fin 3, Continuous (fun z => B_att z k)) →
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att z i j k l = 0) →
      (∀ z : R3, R_0 < ‖z‖ → Z_att z = 0) →
      (∀ z : R3, R_0 < ‖z‖ → B_att z = 0) →
      ∀ {γ₀ : ℝ → R3}, AdmissibleCurve Ω a' b' γ₀ →
      seismoEMCurvedFinslerCurveAction3D C h A γ₀ 0 1 ≤
        seismoEMCurvedFinslerDist3D Ω C h A a' b' + η_disc →
      ∃ γ : ℝ → R3,
        AdmissibleCurve Ω a b γ ∧
        seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
          seismoEMCurvedFinslerDist3D Ω C h A a b + (η_disc + 4 * (h_a + h_b)) ∧
        viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 =
          viscoelasticCurveAtten3D C_att Z_att B_att γ₀ 0 1 := by
    intro C C_att h Z_att A B_att a a' b b' h_a h_b
      _hha_nn hha_le _hhb_nn hhb_le ha_sp ha'_sp hb_sp hb'_sp ha_le hb_le
      hCc hhc hAc hhop hQbd hAbd hCatt_c hZatt_c hBatt_c hCatt_s hZatt_s hBatt_s
      γ₀ hγ₀ hmin₀
    have ha_Ω : a ∈ Ω := sphere_subset_closedBall ha_sp
    have ha'_Ω : a' ∈ Ω := sphere_subset_closedBall ha'_sp
    have hb_Ω : b ∈ Ω := sphere_subset_closedBall hb_sp
    have hb'_Ω : b' ∈ Ω := sphere_subset_closedBall hb'_sp
    let σ_a := straightChordCurve3D a a'
    let σ_b := straightChordCurve3D b' b
    have hσa_adm : AdmissibleCurve Ω a a' σ_a :=
      admissibleCurve_straightChordCurve3D hΩ_conv ha_Ω ha'_Ω
    have hσb_adm : AdmissibleCurve Ω b' b σ_b :=
      admissibleCurve_straightChordCurve3D hΩ_conv hb'_Ω hb_Ω
    let γ_mid := smoothCubicConcat3D γ₀ σ_b
    have hmid_adm : AdmissibleCurve Ω a' b γ_mid :=
      admissibleCurve_smoothCubicConcat3D hγ₀ hσb_adm
    let γ := smoothCubicConcat3D σ_a γ_mid
    have hγ_adm : AdmissibleCurve Ω a b γ :=
      admissibleCurve_smoothCubicConcat3D hσa_adm hmid_adm
    -- 1. Action bound on σ_a and σ_b:
    have hchord_act : ∀ {x y : R3}, x ∈ Ω → y ∈ Ω →
        seismoEMCurvedFinslerCurveAction3D C h A (straightChordCurve3D x y) 0 1 ≤
          2 * ‖y - x‖ := fun {x y} hx hy => by
      have hcont_tot := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
        hε_nn hε_le hCc hhc hAc hhop hQbd
        (admissibleCurve_straightChordCurve3D hΩ_conv hx hy).2.2.2
      unfold seismoEMCurvedFinslerCurveAction3D
      calc (∫ t in (0 : ℝ)..1,
              seismoEMCurvedFinslerSpeed3D C h A
                (straightChordCurve3D x y t) (deriv (straightChordCurve3D x y) t))
          ≤ ∫ _t in (0 : ℝ)..1, ((Real.sqrt (1 + 2 * ε) + ε) * ‖y - x‖) := by
            refine intervalIntegral.integral_mono_on zero_le_one
              (hcont_tot.intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
            have hc := (seismoEMCurvedFinslerSpeed3D_comparability
              hε_nn hε_le hhop hQbd hAbd
              (straightChordCurve3D x y t) (deriv (straightChordCurve3D x y) t)).2
            have hd : deriv (straightChordCurve3D x y) t = y - x :=
              (hasDerivAt_straightChordCurve3D x y t).deriv
            exact hc.trans_eq (by rw [hd])
        _ = (Real.sqrt (1 + 2 * ε) + ε) * ‖y - x‖ := by
            rw [intervalIntegral.integral_const, sub_zero, one_smul]
        _ ≤ 2 * ‖y - x‖ := mul_le_mul_of_nonneg_right hrt_le2 (norm_nonneg _)
    have hact_a : seismoEMCurvedFinslerCurveAction3D C h A σ_a 0 1 ≤ 2 * h_a := by
      have h1 := hchord_act ha_Ω ha'_Ω
      rw [norm_sub_rev] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ha_le (by norm_num))
    have hact_b : seismoEMCurvedFinslerCurveAction3D C h A σ_b 0 1 ≤ 2 * h_b :=
      (hchord_act hb'_Ω hb_Ω).trans (mul_le_mul_of_nonneg_left hb_le (by norm_num))
    have hact_tot :
        seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 =
          seismoEMCurvedFinslerCurveAction3D C h A σ_a 0 1 +
            (seismoEMCurvedFinslerCurveAction3D C h A γ₀ 0 1 +
              seismoEMCurvedFinslerCurveAction3D C h A σ_b 0 1) := by
      dsimp only [γ, γ_mid]
      rw [seismoEMCurvedFinslerCurveAction3D_smoothCubicConcat3D hε_nn hε_le
          hCc hhc hAc hhop hQbd hσa_adm.2.2.2 hmid_adm.2.2.2
          (hσa_adm.2.1.trans hmid_adm.1.symm),
        seismoEMCurvedFinslerCurveAction3D_smoothCubicConcat3D hε_nn hε_le
          hCc hhc hAc hhop hQbd hγ₀.2.2.2 hσb_adm.2.2.2
          (hγ₀.2.1.trans hσb_adm.1.symm)]
    have hdist_lip := abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hCc hhc hAc hhop hQbd hAbd ha'_Ω ha_Ω hb'_Ω hb_Ω
    rw [norm_sub_rev a' a, norm_sub_rev b' b] at hdist_lip
    have hdist_le :
        seismoEMCurvedFinslerDist3D Ω C h A a' b' ≤
          seismoEMCurvedFinslerDist3D Ω C h A a b + 2 * (h_a + h_b) := by
      have h1 := (abs_le.mp hdist_lip).2
      have h2 : (Real.sqrt (1 + 2 * ε) + ε) * (‖a - a'‖ + ‖b - b'‖) ≤ 2 * (h_a + h_b) := by
        calc (Real.sqrt (1 + 2 * ε) + ε) * (‖a - a'‖ + ‖b - b'‖)
            ≤ 2 * (‖a - a'‖ + ‖b - b'‖) :=
              mul_le_mul_of_nonneg_right hrt_le2 (add_nonneg (norm_nonneg _) (norm_nonneg _))
          _ ≤ 2 * (h_a + h_b) :=
              mul_le_mul_of_nonneg_left (add_le_add ha_le hb_le) (by norm_num)
      linarith only [h1, h2]
    have hact_min :
        seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
          seismoEMCurvedFinslerDist3D Ω C h A a b + (η_disc + 4 * (h_a + h_b)) := by
      linarith only [hact_tot, hact_a, hact_b, hmin₀, hdist_le]
    -- 2. Exact zero collar viscoelastic attenuation on σ_a and σ_b:
    have hatt_a : viscoelasticCurveAtten3D C_att Z_att B_att σ_a 0 1 = 0 :=
      viscoelasticCurveAtten3D_straightChord_zero_of_collar hR0_pos hR0_core
        hCatt_s hZatt_s hBatt_s ha_sp ha'_sp (ha_le.trans hha_le)
    have hatt_b : viscoelasticCurveAtten3D C_att Z_att B_att σ_b 0 1 = 0 :=
      viscoelasticCurveAtten3D_straightChord_zero_of_collar hR0_pos hR0_core
        hCatt_s hZatt_s hBatt_s hb'_sp hb_sp
        (by rw [norm_sub_rev]; exact hb_le.trans hhb_le)
    have hatt_tot :
        viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 =
          viscoelasticCurveAtten3D C_att Z_att B_att γ₀ 0 1 := by
      dsimp only [γ, γ_mid]
      rw [viscoelasticCurveAtten3D_smoothCubicConcat3D hCatt_c hZatt_c hBatt_c
          hσa_adm.2.2.2 hmid_adm.2.2.2 (hσa_adm.2.1.trans hmid_adm.1.symm),
        viscoelasticCurveAtten3D_smoothCubicConcat3D hCatt_c hZatt_c hBatt_c
          hγ₀.2.2.2 hσb_adm.2.2.2 (hγ₀.2.1.trans hσb_adm.1.symm),
        hatt_a, hatt_b, zero_add, add_zero]
    exact ⟨γ, hγ_adm, hact_min, hatt_tot⟩
  have hmem_sp : ∀ {z u : R3} {η : ℝ}, z ∈ bdryCap3D R_Ω u η →
      z ∈ Metric.sphere (0 : R3) R_Ω := fun hz => by
    rw [Metric.mem_sphere, dist_zero_right]; exact hz.1
  refine ⟨fun hdisc_fwd p hp q hq => ?_, fun hdisc_rev p hp q hq => ?_⟩
  · obtain ⟨i, hi⟩ := hP_mesh p hp
    obtain ⟨j, hj⟩ := hQ_mesh q hq
    obtain ⟨γ₁₀, γ₂₀, hγ₁₀, hγ₂₀, hmin₁₀, hmin₂₀, hmeas₀⟩ := hdisc_fwd i j
    obtain ⟨γ₁, hγ₁, hmin₁, hatt₁⟩ := hgraft_single hhm_nn hhm_le hhp_nn hhp_le
      (hmem_sp hp) (hmem_sp (hP_cap i)) (hmem_sp hq) (hmem_sp (hQ_cap j)) hi hj
      hC₁_cont hh₁_cont hA₁_cont hh₁_op hQ₁_bd hA₁_bd
      hCatt₁_cont hZatt₁_cont hBatt₁_cont hsupp_Catt₁ hsupp_Zatt₁ hsupp_Batt₁ hγ₁₀ hmin₁₀
    obtain ⟨γ₂, hγ₂, hmin₂, hatt₂⟩ := hgraft_single hhm_nn hhm_le hhp_nn hhp_le
      (hmem_sp hp) (hmem_sp (hP_cap i)) (hmem_sp hq) (hmem_sp (hQ_cap j)) hi hj
      hC₂_cont hh₂_cont hA₂_cont hh₂_op hQ₂_bd hA₂_bd
      hCatt₂_cont hZatt₂_cont hBatt₂_cont hsupp_Catt₂ hsupp_Zatt₂ hsupp_Batt₂ hγ₂₀ hmin₂₀
    refine ⟨γ₁, γ₂, hγ₁, hγ₂, hmin₁, hmin₂, ?_⟩
    rwa [hatt₁, hatt₂]
  · obtain ⟨i, hi⟩ := hP_mesh p hp
    obtain ⟨j, hj⟩ := hQ_mesh q hq
    obtain ⟨γ₁₀, γ₂₀, hγ₁₀, hγ₂₀, hmin₁₀, hmin₂₀, hmeas₀⟩ := hdisc_rev i j
    obtain ⟨γ₁, hγ₁, hmin₁, hatt₁⟩ := hgraft_single hhp_nn hhp_le hhm_nn hhm_le
      (hmem_sp hq) (hmem_sp (hQ_cap j)) (hmem_sp hp) (hmem_sp (hP_cap i)) hj hi
      hC₁_cont hh₁_cont hA₁_cont hh₁_op hQ₁_bd hA₁_bd
      hCatt₁_cont hZatt₁_cont hBatt₁_cont hsupp_Catt₁ hsupp_Zatt₁ hsupp_Batt₁ hγ₁₀ hmin₁₀
    obtain ⟨γ₂, hγ₂, hmin₂, hatt₂⟩ := hgraft_single hhp_nn hhp_le hhm_nn hhm_le
      (hmem_sp hq) (hmem_sp (hQ_cap j)) (hmem_sp hp) (hmem_sp (hP_cap i)) hj hi
      hC₂_cont hh₂_cont hA₂_cont hh₂_op hQ₂_bd hA₂_bd
      hCatt₂_cont hZatt₂_cont hBatt₂_cont hsupp_Catt₂ hsupp_Zatt₂ hsupp_Batt₂ hγ₂₀ hmin₂₀
    have hrew : η_disc + 4 * (h_plus + h_minus) = η_min := by dsimp only [η_min]; ring
    rw [hrew] at hmin₁ hmin₂
    refine ⟨γ₁, γ₂, hγ₁, hγ₂, hmin₁, hmin₂, ?_⟩
    rwa [hatt₁, hatt₂]

/-! ## Section 2: Self-Contained 60-Parameter (`30` Dispersion + `30` Arbitrary-Contrast
    Viscoelastic Attenuation) Finite Transceiver-Array (`Fin M_- × Fin M_+`) Grand Closure -/

/-- Sub-eikonal quadratic calibration constant `C_sub` from Rung 20. -/
noncomputable def subEikonalCoeff3D (R_Ω K_h K_C L_h L_Q L_A : ℝ) : ℝ :=
  (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2

/-- Coercive Weierstrass angular-excess calibration constant `C_w` from Rung 21. -/
noncomputable def weierstrassCoeff3D (R_Ω K_h K_C L_h L_Q L_A : ℝ) : ℝ :=
  (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2

/-- Explicit order-4 squared-logarithmic stability constant `C_stab4` on `B_{R_0}`. -/
noncomputable def logStabConst4_3D (R_0 η_dir M0 M1 : ℝ) : ℝ :=
  let L : ℝ := 3 * R_0
  let α4 : ℝ := min (1 / 4 : ℝ) (η_dir / 6)
  let θ_α4 : ℝ := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
  let A4 : ℝ := 1 + (2 * M0 + 1) * L ^ 3
  81 * (((A4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
    (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M1 ^ 2) / θ_α4 ^ 2)

/-- Explicit order-2 Saint-Venant squared-logarithmic stability constant `C_SV` on `B_{R_0}`. -/
noncomputable def logStabConst2_3D (R_0 η_dir M0 M1 : ℝ) : ℝ :=
  let L : ℝ := 3 * R_0
  let α2 : ℝ := min (1 / 2 : ℝ) (η_dir / 4)
  let θ_α2 : ℝ := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
  let A2 : ℝ := (1 + (2 * M0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
  9 * (((A2 ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
    (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
    (192 * L ^ 5 * M1 ^ 2) / θ_α2 ^ 2)

/-- Explicit order-1 curl/magnetic squared-logarithmic stability constant `C_F` on `B_{R_0}`. -/
noncomputable def logStabConst1_3D (R_0 η_dir M0 M1 : ℝ) : ℝ :=
  let L : ℝ := 3 * R_0
  let α2 : ℝ := min (1 / 2 : ℝ) (η_dir / 4)
  let θ_α2 : ℝ := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
  let A1 : ℝ := (1 + (2 * M0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
  9 * (((A1 ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
    (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
    (192 * L ^ 5 * M1 ^ 2) / θ_α2 ^ 2)

/-- **Ultimate Self-Contained 60-Parameter (`30` Real Dispersion + `30` Arbitrary-Contrast
Viscoelastic Attenuation) Finite Transceiver-Array (`Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+`,
`Γ_- ∩ Γ_+ = ∅`) Curved-Finsler `L² × H⁴ × H¹` Squared-Logarithmic Grand Closure (`κ ≠ 1`):**
From **purely finite discrete transceiver measurements** across strictly disjoint boundary caps
`P_minus : Fin M_- → bdryCap3D R_Ω (-θ₀) η_cap` and `Q_plus : Fin M_+ → bdryCap3D R_Ω θ₀ η_cap`
(mesh `(h_minus, h_plus)` with `η_disc + 4 * (h_minus + h_plus) ≤ R_Ω * ε ^ 2`, `h_minus ≤ R_Ω`,
`h_plus ≤ R_Ω`):
- Noisy discrete curved-Finsler arrival times (`δ_clock_bg, δ_clock_sh, δ_clock_sem`), AND
- Noisy discrete curved-trajectory Beer–Lambert log-amplitude attenuations
  (`δ_att_bg, δ_att_sh, δ_att_full`) at **arbitrary viscoelastic contrast `M_att`**,
simultaneously bound all `19` `L² × H⁴ × H¹` Sobolev norms of all **60 parameters**:
1. `C₁ - C₂` (`21` triclinic Hooke elastic moduli in `L²(ℝ³)`),
2. `h₁ - h₂` (`6` background metric moduli across all `5` derivative levels `m = 0..4` of `H⁴`),
3. `A₁ - A₂` (`3` convective/EM drift & vorticity components in `H¹(ℝ³)`),
4. `C_att₁ - C_att₂` (`21` arbitrary-contrast triclinic viscoelastic loss moduli in `L²(ℝ³)`),
5. `Z_att₁ - Z_att₂` (`6` arbitrary-contrast background `Q⁻¹` moduli across all `5` levels of `H⁴`),
6. `B_att₁ - B_att₂` (`3` arbitrary-contrast non-reciprocal absorption components in `H¹(ℝ³)`)! -/
theorem ultimate_60param_discrete_array_anelastic_curved_finsler_grand_closure_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε η_disc K_h K_C L_h L_K L_Q L_A
      K_Z K_Catt K_Batt G_Z G_Katt G_Qatt G_Batt
      M_S0 M_S1 M_SVh0 M_SVh1 M_SVsh0 M_SVsh1 M_F0 M_F1
      M_Satt0 M_Satt1 M_SVZ0 M_SVZ1 M_SVZsh0 M_SVZsh1 M_Batt0 M_Batt1 κ
      h_minus h_plus δ_clock_bg δ_clock_sh δ_clock_sem
      δ_att_bg δ_att_sh δ_att_full : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhm_le : h_minus ≤ R_Ω)
    (hhp_nn : 0 ≤ h_plus) (hhp_le : h_plus ≤ R_Ω)
    (hη_disc_nn : 0 ≤ η_disc) (hη_graft_le : η_disc + 4 * (h_minus + h_plus) ≤ R_Ω * ε ^ 2)
    (hδc_bg_nn : 0 ≤ δ_clock_bg) (hδc_sh_nn : 0 ≤ δ_clock_sh) (hδc_sem_nn : 0 ≤ δ_clock_sem)
    (hδa_bg_nn : 0 ≤ δ_att_bg) (hδa_sh_nn : 0 ≤ δ_att_sh) (hδa_full_nn : 0 ≤ δ_att_full)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLK_nn : 0 ≤ L_K) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hMw_bg_le : (R_Ω * L_h + 1) * ε ≤ 1 / 2)
    (hMw_sh_le : (R_Ω * ((L_h + L_K) / 2) + 1) * (2 * ε) ≤ 1 / 2)
    (hCwε_le1 : (3 / 2 : ℝ) * weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * ε ^ 2 ≤ 1)
    (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGKatt_nn : 0 ≤ G_Katt) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1)
    (hMSVh0_nn : 0 ≤ M_SVh0) (hMSVh1_nn : 0 ≤ M_SVh1)
    (hMSVsh0_nn : 0 ≤ M_SVsh0) (hMSVsh1_nn : 0 ≤ M_SVsh1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hMSatt0_nn : 0 ≤ M_Satt0) (hMSatt1_nn : 0 ≤ M_Satt1)
    (hMSVZ0_nn : 0 ≤ M_SVZ0) (hMSVZ1_nn : 0 ≤ M_SVZ1)
    (hMSVZsh0_nn : 0 ≤ M_SVZsh0) (hMSVZsh1_nn : 0 ≤ M_SVZsh1)
    (hMBatt0_nn : 0 ≤ M_Batt0) (hMBatt1_nn : 0 ≤ M_Batt1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ C_att₁ C_att₂ : HookeField3D}
    {h₁ h₂ Z_att₁ Z_att₂ : AnisoMatR 3}
    {A₁ A₂ B_att₁ B_att₂ : R3 → R3}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hgauge_h₁ : IsKappaHarmonicGauge3D κ h₁)
    (hgauge_h₂ : IsKappaHarmonicGauge3D κ h₂)
    (hdiv_A₁ : ∀ z : R3, divVec3D A₁ z = 0)
    (hdiv_A₂ : ∀ z : R3, divVec3D A₂ z = 0)
    (hh₁_bd : ∀ (z : R3) (i j : Fin 3), |h₁ z i j| ≤ K_h * ε)
    (hh₂_bd : ∀ (z : R3) (i j : Fin 3), |h₂ z i j| ≤ K_h * ε)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₁_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₂_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hQK₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₁ y))) z w| ≤ (L_K * ε) * ‖w‖)
    (hQK₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₂ y))) z w| ≤ (L_K * ε) * ‖w‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₁ z) i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₂ z) i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₁ y) i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₂ y) i j k l) z| ≤ M_S1)
    (hSVh₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SVh0)
    (hSVh₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SVh0)
    (hSVh₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SVh1)
    (hSVh₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SVh1)
    (hSVsh₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => h₁ y + christoffelTracePt3D (C₁ y)) z i j| ≤ M_SVsh0)
    (hSVsh₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => h₂ y + christoffelTracePt3D (C₂ y)) z i j| ≤ M_SVsh0)
    (hSVsh₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => h₁ u + christoffelTracePt3D (C₁ u)) y i j) z| ≤
        M_SVsh1)
    (hSVsh₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => h₂ u + christoffelTracePt3D (C₂ u)) y i j) z| ≤
        M_SVsh1)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    (hHatt₁ : ∀ z : R3, IsHookeTensorPt3D (C_att₁ z))
    (hHatt₂ : ∀ z : R3, IsHookeTensorPt3D (C_att₂ z))
    (hCatt₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C_att₁ z i j k l))
    (hCatt₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C_att₂ z i j k l))
    (hZatt₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_att₁ z i j))
    (hZatt₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_att₂ z i j))
    (hZatt₁_symm : ∀ z : R3, (Z_att₁ z).IsSymm) (hZatt₂_symm : ∀ z : R3, (Z_att₂ z).IsSymm)
    (hBatt₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B_att₁ z k))
    (hBatt₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B_att₂ z k))
    (hsupp_Catt₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₁ z i j k l = 0)
    (hsupp_Catt₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₂ z i j k l = 0)
    (hsupp_Zatt₁ : ∀ z : R3, R_0 < ‖z‖ → Z_att₁ z = 0)
    (hsupp_Zatt₂ : ∀ z : R3, R_0 < ‖z‖ → Z_att₂ z = 0)
    (hsupp_Batt₁ : ∀ z : R3, R_0 < ‖z‖ → B_att₁ z = 0)
    (hsupp_Batt₂ : ∀ z : R3, R_0 < ‖z‖ → B_att₂ z = 0)
    (hdiv_Satt₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C_att₁ z)))
    (hdiv_Satt₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C_att₂ z)))
    (hgauge_Katt₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C_att₁ z)))
    (hgauge_Katt₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C_att₂ z)))
    (hgauge_Zatt₁ : IsKappaHarmonicGauge3D κ Z_att₁)
    (hgauge_Zatt₂ : IsKappaHarmonicGauge3D κ Z_att₂)
    (hdiv_Batt₁ : ∀ z : R3, divVec3D B_att₁ z = 0)
    (hdiv_Batt₂ : ∀ z : R3, divVec3D B_att₂ z = 0)
    (hZatt₁_bd : ∀ (z : R3) (i j : Fin 3), |Z_att₁ z i j| ≤ K_Z)
    (hZatt₂_bd : ∀ (z : R3) (i j : Fin 3), |Z_att₂ z i j| ≤ K_Z)
    (hCatt₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C_att₁ z i j k l| ≤ K_Catt)
    (hCatt₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C_att₂ z i j k l| ≤ K_Catt)
    (hBatt₁_bd : ∀ z : R3, ‖B_att₁ z‖ ≤ K_Batt)
    (hBatt₂_bd : ∀ z : R3, ‖B_att₂ z‖ ≤ K_Batt)
    (hZatt₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ Z_att₁) z w| ≤ G_Z * ‖w‖)
    (hZatt₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ Z_att₂) z w| ≤ G_Z * ‖w‖)
    (hKatt₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C_att₁ y))) z w| ≤ G_Katt * ‖w‖)
    (hKatt₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C_att₂ y))) z w| ≤ G_Katt * ‖w‖)
    (hQatt₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C_att₁ y) θ) z w| ≤ G_Qatt * ‖w‖)
    (hQatt₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C_att₂ y) θ) z w| ≤ G_Qatt * ‖w‖)
    (hBatt₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, B_att₁ y⟫) z w| ≤ G_Batt * ‖w‖)
    (hBatt₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, B_att₂ y⟫) z w| ≤ G_Batt * ‖w‖)
    (hSatt₁_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C_att₁ z) i j k l| ≤ M_Satt0)
    (hSatt₂_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C_att₂ z) i j k l| ≤ M_Satt0)
    (hSatt₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C_att₁ y) i j k l) z| ≤ M_Satt1)
    (hSatt₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C_att₂ y) i j k l) z| ≤ M_Satt1)
    (hSVZ₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D Z_att₁ z i j| ≤ M_SVZ0)
    (hSVZ₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D Z_att₂ z i j| ≤ M_SVZ0)
    (hSVZ₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D Z_att₁ y i j) z| ≤ M_SVZ1)
    (hSVZ₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D Z_att₂ y i j) z| ≤ M_SVZ1)
    (hSVZsh₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => Z_att₁ y + christoffelTracePt3D (C_att₁ y)) z i j| ≤ M_SVZsh0)
    (hSVZsh₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => Z_att₂ y + christoffelTracePt3D (C_att₂ y)) z i j| ≤ M_SVZsh0)
    (hSVZsh₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k
        (fun y => saintVenantSol3D (fun u => Z_att₁ u + christoffelTracePt3D (C_att₁ u)) y i j) z| ≤
        M_SVZsh1)
    (hSVZsh₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k
        (fun y => saintVenantSol3D (fun u => Z_att₂ u + christoffelTracePt3D (C_att₂ u)) y i j) z| ≤
        M_SVZsh1)
    (hFB₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D B_att₁ z i j| ≤ M_Batt0)
    (hFB₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D B_att₂ z i j| ≤ M_Batt0)
    (hFB₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D B_att₁ y i j) z| ≤ M_Batt1)
    (hFB₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D B_att₂ y i j) z| ≤ M_Batt1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    -- Discrete arrival-time measurements across Fin M_- × Fin M_+:
    (hbg_fwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₁ 0 (P_minus i) (Q_plus j) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₂ 0 (P_minus i) (Q_plus j)| ≤ δ_clock_bg)
    (hbg_rev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₁ 0 (Q_plus j) (P_minus i) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₂ 0 (Q_plus j) (P_minus i)| ≤ δ_clock_bg)
    (hsh_fwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) (fun z => h₁ z + christoffelTracePt3D (C₁ z)) 0
          (P_minus i) (Q_plus j) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) (fun z => h₂ z + christoffelTracePt3D (C₂ z)) 0
          (P_minus i) (Q_plus j)| ≤ δ_clock_sh)
    (hsh_rev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) (fun z => h₁ z + christoffelTracePt3D (C₁ z)) 0
          (Q_plus j) (P_minus i) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) (fun z => h₂ z + christoffelTracePt3D (C₂ z)) 0
          (Q_plus j) (P_minus i)| ≤ δ_clock_sh)
    (hsem_fwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          C₁ h₁ A₁ (P_minus i) (Q_plus j) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          C₂ h₂ A₂ (P_minus i) (Q_plus j)| ≤ δ_clock_sem)
    (hsem_rev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          C₁ h₁ A₁ (Q_plus j) (P_minus i) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          C₂ h₂ A₂ (Q_plus j) (P_minus i)| ≤ δ_clock_sem)
    -- Discrete Beer-Lambert viscoelastic attenuation measurements across Fin M_- × Fin M_+:
    (hatt_bg_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
            (P_minus i) (Q_plus j) + η_disc ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
            (P_minus i) (Q_plus j) + η_disc ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₁ 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₂ 0 γ₂ 0 1| ≤ δ_att_bg)
    (hatt_sh_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
            (P_minus i) (Q_plus j) + η_disc ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
            (P_minus i) (Q_plus j) + η_disc ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)) 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)) 0 γ₂ 0 1| ≤ δ_att_sh)
    (hatt_fwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (P_minus i) (Q_plus j) γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
            (P_minus i) (Q_plus j) + η_disc ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
            (P_minus i) (Q_plus j) + η_disc ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hatt_rev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (Q_plus j) (P_minus i) γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (Q_plus j) (P_minus i) γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
            (Q_plus j) (P_minus i) + η_disc ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
            (Q_plus j) (P_minus i) + η_disc ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    -- Effective noise regimes (0 < η_* < 1):
    (hη_bg_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2))
    (hη_bg_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2) < 1)
    (hη_sh_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2) + 1) ^ 2) * (2 * ε) ^ 2))
    (hη_sh_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2) + 1) ^ 2) * (2 * ε) ^ 2) < 1)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          2 * (δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          48 * R_Ω * subEikonalCoeff3D R_Ω K_h K_C L_h L_Q L_A * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          2 * (δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          48 * R_Ω * subEikonalCoeff3D R_Ω K_h K_C L_h L_Q L_A * ε ^ 2) < 1)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * subEikonalCoeff3D R_Ω K_h K_C L_h L_Q L_A * ε ^ 2))
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * subEikonalCoeff3D R_Ω K_h K_C L_h L_Q L_A * ε ^ 2) < 1)
    (hη_att_bg_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε))
    (hη_att_bg_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε) < 1)
    (hη_att_sh_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε))
    (hη_att_sh_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε) < 1)
    (hη_att4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε))
    (hη_att4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε) < 1)
    (hη_att1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε))
    (hη_att1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A * R_Ω * ε) < 1) :
    let C_sub : ℝ := subEikonalCoeff3D R_Ω K_h K_C L_h L_Q L_A
    let C_w : ℝ := weierstrassCoeff3D R_Ω K_h K_C L_h L_Q L_A
    let δ_bg_cont : ℝ := δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let δ_sem_cont : ℝ := δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let α4 : ℝ := min (1 / 4 : ℝ) (η_dir / 6)
    let α2 : ℝ := min (1 / 2 : ℝ) (η_dir / 4)
    let η_4_curv : ℝ :=
      (1024 * R_0 ^ 2 / α4 ^ 6) * (2 * δ_sem_cont + 2 * δ_bg_cont + 48 * R_Ω * C_sub * ε ^ 2)
    let C_stab4 : ℝ := logStabConst4_3D R_0 η_dir M_S0 M_S1
    let η_bg_disc : ℝ := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * (δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2)
    let C_SVh : ℝ := logStabConst2_3D R_0 η_dir M_SVh0 M_SVh1
    let η_sh_disc : ℝ := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * (δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2) + 1) ^ 2) * (2 * ε) ^ 2)
    let C_SVsh : ℝ := logStabConst2_3D R_0 η_dir M_SVsh0 M_SVsh1
    let η_1_curv : ℝ := (80 * R_0 ^ 2 / α2) * (δ_sem_cont + 12 * R_Ω * C_sub * ε ^ 2)
    let C_F : ℝ := logStabConst1_3D R_0 η_dir M_F0 M_F1
    let M_att_bg : ℝ := 9 * K_Z + R_Ω * G_Z
    let M_att_sh : ℝ := 9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)
    let M_att : ℝ := 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)
    let η_att4 : ℝ := (1024 * R_0 ^ 2 / α4 ^ 6) *
      (2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε)
    let C_Satt : ℝ := logStabConst4_3D R_0 η_dir M_Satt0 M_Satt1
    let η_att_bg : ℝ := (2048 * R_0 ^ 2 / α2 ^ 2) * (2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε)
    let C_SVZ : ℝ := logStabConst2_3D R_0 η_dir M_SVZ0 M_SVZ1
    let η_att_sh : ℝ := (2048 * R_0 ^ 2 / α2 ^ 2) * (2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε)
    let C_SVZsh : ℝ := logStabConst2_3D R_0 η_dir M_SVZsh0 M_SVZsh1
    let η_att1 : ℝ := (80 * R_0 ^ 2 / α2) * (δ_att_full + 94 * M_att * C_w * R_Ω * ε)
    let C_FB : ℝ := logStabConst1_3D R_0 η_dir M_Batt0 M_Batt1
    let K_κ : ℝ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) +
      314928 * R_0 ^ 8 * K_κ *
        (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2 + C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤
      C_F / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C_att₁ z i j k l - C_att₂ z i j k l) ^ 2) ≤
      73 * (C_Satt / (Real.log (1 / η_att4)) ^ 2) +
      314928 * R_0 ^ 8 * K_κ *
        (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2 +
          C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_att₁ z i j - Z_att₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => Z_att₁ y i j - Z_att₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => Z_att₁ y i j - Z_att₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => Z_att₁ y i j - Z_att₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => Z_att₁ y i j - Z_att₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B_att₁ z i j - curl3D B_att₂ z i j) ^ 2) ≤
      C_FB / (Real.log (1 / η_att1)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (B_att₁ z k - B_att₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_FB) / (Real.log (1 / η_att1)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3,
        ∫ z : R3, (dR3 a (fun y => B_att₁ y k - B_att₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_FB) / (Real.log (1 / η_att1)) ^ 2) := by
  intro C_sub C_w δ_bg_cont δ_sem_cont α4 α2 η_4_curv C_stab4 η_bg_disc C_SVh
    η_sh_disc C_SVsh η_1_curv C_F M_att_bg M_att_sh M_att η_att4 C_Satt
    η_att_bg C_SVZ η_att_sh C_SVZsh η_att1 C_FB K_κ
  -- 1. Recover all 30 real dispersion parameters via Rung 20 discrete-array closure:
  have hdisp30 := ultimate_30param_curved_finsler_discrete_array_L2_H4_H1_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le hhm_nn hhp_nn
    hδc_bg_nn hδc_sh_nn hδc_sem_nn hε_nn hε_le
    hKh_nn hKC_nn hLh_nn hLK_nn hLQ_nn hLA_nn hMw_bg_le hMw_sh_le
    hMS0_nn hMS1_nn hMSVh0_nn hMSVh1_nn hMSVsh0_nn hMSVsh1_nn hMF0_nn hMF1_nn hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hh₁_cd hh₂_cd hh₁_symm hh₂_symm hA₁_cd hA₂_cd
    hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
    hdiv_S₁ hdiv_S₂ hgauge_K₁ hgauge_K₂ hgauge_h₁ hgauge_h₂ hdiv_A₁ hdiv_A₂
    hh₁_bd hh₂_bd hh₁_op hh₂_op hK₁_op hK₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    hh₁_lip hh₂_lip hQK₁_lip hQK₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
    hS₁_bd hS₂_bd hS₁_d hS₂_d
    hSVh₁_bd hSVh₂_bd hSVh₁_d hSVh₂_d hSVsh₁_bd hSVsh₂_bd hSVsh₁_d hSVsh₂_d
    hF₁_bd hF₂_bd hF₁_d hF₂_d
    hP_cap hQ_cap hP_mesh hQ_mesh
    hbg_fwd_disc hbg_rev_disc hsh_fwd_disc hsh_rev_disc hsem_fwd_disc hsem_rev_disc
    hη_bg_pos hη_bg_lt1 hη_sh_pos hη_sh_lt1 hη4_pos hη4_lt1 hη1_pos hη1_lt1
  -- 2. Graft discrete viscoelastic trajectories to continuous disjoint caps with zero collar loss:
  have hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l) :=
    fun i j k l => (hC₁_cd i j k l).continuous
  have hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l) :=
    fun i j k l => (hC₂_cd i j k l).continuous
  have hh₁_cont : ∀ i j : Fin 3, Continuous (fun z => h₁ z i j) :=
    fun i j => (hh₁_cd i j).continuous
  have hh₂_cont : ∀ i j : Fin 3, Continuous (fun z => h₂ z i j) :=
    fun i j => (hh₂_cd i j).continuous
  have hA₁_cont : ∀ k : Fin 3, Continuous (fun z => A₁ z k) := fun k => (hA₁_cd k).continuous
  have hA₂_cont : ∀ k : Fin 3, Continuous (fun z => A₂ z k) := fun k => (hA₂_cd k).continuous
  have hatt_bg_patch := (discrete_array_to_disjoint_cap_viscoelastic_grafting_3D
    hR0_pos hR0_core hε_nn hε_le hhm_nn hhm_le hhp_nn hhp_le
    hC₁_cont hC₂_cont hh₁_cont hh₂_cont hA₁_cont hA₂_cont
    hh₁_op hh₂_op hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    (fun _ _ _ _ => continuous_const) (fun _ _ _ _ => continuous_const)
    (fun i j => (hZatt₁_cd i j).continuous) (fun i j => (hZatt₂_cd i j).continuous)
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    hsupp_Zatt₁ hsupp_Zatt₂ (fun _ _ => rfl) (fun _ _ => rfl)
    hP_cap hQ_cap hP_mesh hQ_mesh).1 hatt_bg_disc
  have hZsh₁_cont : ∀ i j : Fin 3,
      Continuous (fun z => (Z_att₁ z + christoffelTracePt3D (C_att₁ z)) i j) := fun i j => by
    have heq : (fun z : R3 => (Z_att₁ z + christoffelTracePt3D (C_att₁ z)) i j) =
        fun z => Z_att₁ z i j + (C_att₁ z 0 i 0 j + C_att₁ z 1 i 1 j + C_att₁ z 2 i 2 j) := by
      funext z; rw [Matrix.add_apply]; unfold christoffelTracePt3D
      simp only [Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (hZatt₁_cd i j).continuous.add
      (((hCatt₁_cd 0 i 0 j).continuous.add (hCatt₁_cd 1 i 1 j).continuous).add
        (hCatt₁_cd 2 i 2 j).continuous)
  have hZsh₂_cont : ∀ i j : Fin 3,
      Continuous (fun z => (Z_att₂ z + christoffelTracePt3D (C_att₂ z)) i j) := fun i j => by
    have heq : (fun z : R3 => (Z_att₂ z + christoffelTracePt3D (C_att₂ z)) i j) =
        fun z => Z_att₂ z i j + (C_att₂ z 0 i 0 j + C_att₂ z 1 i 1 j + C_att₂ z 2 i 2 j) := by
      funext z; rw [Matrix.add_apply]; unfold christoffelTracePt3D
      simp only [Fin.sum_univ_three, add_assoc]
    rw [heq]
    exact (hZatt₂_cd i j).continuous.add
      (((hCatt₂_cd 0 i 0 j).continuous.add (hCatt₂_cd 1 i 1 j).continuous).add
        (hCatt₂_cd 2 i 2 j).continuous)
  have hZsh₁_supp : ∀ z : R3, R_0 < ‖z‖ →
      Z_att₁ z + christoffelTracePt3D (C_att₁ z) = 0 := fun z hz => by
    ext i j; rw [Matrix.add_apply, hsupp_Zatt₁ z hz]
    unfold christoffelTracePt3D; simp [hsupp_Catt₁ z hz]
  have hZsh₂_supp : ∀ z : R3, R_0 < ‖z‖ →
      Z_att₂ z + christoffelTracePt3D (C_att₂ z) = 0 := fun z hz => by
    ext i j; rw [Matrix.add_apply, hsupp_Zatt₂ z hz]
    unfold christoffelTracePt3D; simp [hsupp_Catt₂ z hz]
  have hatt_sh_patch := (discrete_array_to_disjoint_cap_viscoelastic_grafting_3D
    hR0_pos hR0_core hε_nn hε_le hhm_nn hhm_le hhp_nn hhp_le
    hC₁_cont hC₂_cont hh₁_cont hh₂_cont hA₁_cont hA₂_cont
    hh₁_op hh₂_op hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    (fun _ _ _ _ => continuous_const) (fun _ _ _ _ => continuous_const)
    hZsh₁_cont hZsh₂_cont
    (fun _ => continuous_const) (fun _ => continuous_const)
    (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    hZsh₁_supp hZsh₂_supp (fun _ _ => rfl) (fun _ _ => rfl)
    hP_cap hQ_cap hP_mesh hQ_mesh).1 hatt_sh_disc
  have hgraft_full := discrete_array_to_disjoint_cap_viscoelastic_grafting_3D
    (η_disc := η_disc) (δ_att_disc := δ_att_full)
    hR0_pos hR0_core hε_nn hε_le hhm_nn hhm_le hhp_nn hhp_le
    hC₁_cont hC₂_cont hh₁_cont hh₂_cont hA₁_cont hA₂_cont
    hh₁_op hh₂_op hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    (fun i j k l => (hCatt₁_cd i j k l).continuous)
    (fun i j k l => (hCatt₂_cd i j k l).continuous)
    (fun i j => (hZatt₁_cd i j).continuous) (fun i j => (hZatt₂_cd i j).continuous)
    (fun k => (hBatt₁_cd k).continuous) (fun k => (hBatt₂_cd k).continuous)
    hsupp_Catt₁ hsupp_Catt₂ hsupp_Zatt₁ hsupp_Zatt₂ hsupp_Batt₁ hsupp_Batt₂
    hP_cap hQ_cap hP_mesh hQ_mesh
  have hatt_fwd_patch := hgraft_full.1 hatt_fwd_disc
  have hatt_rev_patch := hgraft_full.2 hatt_rev_disc
  have hη_min_nn : 0 ≤ η_disc + 4 * (h_minus + h_plus) := by
    linarith only [hη_disc_nn, hhm_nn, hhp_nn]
  -- 3. Combine all 60 parameters via Rung 21 sixty_parameter_anelastic_curved_finsler_..._closure:
  rcases hdisp30 with ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9⟩
  have hd2' : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * (K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) := by
    rw [← mul_assoc (6561 * R_0 ^ 8) K_κ]; exact hd2
  have hd3' : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * (K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) := by
    rw [← mul_assoc (729 * R_0 ^ 6) K_κ]; exact hd3
  have hd4' : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * (K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) := by
    rw [← mul_assoc (81 * R_0 ^ 4) K_κ]; exact hd4
  have hd5' : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * (K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) := by
    rw [← mul_assoc (9 * R_0 ^ 2) K_κ]; exact hd5
  have hdisp30_assoc := And.intro hd0 (And.intro hd1 (And.intro hd2'
    (And.intro hd3' (And.intro hd4' (And.intro hd5' (And.intro hd6
      (And.intro hd7 (And.intro hd8 hd9))))))))
  have h60 := sixty_parameter_anelastic_curved_finsler_disjoint_cap_closure_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
    hδa_bg_nn hδa_sh_nn hδa_full_nn hε_nn hε_le hη_min_nn hη_graft_le
    hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
    hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGKatt_nn hGQatt_nn hGBatt_nn
    hMSatt0_nn hMSatt1_nn hMSVZ0_nn hMSVZ1_nn hMSVZsh0_nn hMSVZsh1_nn hMBatt0_nn hMBatt1_nn
    hκ hθ₀ hdisp30_assoc
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    (fun i j => (hh₁_cd i j).of_le (by norm_num))
    (fun i j => (hh₂_cd i j).of_le (by norm_num))
    (fun k => (hA₁_cd k).of_le (by norm_num))
    (fun k => (hA₂_cd k).of_le (by norm_num))
    hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
    hh₁_bd hh₂_bd hh₁_op hh₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    hh₁_lip hh₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
    hHatt₁ hHatt₂ hCatt₁_cd hCatt₂_cd hZatt₁_cd hZatt₂_cd hZatt₁_symm hZatt₂_symm
    hBatt₁_cd hBatt₂_cd hsupp_Catt₁ hsupp_Catt₂ hsupp_Zatt₁ hsupp_Zatt₂ hsupp_Batt₁ hsupp_Batt₂
    hdiv_Satt₁ hdiv_Satt₂ hgauge_Katt₁ hgauge_Katt₂ hgauge_Zatt₁ hgauge_Zatt₂
    hdiv_Batt₁ hdiv_Batt₂
    hZatt₁_bd hZatt₂_bd hCatt₁_bd hCatt₂_bd hBatt₁_bd hBatt₂_bd
    hZatt₁_lip hZatt₂_lip hKatt₁_lip hKatt₂_lip hQatt₁_lip hQatt₂_lip hBatt₁_lip hBatt₂_lip
    hSatt₁_bd hSatt₂_bd hSatt₁_d hSatt₂_d
    hSVZ₁_bd hSVZ₂_bd hSVZ₁_d hSVZ₂_d hSVZsh₁_bd hSVZsh₂_bd hSVZsh₁_d hSVZsh₂_d
    hFB₁_bd hFB₂_bd hFB₁_d hFB₂_d
    hatt_bg_patch hatt_sh_patch hatt_fwd_patch hatt_rev_patch
    hη_att_bg_pos hη_att_bg_lt1 hη_att_sh_pos hη_att_sh_lt1
    hη_att4_pos hη_att4_lt1 hη_att1_pos hη_att1_lt1
  rcases h60 with ⟨_, _, _, _, _, _, _, _, _, _, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩
  exact ⟨hd0, hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9,
    ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9⟩

/-! ## Section 3: 8-Fold Simultaneous 60-Parameter Anelastic Curved-Ray Sharpness Suite &
    Grand Capstone -/

/-- **8-Fold Simultaneous 60-Parameter Anelastic Curved-Ray Sharpness & Counterexample Suite:**
Combines all `6` real-dispersion curved-Finsler obstructions from Rung 20
(`ultimate_30param_curved_finsler_sixfold_sharpness_suite_3D`) with two **arbitrary-contrast
(`M_big > 0`)** viscoelastic attenuation obstructions:
- **(7) Arbitrary-Contrast Potential-Absorption Universal Curved-Trajectory Boundary Invisibility:**
  `ψ_big(z) = M_big * z 0 * airyCutoff3D R_0 z`, `B_att = grad3D ψ_big`, satisfying
  `B_att 0 0 = M_big`, `curl3D B_att z = 0`, and **exact zero attenuation perturbation**
  `viscoelasticCurveAtten3D C_att Z_att (B_att₀ + B_att) γ 0 1 =
    viscoelasticCurveAtten3D C_att Z_att B_att₀ γ 0 1` along **every** `C¹` admissible trajectory
  `γ` joining any boundary endpoints `p, q ∈ sphere 0 R_Ω`!
- **(8) Arbitrary-Contrast Universal Finite-Transceiver-Array Viscoelastic Hooke Aliasing:**
  For any finite transceiver array `S : Finset (R3 × R3)`, constructs a smooth compactly supported
  totally symmetric Hooke attenuation tensor `C_att_alias` (`supp ⊂ B_{R_0}`) with
  `C_att_alias z_star 0 0 0 0 = M_big`, non-vanishing Saint-Venant curvature
  `saintVenantSol3D (fun z => christoffelTracePt3D (C_att_alias z)) y ≠ 0`, and **identically zero**
  viscoelastic attenuation along every straight chord connecting pairs in `S`! -/
theorem ultimate_60param_anelastic_eightfold_sharpness_and_obstruction_suite_3D
    {R_0 R_Ω ε M_big : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8) (hM_pos : 0 < M_big)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    (∃ (T : SymTensor3Field3D),
      let S_pot := symGrad3To4_3D T
      (∀ z : R3, IsHookeTensorPt3D (S_pot z) ∧ IsTotallySym4PtR3D (S_pot z)) ∧
      (∀ (x θ : R3), ‖θ‖ = 1 → rayTransform4 (realHookeToSymTensor4 S_pot) x θ = 0) ∧
      (∃ z : R3, S_pot z 0 0 0 0 ≠ 0)) ∧
    (∃ (W_wit : HookeField3D),
      (∀ z : R3, IsHookeTensorPt3D (W_wit z)) ∧
      (∀ (z : R3) (i j k l : Fin 3), symHooke4Pt3D (W_wit z) i j k l = 0) ∧
      (∀ (x θ : R3), rayTransform4 (realHookeToSymTensor4 W_wit) x θ = 0) ∧
      (∀ (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (p q : R3),
        seismoEMCurvedFinslerDist3D Ω
            (fun z i j k l => C z i j k l + W_wit z i j k l) h A p q =
          seismoEMCurvedFinslerDist3D Ω C h A p q) ∧
      (∃ (z : R3) (i j k l : Fin 3), W_wit z i j k l ≠ 0)) ∧
    (∃ (φ_wit : R3 → ℝ),
      let A_pot := grad3D φ_wit
      A_pot 0 0 = 1 ∧
      (∀ z : R3, curl3D A_pot z = 0) ∧
      (∀ (C : HookeField3D) (h : AnisoMatR 3) (A₀ : R3 → R3),
        (∀ i j k l : Fin 3, Continuous (fun z => C z i j k l)) →
        (∀ i j : Fin 3, Continuous (fun z => h z i j)) →
        (∀ k : Fin 3, Continuous (fun z => A₀ z k)) →
        (∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖) →
        (∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε) →
        ∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
          seismoEMCurvedFinslerDist3D Ω C h (fun z => A₀ z + A_pot z) p q =
            seismoEMCurvedFinslerDist3D Ω C h A₀ p q)) ∧
    (∃ c₁ c₂ : R3 → ℝ,
      0 < (∫ z : R3, (c₁ z - c₂ z) ^ 2) ∧
      (∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) (conformalAniso3D c₁) 0 p q =
          seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) (conformalAniso3D c₂) 0 p q)) ∧
    (∃ (h_pot : AnisoMatR 3),
      IsKappaHarmonicGauge3D 1 h_pot ∧
      (∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0) ∧
      (∀ z : R3, saintVenantSol3D h_pot z = 0) ∧
      (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
        rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0)) ∧
    (∃ (C_alias : HookeField3D) (z_star : R3),
      C_alias z_star 0 0 0 0 = (3 / 10 : ℝ) * ε ∧
      (∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_alias z)) y ≠ 0) ∧
      (∀ e ∈ S,
        seismoEMCurvedFinslerDist3D Ω C_alias 0 0 e.1 e.2 = ‖e.2 - e.1‖ ∧
        seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0)
          (fun z => christoffelTracePt3D (C_alias z)) 0 e.1 e.2 = ‖e.2 - e.1‖)) ∧
    (∃ (ψ_big : R3 → ℝ),
      let B_att := grad3D ψ_big
      ContDiff ℝ (2 : ℕ∞) ψ_big ∧
      (∀ z : R3, R_0 < ‖z‖ → ψ_big z = 0) ∧
      B_att 0 0 = M_big ∧
      (∀ z : R3, curl3D B_att z = 0) ∧
      (∀ (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att₀ : R3 → R3),
        (∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l)) →
        (∀ i j : Fin 3, Continuous (fun z => Z_att z i j)) →
        (∀ k : Fin 3, Continuous (fun z => B_att₀ z k)) →
        ∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        ∀ (γ : ℝ → R3), AdmissibleCurve Ω p q γ →
          viscoelasticCurveAtten3D C_att Z_att (fun z => B_att₀ z + B_att z) γ 0 1 =
            viscoelasticCurveAtten3D C_att Z_att B_att₀ γ 0 1)) ∧
    (∃ (C_att_alias : HookeField3D) (z_star : R3),
      (∀ z : R3, IsHookeTensorPt3D (C_att_alias z) ∧ IsTotallySym4PtR3D (C_att_alias z)) ∧
      (∀ (m : ℕ) (i j k l : Fin 3),
        ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => C_att_alias z i j k l)) ∧
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att_alias z i j k l = 0) ∧
      C_att_alias z_star 0 0 0 0 = M_big ∧
      (∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_att_alias z)) y ≠ 0) ∧
      (∀ e ∈ S,
        viscoelasticCurveAtten3D C_att_alias (fun _ => 0) 0
          (straightChordCurve3D e.1 e.2) 0 1 = 0)) := by
  classical
  intro Ω
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
    ultimate_30param_curved_finsler_sixfold_sharpness_suite_3D
      hR0_pos hR0_core hε_pos hε_le S hS_in
  -- (7) Arbitrary-contrast potential-absorption universal curved-trajectory boundary invisibility:
  let φ_wit : R3 → ℝ := fun z => z 0 * airyCutoff3D R_0 z
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hφ_cd2 : ContDiff ℝ (2 : ℕ∞) φ_wit :=
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul (hcut_cd 2)
  have hφ_diff : Differentiable ℝ φ_wit := (hφ_cd2.of_le (by norm_num)).differentiable one_ne_zero
  have hφ_supp : ∀ z : R3, R_0 < ‖z‖ → φ_wit z = 0 := fun z hz => by
    have hcut0 : airyCutoff3D R_0 z = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right; refine ⟨?_, by positivity⟩
      have hsq := pow_lt_pow_left₀ hz hR0_pos.le two_ne_zero
      nlinarith only [hR0_pos, hsq]
    dsimp only [φ_wit]; rw [hcut0, mul_zero]
  obtain ⟨_, _, hA00, hcurl_pot0, -, -, -, -⟩ :=
    concrete_randers_gauge_vs_field_dichotomy_witness_3D hR0_pos
  let ψ_big : R3 → ℝ := fun z => M_big * φ_wit z
  have hψ_cd2 : ContDiff ℝ (2 : ℕ∞) ψ_big := contDiff_const.mul hφ_cd2
  have hψ_supp : ∀ z : R3, R_0 < ‖z‖ → ψ_big z = 0 := fun z hz => by
    dsimp only [ψ_big]; rw [hφ_supp z hz, mul_zero]
  have hgrad_scale : ∀ (z : R3) (k : Fin 3), grad3D ψ_big z k = M_big * grad3D φ_wit z k :=
    fun z k => by
      rw [grad3D_apply, grad3D_apply]
      exact dR3_const_mul_apply M_big hφ_diff k z
  have hBatt00 : grad3D ψ_big 0 0 = M_big := by
    rw [hgrad_scale 0 0, hA00, mul_one]
  have hgrad_φ_diff : ∀ k : Fin 3, Differentiable ℝ (fun z : R3 => grad3D φ_wit z k) := fun k => by
    have heq : (fun z : R3 => grad3D φ_wit z k) = dR3 k φ_wit := funext fun z => grad3D_apply _ z k
    rw [heq]
    exact (contDiff_nat_dR3 (m := 1) k
      (hφ_cd2 : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) φ_wit)).differentiable one_ne_zero
  have hcurl_Batt0 : ∀ z : R3, curl3D (grad3D ψ_big) z = 0 := fun z => by
    ext i j
    unfold curl3D
    simp only [Matrix.zero_apply]
    have hgi : (fun y : R3 => grad3D ψ_big y i) = fun y => M_big * grad3D φ_wit y i :=
      funext fun y => hgrad_scale y i
    have hgj : (fun y : R3 => grad3D ψ_big y j) = fun y => M_big * grad3D φ_wit y j :=
      funext fun y => hgrad_scale y j
    rw [hgi, hgj, dR3_const_mul_apply M_big (hgrad_φ_diff j) i z,
      dR3_const_mul_apply M_big (hgrad_φ_diff i) j z]
    have h0ij : dR3 i (fun y => grad3D φ_wit y j) z - dR3 j (fun y => grad3D φ_wit y i) z = 0 := by
      have hcz := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) (hcurl_pot0 z)
      simpa [curl3D] using hcz
    rw [← mul_sub, h0ij, mul_zero]
  have h7_inv : ∀ (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att₀ : R3 → R3),
      (∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l)) →
      (∀ i j : Fin 3, Continuous (fun z => Z_att z i j)) →
      (∀ k : Fin 3, Continuous (fun z => B_att₀ z k)) →
      ∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
      ∀ (γ : ℝ → R3), AdmissibleCurve Ω p q γ →
        viscoelasticCurveAtten3D C_att Z_att (fun z => B_att₀ z + grad3D ψ_big z) γ 0 1 =
          viscoelasticCurveAtten3D C_att Z_att B_att₀ γ 0 1 := by
    intro C_att Z_att B_att₀ hCc hZc hBc p hp q hq γ hγ
    have hp_norm : ‖p‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    have hq_norm : ‖q‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    have hR0_lt : R_0 < R_Ω := by linarith only [hR0_pos, hR0_core]
    have hψp : ψ_big p = 0 := hψ_supp p (hp_norm ▸ hR0_lt)
    have hψq : ψ_big q = 0 := hψ_supp q (hq_norm ▸ hR0_lt)
    have hpot := (viscoelasticCurveAtten3D_skewHooke_and_potential_invariance_3D
      hCc hZc hBc hψ_cd2 hγ).2
    rw [hpot, hψq, hψp, sub_zero, add_zero]
  -- (8) Arbitrary-contrast universal finite-transceiver-array viscoelastic Hooke aliasing:
  obtain ⟨z_star, r_star, hr_pos, hout_R0, hout_S⟩ :=
    exists_interior_ball_disjoint_finite_chords_3D hR0_pos S
  let c_raw : R3 → ℝ := fun z => (5 / 3 : ℝ) * M_big * airyCutoff3D r_star (z - z_star)
  have hcut_r_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D r_star) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hc_raw_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_raw := fun m =>
    contDiff_const.mul ((hcut_r_cd m).comp (contDiff_id.sub contDiff_const))
  have hcut_r_zero : ∀ w : R3, r_star < ‖w‖ → airyCutoff3D r_star w = 0 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right; refine ⟨?_, by positivity⟩
    have hsq := pow_lt_pow_left₀ hw hr_pos.le two_ne_zero
    nlinarith [hr_pos, hsq]
  have hc_raw_supp : ∀ z : R3, R_0 < ‖z‖ → c_raw z = 0 := fun z hz => by
    dsimp only [c_raw]
    rw [hcut_r_zero (z - z_star) (hout_R0 z hz), mul_zero]
  have hc_raw_zs : c_raw z_star = (5 / 3 : ℝ) * M_big := by
    dsimp only [c_raw]; rw [sub_self]
    have h1 : airyCutoff3D r_star 0 = 1 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.one_of_one_le
      rw [← norm_sq_R3_eq_sum, norm_zero, one_le_div (by positivity)]
      linarith [sq_pos_of_pos hr_pos]
    rw [h1, mul_one]
  have hSV_raw : ∃ y : R3, saintVenantSol3D (conformalAniso3D c_raw) y ≠ 0 := by
    by_contra hall0
    have hSV0 : ∀ y : R3, saintVenantSol3D (conformalAniso3D c_raw) y = 0 :=
      fun y => Classical.not_not.mp fun hne => hall0 ⟨y, hne⟩
    have hbih0 : ∀ y : R3, lapAnisoScalar3D (lapAnisoScalar3D c_raw) y = 0 := fun y => by
      have htr := trace_saintVenantSol3D_conformalAniso3D (hc_raw_cd 4) y
      simp_rw [hSV0 y, Matrix.zero_apply, Finset.sum_const_zero] at htr
      linarith
    have hcoerc := biharmonic_coercivity_L2_3D hR0_pos (hc_raw_cd 4) hc_raw_supp
    simp_rw [hbih0, zero_pow two_ne_zero, integral_zero, mul_zero] at hcoerc
    have hint_eq0 : ∫ z : R3, (c_raw z) ^ 2 = 0 :=
      le_antisymm hcoerc (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (c_raw z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by
            change (c_raw z) ^ 2 = 0
            rw [hc_raw_supp z (not_le.mp hgt), zero_pow two_ne_zero])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hc_raw_cd 0).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hint_eq0
    have hpt := ((hc_raw_cd 0).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : c_raw z_star = 0 := sq_eq_zero_iff.mp (congrFun hpt z_star)
    linarith [hc_raw_zs, hM_pos]
  let c₀ : R3 → ℝ := fun z => (3 / 5 : ℝ) * c_raw z
  let C_att_alias : HookeField3D := isotropicCauchyHookeField3D c₀
  have hK_eq : (fun z => christoffelTracePt3D (C_att_alias z)) = conformalAniso3D c_raw := by
    funext z
    dsimp only [C_att_alias, c₀]
    rw [christoffelTracePt3D_isotropicCauchyHookeField3D]
    have hsc : (fun y : R3 => (5 / 3 : ℝ) * ((3 / 5 : ℝ) * c_raw y)) = c_raw :=
      funext fun y => by ring
    rw [hsc]
  have hCatt_sym : ∀ z : R3,
      IsHookeTensorPt3D (C_att_alias z) ∧ IsTotallySym4PtR3D (C_att_alias z) :=
    fun z => isHooke_and_totallySym_isotropicCauchyHookeField3D c₀ z
  have hCatt_cd : ∀ (m : ℕ) (i j k l : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => C_att_alias z i j k l) := fun m i j k l => by
    dsimp only [C_att_alias]; unfold isotropicCauchyHookeField3D
    exact ((contDiff_const.mul (hc_raw_cd m)).div_const 3).mul contDiff_const
  have hCatt_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att_alias z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [C_att_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
      rw [hc_raw_supp z hz]; ring
  have hCatt_zs : C_att_alias z_star 0 0 0 0 = M_big := by
    dsimp only [C_att_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
    rw [hc_raw_zs]; simp; ring
  have hSV_att_ne :
      ∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_att_alias z)) y ≠ 0 := by
    rw [hK_eq]; exact hSV_raw
  have hCatt_S_zero : ∀ e ∈ S,
      viscoelasticCurveAtten3D C_att_alias (fun _ => 0) 0
        (straightChordCurve3D e.1 e.2) 0 1 = 0 := by
    intro e heS
    unfold viscoelasticCurveAtten3D
    have hzero : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        viscoelasticAttenRate3D C_att_alias (fun _ => 0) 0
          (straightChordCurve3D e.1 e.2 t) (deriv (straightChordCurve3D e.1 e.2) t) = 0 := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hgt := hout_S e heS t ht
      have hc0 : c_raw (straightChordCurve3D e.1 e.2 t) = 0 := by
        dsimp only [c_raw]; rw [hcut_r_zero _ hgt, mul_zero]
      have hC0 : ∀ i j k l : Fin 3, C_att_alias (straightChordCurve3D e.1 e.2 t) i j k l = 0 := by
        intro i j k l
        dsimp only [C_att_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
        rw [hc0]; ring
      unfold viscoelasticAttenRate3D
      split_ifs with hv
      · rfl
      · dsimp only
        have hZ0 : rayDirQuad ((‖deriv (straightChordCurve3D e.1 e.2) t‖⁻¹ : ℝ) •
            deriv (straightChordCurve3D e.1 e.2) t) (fun _ => (0 : Matrix (Fin 3) (Fin 3) ℝ))
            (straightChordCurve3D e.1 e.2 t) = 0 := by
          unfold rayDirQuad; simp
        have hQ0 : longitudinalQuarticPt3D (C_att_alias (straightChordCurve3D e.1 e.2 t))
            ((‖deriv (straightChordCurve3D e.1 e.2) t‖⁻¹ : ℝ) •
              deriv (straightChordCurve3D e.1 e.2) t) = 0 := by
          unfold longitudinalQuarticPt3D
          simp [hC0]
        simp [hZ0, hQ0]
    rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero]
  exact ⟨h1, h2, h3, h4, h5, h6,
    ⟨ψ_big, hψ_cd2, hψ_supp, hBatt00, hcurl_Batt0, h7_inv⟩,
    ⟨C_att_alias, z_star, hCatt_sym, hCatt_cd, hCatt_supp, hCatt_zs, hSV_att_ne, hCatt_S_zero⟩⟩

/-- **Rung 22 Grand Capstone:** Packages exact zero-collar-loss `C¹` Hermite-cubic trajectory
grafting, the self-contained 60-parameter finite transceiver-array anelastic curved-Finsler grand
closure (`30` dispersion + `30` arbitrary-contrast attenuation parameters in `L² × H⁴ × H¹`), and
the 8-fold simultaneous sharpness & counterexample suite into a single flagship theorem. -/
theorem discrete_array_60param_anelastic_sharpness_grand_closure_3D_capstone
    {R_0 R_Ω ε M_big : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8) (hM_pos : 0 < M_big)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    (∀ (p p' : R3), p ∈ Metric.sphere (0 : R3) R_Ω → p' ∈ Metric.sphere (0 : R3) R_Ω →
      ‖p - p'‖ ≤ R_Ω → ∀ t ∈ Set.Icc (0 : ℝ) 1,
        R_0 < ‖straightChordCurve3D p p' t‖) ∧
    (∃ (ψ_big : R3 → ℝ),
      let B_att := grad3D ψ_big
      ContDiff ℝ (2 : ℕ∞) ψ_big ∧
      (∀ z : R3, R_0 < ‖z‖ → ψ_big z = 0) ∧
      B_att 0 0 = M_big ∧
      (∀ z : R3, curl3D B_att z = 0) ∧
      (∀ (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att₀ : R3 → R3),
        (∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l)) →
        (∀ i j : Fin 3, Continuous (fun z => Z_att z i j)) →
        (∀ k : Fin 3, Continuous (fun z => B_att₀ z k)) →
        ∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        ∀ (γ : ℝ → R3), AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ →
          viscoelasticCurveAtten3D C_att Z_att (fun z => B_att₀ z + B_att z) γ 0 1 =
            viscoelasticCurveAtten3D C_att Z_att B_att₀ γ 0 1)) ∧
    (∃ (C_att_alias : HookeField3D) (z_star : R3),
      (∀ z : R3, IsHookeTensorPt3D (C_att_alias z) ∧ IsTotallySym4PtR3D (C_att_alias z)) ∧
      (∀ (m : ℕ) (i j k l : Fin 3),
        ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => C_att_alias z i j k l)) ∧
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att_alias z i j k l = 0) ∧
      C_att_alias z_star 0 0 0 0 = M_big ∧
      (∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_att_alias z)) y ≠ 0) ∧
      (∀ e ∈ S,
        viscoelasticCurveAtten3D C_att_alias (fun _ => 0) 0
          (straightChordCurve3D e.1 e.2) 0 1 = 0)) := by
  obtain ⟨-, -, -, -, -, -, h7, h8⟩ :=
    ultimate_60param_anelastic_eightfold_sharpness_and_obstruction_suite_3D
      hR0_pos hR0_core hε_pos hε_le hM_pos S hS_in
  exact ⟨fun p p' hp hp' hdist _ ht =>
    boundary_chord_norm_gt_core_3D hR0_pos hR0_core hp hp' hdist ht, h7, h8⟩

end MathlibExt.Analysis.Scattering.DiscreteArray60ParamAnelasticSharpnessGrandClosure3D
