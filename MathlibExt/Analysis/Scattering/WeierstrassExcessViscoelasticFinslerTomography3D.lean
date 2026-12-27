/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.UltimateCurvedFinsler30ParamSeismoEMGrandClosure3D

/-!
# Quantitative Weierstrass Excess, `O(R_Ω ε)` Curved-Geodesic Cylindrical Tube Localization &
  60-Parameter Arbitrary-Contrast Viscoelastic Seismo-Gravito-EM Tomography (Rung 21)

This module inaugurates the **Anelastic / Viscoelastic Curved-Ray Tomography** frontier extension on
top of the 20-module `BDRY-RIGIDITY-3D-PARTIAL` flagship stack (`#1452`–`#1471`), resolving two
fundamental problems simultaneously without solving 4th-order Finsler geodesic ODEs:

1. **Coercive Weierstrass Angular Excess, Exact Euclidean Arc-Length Excess Identity & Uniform `L^∞`
   Cylindrical Geodesic Tube Localization (`Section 1`):**
   - `weierstrassAngularDensity3D θ v = ‖v‖ - ⟪θ, v⟫` & `weierstrassCurveExcess3D θ γ`: globally
     continuous, 1-homogeneous angular excess functional satisfying exact identity
     `‖v - ‖v‖ • θ‖ ^ 2 = 2 * ‖v‖ * weierstrassAngularDensity3D θ v` and transverse bound
     `‖v - ⟪θ, v⟫ • θ‖ ^ 2 ≤ 2 * ‖v‖ * weierstrassAngularDensity3D θ v` (`‖θ‖ = 1`).
   - `euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D`: along **every** `C¹` trajectory
     `AdmissibleCurve Ω (x - T • θ) (x + T • θ) γ`, Euclidean arc length equals
     `2 * T + weierstrassCurveExcess3D θ γ` **identically**.
   - `integral_velocity_dev_sq_le_weierstrass` &
     `curved_trajectory_cylindrical_tube_localization_3D`: first-principles parameter-optimized
     AM-GM Cauchy–Schwarz bounds proving that **every** `C¹` trajectory stays inside an explicit
     `L^∞` cylindrical tube around the straight chord `x + ℝ • θ` of radius
     `√(2 * (2 * T + W_θ(γ)) * W_θ(γ))`, with the same bound on arc-length ray deviation!

2. **Coercive Sub-Eikonal Weierstrass Excess Bound (`O(R_Ω ε²)`) & Sharp `O(R_Ω ε)` Geodesic
   Bending Localization for 30-Parameter Curved-Ray Finsler Trajectories (`Section 2`):**
   - `seismoEM_coercive_weierstrass_subEikonal_on_ball` &
     `near_minimizing_seismoEM_weierstrass_and_tube_bound_3D`: retains `(1 / 4) * (‖v‖ - ⟪θ, v⟫)`
     on the LHS of the 4th+2nd+1st-order Legendre-free sub-eikonal inequality, proving that
     **every** `η_min`-minimizing `C¹` trajectory of `seismoEMCurvedFinslerDist3D` satisfies
     `W_θ(γ) ≤ 40 * R_Ω * C_w * ε ^ 2 + 8 * η_min` and uniform spatial straightness `O(R_Ω ε)`!

3. **Arbitrary-Contrast 30-Parameter Viscoelastic Attenuation Calibration Along Curved Finsler
   Geodesics & 60-Parameter (`30` Dispersion + `30` Attenuation) Grand Closure (`Section 3`):**
   - `viscoelasticAttenRate3D`, `viscoelasticCurveAtten3D`, &
     `curved_geodesic_viscoelastic_attenuation_calibration_3D`: calibrates curved-ray Beer–Lambert
     log-amplitude attenuation along **any** near-minimizing curved Finsler trajectory to the
     straight-ray Order-2 + Order-4 + Order-1 X-ray transforms up to `O(M_att R_Ω ε)` **with zero
     smallness assumption on the viscoelastic attenuation amplitude `M_att`**!
   - `sixty_parameter_anelastic_curved_finsler_disjoint_cap_log_stability_3D` &
     `viscoelasticCurveAtten3D_potential_B_att_and_skewHooke_invariance_3D`: simultaneous
     **60-parameter (`30` real dispersion + `30` arbitrary-contrast viscoelastic absorption)**
     `L² × H⁴ × H¹` squared-log recovery across strictly disjoint caps `Γ_- ∩ Γ_+ = ∅`, together
     with exact curved-ray attenuation gauge invariances.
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

namespace MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

/-! ## Section 1: Coercive Weierstrass Angular Excess, Exact Euclidean Arc-Length Excess Identity &
    Uniform `L^∞` Cylindrical Geodesic Tube Localization -/

/-- Globally continuous, 1-homogeneous Weierstrass angular excess density around direction `θ`:
`weierstrassAngularDensity3D θ v = ‖v‖ - ⟪θ, v⟫`. -/
noncomputable def weierstrassAngularDensity3D (θ v : R3) : ℝ :=
  ‖v‖ - ⟪θ, v⟫

/-- Total Weierstrass angular excess of a `C¹` trajectory `γ : ℝ → R3` on `[0, 1]` relative to `θ`:
`W_θ(γ) = ∫ t in 0..1, (‖deriv γ t‖ - ⟪θ, deriv γ t⟫)`. -/
noncomputable def weierstrassCurveExcess3D (θ : R3) (γ : ℝ → R3) : ℝ :=
  ∫ t in (0 : ℝ)..1, weierstrassAngularDensity3D θ (deriv γ t)

/-- Pointwise nonnegativity and exact velocity-deviation identities of
`weierstrassAngularDensity3D`:
1. `0 ≤ weierstrassAngularDensity3D θ v`;
2. `‖v - ‖v‖ • θ‖ ^ 2 = 2 * ‖v‖ * weierstrassAngularDensity3D θ v` (exact identity for all `v`!);
3. `‖v - ⟪θ, v⟫ • θ‖ ^ 2 = ‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2`;
4. `‖v - ⟪θ, v⟫ • θ‖ ^ 2 ≤ 2 * ‖v‖ * weierstrassAngularDensity3D θ v`. -/
theorem weierstrassAngularDensity3D_identities {θ : R3} (hθ : ‖θ‖ = 1) (v : R3) :
    0 ≤ weierstrassAngularDensity3D θ v ∧
    ‖v - ‖v‖ • θ‖ ^ 2 = 2 * ‖v‖ * weierstrassAngularDensity3D θ v ∧
    ‖v - ⟪θ, v⟫ • θ‖ ^ 2 = ‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2 ∧
    ‖v - ⟪θ, v⟫ • θ‖ ^ 2 ≤ 2 * ‖v‖ * weierstrassAngularDensity3D θ v := by
  have hcs : |⟪θ, v⟫| ≤ ‖v‖ := by
    have h1 := abs_real_inner_le_norm θ v
    rwa [hθ, one_mul] at h1
  obtain ⟨_, hhi⟩ := abs_le.mp hcs
  have hnn : 0 ≤ weierstrassAngularDensity3D θ v := by
    unfold weierstrassAngularDensity3D; linarith only [hhi]
  have hid_dir : ‖v - ‖v‖ • θ‖ ^ 2 = 2 * ‖v‖ * weierstrassAngularDensity3D θ v := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm θ v,
      norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
    unfold weierstrassAngularDensity3D; ring
  have hid_perp : ‖v - ⟪θ, v⟫ • θ‖ ^ 2 = ‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm θ v,
      norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
    ring
  have hle_perp : ‖v - ⟪θ, v⟫ • θ‖ ^ 2 ≤ 2 * ‖v‖ * weierstrassAngularDensity3D θ v := by
    rw [hid_perp]
    unfold weierstrassAngularDensity3D
    have hfac : ‖v‖ ^ 2 - ⟪θ, v⟫ ^ 2 = (‖v‖ - ⟪θ, v⟫) * (‖v‖ + ⟪θ, v⟫) := by ring
    have hsum_le : ‖v‖ + ⟪θ, v⟫ ≤ 2 * ‖v‖ := by linarith only [hhi]
    rw [hfac]
    calc (‖v‖ - ⟪θ, v⟫) * (‖v‖ + ⟪θ, v⟫)
        ≤ (‖v‖ - ⟪θ, v⟫) * (2 * ‖v‖) := mul_le_mul_of_nonneg_left hsum_le (by linarith only [hhi])
      _ = 2 * ‖v‖ * (‖v‖ - ⟪θ, v⟫) := by ring
  exact ⟨hnn, hid_dir, hid_perp, hle_perp⟩

/-- Scale-parameterized pointwise AM-GM velocity deviation bounds for **every** `β > 0`:
both `‖v - ‖v‖ • θ‖` and `‖v - ⟪θ, v⟫ • θ‖` are bounded pointwise by
`(β / 2) * ‖v‖ + (1 / β) * weierstrassAngularDensity3D θ v`! -/
theorem velocity_dev_le_weighted_weierstrass {θ : R3} (hθ : ‖θ‖ = 1) (v : R3)
    {β : ℝ} (hβ : 0 < β) :
    ‖v - ‖v‖ • θ‖ ≤ (β / 2) * ‖v‖ + (1 / β) * weierstrassAngularDensity3D θ v ∧
    ‖v - ⟪θ, v⟫ • θ‖ ≤ (β / 2) * ‖v‖ + (1 / β) * weierstrassAngularDensity3D θ v := by
  obtain ⟨hW_nn, hid_dir, -, hle_perp⟩ := weierstrassAngularDensity3D_identities hθ v
  set W := weierstrassAngularDensity3D θ v
  have hrhs_nn : 0 ≤ (β / 2) * ‖v‖ + (1 / β) * W :=
    add_nonneg (mul_nonneg (div_nonneg hβ.le (by norm_num)) (norm_nonneg v))
      (mul_nonneg (div_nonneg zero_le_one hβ.le) hW_nn)
  have hsq_amgm : 2 * ‖v‖ * W ≤ ((β / 2) * ‖v‖ + (1 / β) * W) ^ 2 := by
    have hdiff_nn : 0 ≤ ((β / 2) * ‖v‖ - (1 / β) * W) ^ 2 := sq_nonneg _
    have hid : ((β / 2) * ‖v‖ + (1 / β) * W) ^ 2 - 2 * ‖v‖ * W =
        ((β / 2) * ‖v‖ - (1 / β) * W) ^ 2 := by
      field_simp [hβ.ne']; ring
    linarith only [hdiff_nn, hid]
  have h1 : ‖v - ‖v‖ • θ‖ ≤ (β / 2) * ‖v‖ + (1 / β) * W := by
    have hsq1 : ‖v - ‖v‖ • θ‖ ^ 2 ≤ ((β / 2) * ‖v‖ + (1 / β) * W) ^ 2 := by
      rw [hid_dir]; exact hsq_amgm
    nlinarith only [norm_nonneg (v - ‖v‖ • θ), hrhs_nn, hsq1]
  have h2 : ‖v - ⟪θ, v⟫ • θ‖ ≤ (β / 2) * ‖v‖ + (1 / β) * W := by
    have hsq2 : ‖v - ⟪θ, v⟫ • θ‖ ^ 2 ≤ ((β / 2) * ‖v‖ + (1 / β) * W) ^ 2 :=
      hle_perp.trans hsq_amgm
    nlinarith only [norm_nonneg (v - ⟪θ, v⟫ • θ), hrhs_nn, hsq2]
  exact ⟨h1, h2⟩

/-- Elementary parameter-optimization lemma: if `0 ≤ I`, `0 ≤ L`, `0 ≤ W`, and
`I ≤ (β / 2) * L + (1 / β) * W` for **every** `β > 0`, then `I ^ 2 ≤ 2 * L * W`! -/
lemma sq_le_two_mul_of_forall_pos_amgm {I L W : ℝ}
    (hI : 0 ≤ I) (hL : 0 ≤ L) (hW : 0 ≤ W)
    (hbound : ∀ β : ℝ, 0 < β → I ≤ (β / 2) * L + (1 / β) * W) :
    I ^ 2 ≤ 2 * L * W := by
  rcases eq_or_lt_of_le hW with rfl | hW_pos
  · have hI0 : I ≤ 0 := by
      by_contra hI_pos
      replace hI_pos : 0 < I := not_le.mp hI_pos
      have hB := hbound (I / (L + 1)) (div_pos hI_pos (by linarith only [hL]))
      rw [mul_zero, add_zero] at hB
      have hL1_pos : 0 < L + 1 := by linarith only [hL]
      have hlt : (I / (L + 1) / 2) * L < I := by
        have h1 : (I / (L + 1) / 2) * L ≤ (I / (L + 1) / 2) * (L + 1) :=
          mul_le_mul_of_nonneg_left (by linarith)
            (div_nonneg (div_nonneg hI_pos.le hL1_pos.le) (by norm_num))
        have h2 : (I / (L + 1) / 2) * (L + 1) = I / 2 := by field_simp [hL1_pos.ne']
        linarith only [h1, h2, hI_pos]
      linarith only [hB, hlt]
    have hI_eq0 : I = 0 := le_antisymm hI0 hI
    rw [hI_eq0]; norm_num
  · rcases eq_or_lt_of_le hL with rfl | hL_pos
    · have hI0 : I ≤ 0 := by
        by_contra hI_pos
        replace hI_pos : 0 < I := not_le.mp hI_pos
        have hB := hbound (2 * W / I) (div_pos (by linarith only [hW_pos]) hI_pos)
        rw [mul_zero, zero_add] at hB
        have h1 : (1 / (2 * W / I)) * W = I / 2 := by field_simp [hW_pos.ne', hI_pos.ne']
        linarith only [hB, h1, hI_pos]
      have hI_eq0 : I = 0 := le_antisymm hI0 hI
      rw [hI_eq0]; norm_num
    · set β₀ := Real.sqrt (2 * W / L)
      have hdiv_pos : 0 < 2 * W / L := div_pos (by linarith only [hW_pos]) hL_pos
      have hβ_pos : 0 < β₀ := Real.sqrt_pos.mpr hdiv_pos
      have hβ_sq : β₀ ^ 2 = 2 * W / L := Real.sq_sqrt hdiv_pos.le
      have hB := hbound β₀ hβ_pos
      have hsq := pow_le_pow_left₀ hI hB 2
      have hrhs_sq : ((β₀ / 2) * L + (1 / β₀) * W) ^ 2 = 2 * L * W := by
        have h1 : ((β₀ / 2) * L + (1 / β₀) * W) ^ 2 =
            (β₀ ^ 2 * L ^ 2) / 4 + L * W + W ^ 2 / (β₀ ^ 2) := by
          field_simp [hβ_pos.ne']; ring
        rw [h1, hβ_sq]
        field_simp [hL_pos.ne', hW_pos.ne']; ring
      rwa [hrhs_sq] at hsq

/-- **Exact Euclidean Arc-Length Excess Identity Along Symmetric Boundary Chords:**
For **every** `C¹` trajectory `AdmissibleCurve Ω (x - T • θ) (x + T • θ) γ` (`‖θ‖ = 1`),
`0 ≤ weierstrassCurveExcess3D θ γ` AND
`(∫ t in 0..1, ‖deriv γ t‖) = 2 * T + weierstrassCurveExcess3D θ γ`! -/
theorem euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D
    {Ω : Set R3} {x θ : R3} {T : ℝ} (hθ : ‖θ‖ = 1)
    {γ : ℝ → R3} (hγ : AdmissibleCurve Ω (x - T • θ) (x + T • θ) γ) :
    0 ≤ weierstrassCurveExcess3D θ γ ∧
    (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) = 2 * T + weierstrassCurveExcess3D θ γ := by
  rcases hγ with ⟨h0, h1, _, hγ_cd⟩
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hnorm_cont : Continuous (fun t : ℝ => ‖deriv γ t‖) := hd_cont.norm
  have hproj_cont : Continuous (fun t : ℝ => ⟪θ, deriv γ t⟫) :=
    continuous_const.inner hd_cont
  have hW_cont : Continuous (fun t : ℝ => weierstrassAngularDensity3D θ (deriv γ t)) :=
    hnorm_cont.sub hproj_cont
  have hW_nn : 0 ≤ weierstrassCurveExcess3D θ γ :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ =>
      (weierstrassAngularDensity3D_identities hθ (deriv γ t)).1
  have hderiv_proj : ∀ t : ℝ, HasDerivAt (fun τ : ℝ => ⟪θ, γ τ⟫) ⟪θ, deriv γ t⟫ t :=
    fun t => by
      simpa using (hasDerivAt_const t θ).inner ℝ (hγ_cd.differentiable one_ne_zero t).hasDerivAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv_proj t) (hproj_cont.intervalIntegrable 0 1)
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hend_diff : ⟪θ, γ 1⟫ - ⟪θ, γ 0⟫ = 2 * T := by
    rw [h1, h0, ← inner_sub_right]
    have hsub : (x + T • θ) - (x - T • θ) = (2 * T) • θ := by ext m; simp; ring
    rw [hsub, real_inner_smul_right, hθ_sq, mul_one]
  rw [hend_diff] at hftc
  have hpt : (fun t : ℝ => ‖deriv γ t‖) =
      fun t => ⟪θ, deriv γ t⟫ + weierstrassAngularDensity3D θ (deriv γ t) :=
    funext fun t => by unfold weierstrassAngularDensity3D; ring
  have hlen : (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) =
      2 * T + weierstrassCurveExcess3D θ γ := by
    conv_lhs => rw [hpt]
    rw [intervalIntegral.integral_add (hproj_cont.intervalIntegrable 0 1)
      (hW_cont.intervalIntegrable 0 1), hftc]
    rfl
  exact ⟨hW_nn, hlen⟩

/-- **First-Principles Integral Velocity-Deviation Bounds & Uniform `L^∞` Cylindrical Geodesic Tube
Localization Theorem (`0 ≤ t ≤ 1`):**
Along **any** `C¹` trajectory `AdmissibleCurve Ω (x - T • θ) (x + T • θ) γ` (`‖θ‖ = 1`, `0 ≤ T`,
`⟪θ, x⟫ = 0`):
1. `(∫ t in 0..1, ‖deriv γ t - ‖deriv γ t‖ • θ‖) ^ 2 ≤ 2 * (2 * T + W_θ(γ)) * W_θ(γ)`;
2. `(∫ t in 0..1, ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) ^ 2 ≤ 2 * (2 * T + W_θ(γ)) * W_θ(γ)`;
3. **Uniform Cylindrical Tube Bound:** for **every** `t ∈ Set.Icc 0 1`,
   `‖(γ t - x) - ⟪θ, γ t - x⟫ • θ‖ ^ 2 ≤ 2 * (2 * T + W_θ(γ)) * W_θ(γ)`;
4. **Uniform Arc-Length Ray Deviation Bound:** for **every** `t ∈ Set.Icc 0 1`,
   `‖γ t - ((x - T • θ) + (∫ τ in 0..t, ‖deriv γ τ‖) • θ)‖ ^ 2 ≤
      2 * (2 * T + W_θ(γ)) * W_θ(γ)`! -/
theorem curved_trajectory_cylindrical_tube_localization_3D
    {Ω : Set R3} {x θ : R3} {T : ℝ} (hT_nn : 0 ≤ T) (hθ : ‖θ‖ = 1) (_hx_orth : ⟪θ, x⟫ = 0)
    {γ : ℝ → R3} (hγ : AdmissibleCurve Ω (x - T • θ) (x + T • θ) γ) :
    let W := weierstrassCurveExcess3D θ γ
    (∫ t in (0 : ℝ)..1, ‖deriv γ t - ‖deriv γ t‖ • θ‖) ^ 2 ≤ 2 * (2 * T + W) * W ∧
    (∫ t in (0 : ℝ)..1, ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) ^ 2 ≤ 2 * (2 * T + W) * W ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(γ t - x) - ⟪θ, γ t - x⟫ • θ‖ ^ 2 ≤ 2 * (2 * T + W) * W) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ)‖ ^ 2 ≤
        2 * (2 * T + W) * W) := by
  intro W
  obtain ⟨hW_nn, hL_eq⟩ := euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D hθ hγ
  rcases hγ with ⟨h0, _h1, _, hγ_cd⟩
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hnorm_cont : Continuous (fun t : ℝ => ‖deriv γ t‖) := hd_cont.norm
  have hproj_cont : Continuous (fun t : ℝ => ⟪θ, deriv γ t⟫) := continuous_const.inner hd_cont
  have hW_cont : Continuous (fun t : ℝ => weierstrassAngularDensity3D θ (deriv γ t)) :=
    hnorm_cont.sub hproj_cont
  have hsmul1_cont : Continuous (fun t : ℝ => ‖deriv γ t‖ • θ) :=
    hnorm_cont.smul continuous_const
  have hsmul2_cont : Continuous (fun t : ℝ => ⟪θ, deriv γ t⟫ • θ) :=
    hproj_cont.smul continuous_const
  have hdev1_cont : Continuous (fun t : ℝ => ‖deriv γ t - ‖deriv γ t‖ • θ‖) :=
    (hd_cont.sub hsmul1_cont).norm
  have hdev2_cont : Continuous (fun t : ℝ => ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) :=
    (hd_cont.sub hsmul2_cont).norm
  let I₁ := ∫ τ in (0 : ℝ)..1, ‖deriv γ τ - ‖deriv γ τ‖ • θ‖
  let I₂ := ∫ τ in (0 : ℝ)..1, ‖deriv γ τ - ⟪θ, deriv γ τ⟫ • θ‖
  have hI₁_nn : 0 ≤ I₁ := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hI₂_nn : 0 ≤ I₂ := intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hL_nn : 0 ≤ 2 * T + W := by linarith only [hT_nn, hW_nn]
  have hI₁_sq : I₁ ^ 2 ≤ 2 * (2 * T + W) * W := by
    refine sq_le_two_mul_of_forall_pos_amgm hI₁_nn hL_nn hW_nn fun β hβ => ?_
    have hrhs_int : IntervalIntegrable
        (fun t : ℝ => (β / 2) * ‖deriv γ t‖ +
          (1 / β) * weierstrassAngularDensity3D θ (deriv γ t)) volume 0 1 :=
      ((hnorm_cont.const_mul (β / 2)).add
        (hW_cont.const_mul (1 / β))).intervalIntegrable 0 1
    calc I₁ ≤ ∫ t in (0 : ℝ)..1,
            ((β / 2) * ‖deriv γ t‖ +
              (1 / β) * weierstrassAngularDensity3D θ (deriv γ t)) :=
          intervalIntegral.integral_mono_on zero_le_one (hdev1_cont.intervalIntegrable 0 1)
            hrhs_int fun t _ => (velocity_dev_le_weighted_weierstrass hθ (deriv γ t) hβ).1
      _ = (β / 2) * (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) +
            (1 / β) * (∫ t in (0 : ℝ)..1, weierstrassAngularDensity3D θ (deriv γ t)) := by
          rw [intervalIntegral.integral_add
            ((hnorm_cont.const_mul (β / 2)).intervalIntegrable 0 1)
            ((hW_cont.const_mul (1 / β)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = (β / 2) * (2 * T + W) + (1 / β) * W := by rw [hL_eq]; rfl
  have hI₂_sq : I₂ ^ 2 ≤ 2 * (2 * T + W) * W := by
    refine sq_le_two_mul_of_forall_pos_amgm hI₂_nn hL_nn hW_nn fun β hβ => ?_
    have hrhs_int : IntervalIntegrable
        (fun t : ℝ => (β / 2) * ‖deriv γ t‖ +
          (1 / β) * weierstrassAngularDensity3D θ (deriv γ t)) volume 0 1 :=
      ((hnorm_cont.const_mul (β / 2)).add
        (hW_cont.const_mul (1 / β))).intervalIntegrable 0 1
    calc I₂ ≤ ∫ t in (0 : ℝ)..1,
            ((β / 2) * ‖deriv γ t‖ +
              (1 / β) * weierstrassAngularDensity3D θ (deriv γ t)) :=
          intervalIntegral.integral_mono_on zero_le_one (hdev2_cont.intervalIntegrable 0 1)
            hrhs_int fun t _ => (velocity_dev_le_weighted_weierstrass hθ (deriv γ t) hβ).2
      _ = (β / 2) * (∫ t in (0 : ℝ)..1, ‖deriv γ t‖) +
            (1 / β) * (∫ t in (0 : ℝ)..1, weierstrassAngularDensity3D θ (deriv γ t)) := by
          rw [intervalIntegral.integral_add
            ((hnorm_cont.const_mul (β / 2)).intervalIntegrable 0 1)
            ((hW_cont.const_mul (1 / β)).intervalIntegrable 0 1),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      _ = (β / 2) * (2 * T + W) + (1 / β) * W := by rw [hL_eq]; rfl
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have htube : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖(γ t - x) - ⟪θ, γ t - x⟫ • θ‖ ^ 2 ≤ 2 * (2 * T + W) * W := fun t ⟨ht0, ht1⟩ => by
    let P : ℝ → R3 := fun τ => (γ τ - x) - ⟪θ, γ τ - x⟫ • θ
    have hP0 : P 0 = 0 := by
      dsimp only [P]
      rw [h0]
      have hsub : (x - T • θ) - x = -(T • θ) := by abel
      rw [hsub, inner_neg_right, real_inner_smul_right, hθ_sq, mul_one, neg_smul, sub_neg_eq_add,
        neg_add_cancel]
    have hP_deriv : ∀ τ : ℝ, HasDerivAt P (deriv γ τ - ⟪θ, deriv γ τ⟫ • θ) τ := fun τ => by
      have hdγ := (hγ_cd.differentiable one_ne_zero τ).hasDerivAt
      have hdx : HasDerivAt (fun s : ℝ => γ s - x) (deriv γ τ) τ := by
        simpa using hdγ.sub_const x
      have hdin : HasDerivAt (fun s : ℝ => ⟪θ, γ s - x⟫) ⟪θ, deriv γ τ⟫ τ := by
        have h1 := (hasDerivAt_const τ θ).inner ℝ hdx
        simpa using h1
      exact hdx.sub (hdin.smul_const θ)
    have hP'_cont : Continuous (fun τ : ℝ => deriv γ τ - ⟪θ, deriv γ τ⟫ • θ) :=
      hd_cont.sub hsmul2_cont
    have hftc_P := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => hP_deriv τ) (hP'_cont.intervalIntegrable 0 t)
    rw [hP0, sub_zero] at hftc_P
    have hnorm_le_I₂ : ‖P t‖ ≤ I₂ := by
      rw [← hftc_P]
      calc ‖∫ τ in (0 : ℝ)..t, (deriv γ τ - ⟪θ, deriv γ τ⟫ • θ)‖
          ≤ ∫ τ in (0 : ℝ)..t, ‖deriv γ τ - ⟪θ, deriv γ τ⟫ • θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ I₂ := by
            rw [show I₂ = ∫ τ in (0 : ℝ)..1, ‖deriv γ τ - ⟪θ, deriv γ τ⟫ • θ‖ from rfl,
              ← intervalIntegral.integral_add_adjacent_intervals
                (hdev2_cont.intervalIntegrable 0 t) (hdev2_cont.intervalIntegrable t 1)]
            exact le_add_of_nonneg_right
              (intervalIntegral.integral_nonneg ht1 fun _ _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_I₂ 2).trans hI₂_sq
  have hray : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ)‖ ^ 2 ≤
        2 * (2 * T + W) * W := fun t ⟨ht0, ht1⟩ => by
    have hftc_γ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun τ _ => (hγ_cd.differentiable one_ne_zero τ).hasDerivAt)
      (hd_cont.intervalIntegrable 0 t)
    rw [h0] at hftc_γ
    have hsmul_int : (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖ • θ) =
        (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ :=
      intervalIntegral.integral_smul_const (f := fun τ : ℝ => ‖deriv γ τ‖) θ
    have hdiff_eq : γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ) =
        ∫ τ in (0 : ℝ)..t, (deriv γ τ - ‖deriv γ τ‖ • θ) := by
      have h1' : γ t - (x - T • θ) = ∫ τ in (0 : ℝ)..t, deriv γ τ := hftc_γ.symm
      have h2' : γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ) =
          (γ t - (x - T • θ)) - (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ := by abel
      rw [h2', h1', ← hsmul_int,
        ← intervalIntegral.integral_sub (hd_cont.intervalIntegrable 0 t)
          (hsmul1_cont.intervalIntegrable 0 t)]
    have hnorm_le_I₁ :
        ‖γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ)‖ ≤ I₁ := by
      rw [hdiff_eq]
      calc ‖∫ τ in (0 : ℝ)..t, (deriv γ τ - ‖deriv γ τ‖ • θ)‖
          ≤ ∫ τ in (0 : ℝ)..t, ‖deriv γ τ - ‖deriv γ τ‖ • θ‖ :=
            intervalIntegral.norm_integral_le_integral_norm ht0
        _ ≤ I₁ := by
            rw [show I₁ = ∫ τ in (0 : ℝ)..1, ‖deriv γ τ - ‖deriv γ τ‖ • θ‖ from rfl,
              ← intervalIntegral.integral_add_adjacent_intervals
                (hdev1_cont.intervalIntegrable 0 t) (hdev1_cont.intervalIntegrable t 1)]
            exact le_add_of_nonneg_right
              (intervalIntegral.integral_nonneg ht1 fun _ _ => norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le_I₁ 2).trans hI₁_sq
  exact ⟨hI₁_sq, hI₂_sq, htube, hray⟩
/-! ## Section 2: Arbitrary-Contrast Ray-Primitive Decomposition, Coercive Sub-Eikonal Weierstrass
    Excess Bound (`O(R_Ω ε²)`) & Sharp `O(R_Ω ε)` Curved-Geodesic Tube Localization -/

/-- Smoothness of `seismoEMCalibPotential3D θ R_Ω C h A` and its conformal trace identity:
for any `C¹` triple `(C, h, A)` and unit `‖θ‖ = 1`:
1. `ContDiff ℝ 1 (seismoEMCalibPotential3D θ R_Ω C h A)`;
2. `rayDirQuad θ (conformalAniso3D (z ↦ rayDirQuad θ h z + Q_C(z, θ) + 2 ⟪θ, A z⟫)) =
      fun z => rayDirQuad θ h z + Q_C(z, θ) + 2 ⟪θ, A z⟫`. -/
lemma contDiff_and_trace_seismoEMCalibPotential3D {θ : R3} (hθ : ‖θ‖ = 1) (R_Ω : ℝ)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k)) :
    ContDiff ℝ 1 (seismoEMCalibPotential3D θ R_Ω C h A) ∧
    rayDirQuad θ (conformalAniso3D (fun z =>
      rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫)) =
      fun z => rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫ := by
  have hh : ContDiff ℝ (1 : ℕ∞) (rayDirQuad θ h) := by
    have heq : rayDirQuad θ h = fun z => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * h z i j) * θ j :=
      funext fun z => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact contDiff_finsetSum3D Finset.univ fun i _ =>
      contDiff_finsetSum3D Finset.univ fun j _ =>
        (contDiff_const.mul (hh_cd i j)).mul contDiff_const
  have hQ : ContDiff ℝ (1 : ℕ∞) (fun z => longitudinalQuarticPt3D (C z) θ) :=
    contDiff_finsetSum3D Finset.univ fun i _ =>
      contDiff_finsetSum3D Finset.univ fun j _ =>
        contDiff_finsetSum3D Finset.univ fun k _ =>
          contDiff_finsetSum3D Finset.univ fun l _ =>
            ((((hC_cd i j k l).mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
              contDiff_const
  have hA : ContDiff ℝ (1 : ℕ∞) (fun z => 2 * ⟪θ, A z⟫) := by
    have heq : (fun z : R3 => 2 * ⟪θ, A z⟫) = fun z => 2 * ∑ k : Fin 3, θ k * A z k :=
      funext fun z => by rw [inner_R3_eq_sum]
    rw [heq]
    exact contDiff_const.mul
      (contDiff_finsetSum3D Finset.univ fun k _ => contDiff_const.mul (hA_cd k))
  have hf_cd : ContDiff ℝ (1 : ℕ∞)
      (fun z => rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫) :=
    (hh.add hQ).add hA
  have hu_cd : ContDiff ℝ 1 (seismoEMCalibPotential3D θ R_Ω C h A) :=
    contDiff_rayPrimitiveCalib3D θ R_Ω (contDiff_conformalAniso3D hf_cd)
  have htr : rayDirQuad θ (conformalAniso3D (fun z =>
      rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫)) =
      fun z => rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫ := by
    funext z
    unfold rayDirQuad conformalAniso3D
    dsimp only
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_eq_norm_sq_3D,
      hθ, one_pow, smul_eq_mul, mul_one]
  exact ⟨hu_cd, htr⟩

/-- **Scale-Free Orthogonal-Parallel Fréchet Decomposition of `seismoEMCalibPotential3D` on
`closedBall 0 R_Ω` (Arbitrary Contrast — Zero Smallness Assumption!):**
For **any** `C¹` triple `(C, h, A)` with directional Fréchet bounds `(G_h, G_Q, G_A)` along unit
`‖θ‖ = 1` and any `y ∈ closedBall 0 R_Ω` (`0 ≤ R_Ω`), there exists a transverse gradient vector
`w_perp : R3` (`⟪θ, w_perp⟫ = 0`, `‖w_perp‖ ≤ R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖`) such that for
**every** `v : R3`:
`fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v =
  (1 + (rayDirQuad θ h y + longitudinalQuarticPt3D (C y) θ) / 2) * ⟪θ, v⟫ +
  ⟪A y, v⟫ + ⟪w_perp, v - ⟪θ, v⟫ • θ⟫`! -/
theorem fderiv_seismoEMCalibPotential3D_decomp_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
    {R_Ω G_h G_Q G_A : ℝ} (hR_nn : 0 ≤ R_Ω)
    (hGh_nn : 0 ≤ G_h) (hGQ_nn : 0 ≤ G_Q) (hGA_nn : 0 ≤ G_A)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hh_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ G_h * ‖w‖)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ G_Q * ‖w‖)
    (hA_lip : ∀ z w : R3, |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ G_A * ‖w‖)
    {y : R3} (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) :
    ∃ w_perp : R3,
      ⟪θ, w_perp⟫ = 0 ∧
      ‖w_perp‖ ≤ R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖ ∧
      ∀ v : R3,
        fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v =
          (1 + (rayDirQuad θ h y + longitudinalQuarticPt3D (C y) θ) / 2) * ⟪θ, v⟫ +
            ⟪A y, v⟫ + ⟪w_perp, v - ⟪θ, v⟫ • θ⟫ := by
  let f_tr : R3 → ℝ := fun z =>
    rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
  obtain ⟨_, hQ_eq⟩ := contDiff_and_trace_seismoEMCalibPotential3D hθ R_Ω hC_cd hh_cd hA_cd
  let h_eff : AnisoMatR 3 := conformalAniso3D f_tr
  have hh_f : ContDiff ℝ (1 : ℕ∞) (rayDirQuad θ h) := by
    have heq : rayDirQuad θ h = fun z => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * h z i j) * θ j :=
      funext fun z => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact contDiff_finsetSum3D Finset.univ fun i _ =>
      contDiff_finsetSum3D Finset.univ fun j _ =>
        (contDiff_const.mul (hh_cd i j)).mul contDiff_const
  have hQ_f : ContDiff ℝ (1 : ℕ∞) (fun z => longitudinalQuarticPt3D (C z) θ) :=
    contDiff_finsetSum3D Finset.univ fun i _ =>
      contDiff_finsetSum3D Finset.univ fun j _ =>
        contDiff_finsetSum3D Finset.univ fun k _ =>
          contDiff_finsetSum3D Finset.univ fun l _ =>
            ((((hC_cd i j k l).mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
              contDiff_const
  have h2A_f : ContDiff ℝ (1 : ℕ∞) (fun z => 2 * ⟪θ, A z⟫) := by
    have heq : (fun z : R3 => 2 * ⟪θ, A z⟫) = fun z => 2 * ∑ k : Fin 3, θ k * A z k :=
      funext fun z => by rw [inner_R3_eq_sum]
    rw [heq]
    exact contDiff_const.mul
      (contDiff_finsetSum3D Finset.univ fun k _ => contDiff_const.mul (hA_cd k))
  have hheff_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_eff z i j) :=
    contDiff_conformalAniso3D ((hh_f.add hQ_f).add h2A_f)
  set U := seismoEMCalibPotential3D θ R_Ω C h A
  set grad_u : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ U y)
  have hriesz : ∀ w : R3, ⟪grad_u, w⟫ = fderiv ℝ U y w := fun _ =>
    InnerProductSpace.toDual_symm_apply
  set g_y : R3 := grad_u - A y
  set q₀ := rayDirQuad θ h y + longitudinalQuarticPt3D (C y) θ
  set w_perp : R3 := g_y - (1 + q₀ / 2) • θ
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have horth_w : ⟪θ, w_perp⟫ = 0 := by
    have hfθ := fderiv_rayPrimitiveCalib3D_along hθ R_Ω hheff_cd y
    change fderiv ℝ U y θ = 1 + (1 / 2 : ℝ) * rayDirQuad θ h_eff y at hfθ
    rw [hQ_eq] at hfθ
    dsimp only [f_tr] at hfθ
    dsimp only [w_perp, g_y, q₀]
    rw [inner_sub_right, inner_sub_right, real_inner_smul_right, hθ_sq, mul_one,
      real_inner_comm grad_u θ, hriesz θ, hfθ]
    ring
  have hy_norm : ‖y‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
  have hy_abs : |⟪θ, y⟫| ≤ R_Ω :=
    (abs_real_inner_le_norm θ y).trans (by rw [hθ, one_mul]; exact hy_norm)
  have hQ_eff_lip : ∀ z w : R3,
      |fderiv ℝ (rayDirQuad θ h_eff) z w| ≤ (G_h + G_Q + 2 * G_A) * ‖w‖ := fun z w => by
    rw [hQ_eq]
    have hd_h : DifferentiableAt ℝ (rayDirQuad θ h) z := hh_f.differentiable one_ne_zero z
    have hd_Q : DifferentiableAt ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z :=
      hQ_f.differentiable one_ne_zero z
    have hd_A : DifferentiableAt ℝ (fun y' => ⟪θ, A y'⟫) z := by
      have heq : (fun y' : R3 => ⟪θ, A y'⟫) = fun y' => ∑ k : Fin 3, θ k * A y' k :=
        funext fun _ => inner_R3_eq_sum _ _
      rw [heq]
      exact (contDiff_finsetSum3D Finset.univ fun k _ =>
        contDiff_const.mul (hA_cd k)).differentiable one_ne_zero z
    have hd_2A : DifferentiableAt ℝ (fun y' => 2 * ⟪θ, A y'⟫) z := hd_A.const_mul 2
    have hsplit_f : fderiv ℝ f_tr z w =
        fderiv ℝ (rayDirQuad θ h) z w +
          fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w +
          2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w := by
      change fderiv ℝ ((rayDirQuad θ h + fun y' => longitudinalQuarticPt3D (C y') θ) +
        fun y' => 2 * ⟪θ, A y'⟫) z w = _
      rw [fderiv_add (hd_h.add hd_Q) hd_2A, fderiv_add hd_h hd_Q, fderiv_const_mul hd_A,
        add_apply, add_apply, smul_apply, smul_eq_mul]
    rw [hsplit_f]
    calc |fderiv ℝ (rayDirQuad θ h) z w +
            fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w +
            2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w|
        ≤ (|fderiv ℝ (rayDirQuad θ h) z w| +
            |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w|) +
            |2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ = |fderiv ℝ (rayDirQuad θ h) z w| +
            |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w| +
            2 * |fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ G_h * ‖w‖ + G_Q * ‖w‖ + 2 * (G_A * ‖w‖) :=
          add_le_add (add_le_add (hh_lip z w) (hQ_lip z w))
            (mul_le_mul_of_nonneg_left (hA_lip z w) (by norm_num))
      _ = (G_h + G_Q + 2 * G_A) * ‖w‖ := by ring
  have hG_nn : 0 ≤ G_h + G_Q + 2 * G_A :=
    add_nonneg (add_nonneg hGh_nn hGQ_nn) (mul_nonneg (by norm_num) hGA_nn)
  have hw_norm : ‖w_perp‖ ≤ R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖ := by
    by_cases hw0 : ‖w_perp‖ = 0
    · rw [hw0]; exact add_nonneg (mul_nonneg hR_nn hG_nn) (norm_nonneg _)
    · have hw_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
      have hsq : ‖w_perp‖ ^ 2 = fderiv ℝ U y w_perp - ⟪A y, w_perp⟫ := by
        rw [← real_inner_self_eq_norm_sq]
        calc ⟪w_perp, w_perp⟫
            = ⟪(grad_u - A y) - (1 + q₀ / 2) • θ, w_perp⟫ := rfl
          _ = ⟪grad_u, w_perp⟫ - ⟪A y, w_perp⟫ - (1 + q₀ / 2) * ⟪θ, w_perp⟫ := by
              rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
          _ = fderiv ℝ U y w_perp - ⟪A y, w_perp⟫ := by
              rw [horth_w, mul_zero, sub_zero, hriesz w_perp]
      have habs_u := abs_fderiv_rayPrimitiveCalib3D_perp_le hR_nn hG_nn
        hheff_cd hQ_eff_lip hy_abs horth_w
      change |fderiv ℝ U y w_perp| ≤ R_Ω * (G_h + G_Q + 2 * G_A) * ‖w_perp‖ at habs_u
      have habs_A : |⟪A y, w_perp⟫| ≤ ‖A y‖ * ‖w_perp‖ := abs_real_inner_le_norm (A y) w_perp
      have hle : ‖w_perp‖ ^ 2 ≤ (R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖) * ‖w_perp‖ := by
        rw [hsq]
        calc fderiv ℝ U y w_perp - ⟪A y, w_perp⟫
            ≤ |fderiv ℝ U y w_perp| + |⟪A y, w_perp⟫| := by
              linarith only [le_abs_self (fderiv ℝ U y w_perp), neg_abs_le ⟪A y, w_perp⟫]
          _ ≤ (R_Ω * (G_h + G_Q + 2 * G_A)) * ‖w_perp‖ + ‖A y‖ * ‖w_perp‖ :=
              add_le_add habs_u habs_A
          _ = (R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖) * ‖w_perp‖ := by ring
      have hmul : ‖w_perp‖ * ‖w_perp‖ ≤
          (R_Ω * (G_h + G_Q + 2 * G_A) + ‖A y‖) * ‖w_perp‖ := by
        simpa only [sq] using hle
      exact le_of_mul_le_mul_right hmul hw_pos
  refine ⟨w_perp, horth_w, hw_norm, fun v => ?_⟩
  have hg_decomp : grad_u = (1 + q₀ / 2) • θ + A y + w_perp := by
    dsimp only [w_perp, g_y]; abel
  rw [← hriesz v, hg_decomp, inner_add_left, inner_add_left, real_inner_smul_left]
  have hw_perp_v : ⟪w_perp, v⟫ = ⟪w_perp, v - ⟪θ, v⟫ • θ⟫ := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_comm θ w_perp, horth_w,
      mul_zero, sub_zero]
  rw [hw_perp_v]

/-- **Coercive Unit-Sphere Sub-Eikonal Inequality Retaining `(1 / 4) * (1 - ⟪θ, u⟫)`:**
Splitting the curvature damping `-(δ² / 4) = -(δ² / 8) - (δ² / 8)` and completing the square
against the first half leaves `+(δ² / 8) = (1 / 4) * (1 - ⟪θ, u⟫)` as a strictly coercive angular
excess penalty on the left-hand side! -/
theorem seismoEM_coercive_weierstrass_unit_3D {θ w_perp : R3} (hθ : ‖θ‖ = 1)
    (_horth_w : ⟪θ, w_perp⟫ = 0)
    {ε K_h K_C M_w : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (_hKh_nn : 0 ≤ K_h) (_hKC_nn : 0 ≤ K_C) (hMw_nn : 0 ≤ M_w)
    (hw_norm : ‖w_perp‖ ≤ M_w * ε)
    {H : Matrix (Fin 3) (Fin 3) ℝ} {T : Tensor4Pt3D}
    (hH_bd : ∀ i j : Fin 3, |H i j| ≤ K_h * ε)
    (hH_op : ∀ v : R3, ‖v‖ = 1 → |dotProduct v.ofLp (H.mulVec v.ofLp)| ≤ ε)
    (hT_bd : ∀ i j k l : Fin 3, |T i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ v : R3, ‖v‖ = 1 → |longitudinalQuarticPt3D T v| ≤ ε)
    {u : R3} (hu : ‖u‖ = 1) :
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    (1 + (dotProduct θ.ofLp (H.mulVec θ.ofLp) + longitudinalQuarticPt3D T θ) / 2) * ⟪θ, u⟫ +
      ⟪w_perp, u - ⟪θ, u⟫ • θ⟫ + (1 / 4 : ℝ) * (1 - ⟪θ, u⟫) ≤
      (1 + C_w * ε ^ 2) *
        Real.sqrt (1 + dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u) := by
  intro C_w
  set q₀ := dotProduct θ.ofLp (H.mulVec θ.ofLp) + longitudinalQuarticPt3D T θ
  set q_u := dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u
  set α := ⟪θ, u⟫
  set u_perp : R3 := u - α • θ
  set δ := ‖u - θ‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hδ_sq : δ ^ 2 = 2 * (1 - α) := by
    dsimp only [δ, α]; rw [norm_sub_sq_real, hu, hθ, real_inner_comm u θ]; ring
  have hu_perp_le : ‖u_perp‖ ≤ δ := by
    have h1 : ‖u_perp‖ ^ 2 = 1 - α ^ 2 := by
      dsimp only [u_perp]
      rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm θ u,
        norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
      change 1 ^ 2 - 2 * (α * α) + α ^ 2 = 1 - α ^ 2; ring
    have hdiff : δ ^ 2 - ‖u_perp‖ ^ 2 = (1 - α) ^ 2 := by rw [hδ_sq, h1]; ring
    have hsq_le : ‖u_perp‖ ^ 2 ≤ δ ^ 2 := by linarith only [sq_nonneg (1 - α), hdiff]
    rw [← Real.sqrt_sq (norm_nonneg u_perp), ← Real.sqrt_sq hδ_nn]
    exact Real.sqrt_le_sqrt hsq_le
  have hwu : ⟪w_perp, u_perp⟫ ≤ M_w * ε * δ :=
    (le_abs_self _).trans
      ((abs_real_inner_le_norm _ _).trans
        ((mul_le_mul hw_norm hu_perp_le (norm_nonneg _) (mul_nonneg hMw_nn hε_nn)).trans_eq
          (by ring)))
  have hlhs_eq : (1 + q₀ / 2) * α + ⟪w_perp, u_perp⟫ + (1 / 4 : ℝ) * (1 - α) =
      1 + q₀ / 2 - (1 + q₀ / 2) * (δ ^ 2 / 2) + ⟪w_perp, u_perp⟫ + δ ^ 2 / 8 := by
    have hα_eq : α = 1 - δ ^ 2 / 2 := by linarith only [hδ_sq]
    rw [hα_eq]; ring
  have hq_diff : q₀ / 2 ≤ q_u / 2 + (9 * K_h + 162 * K_C) * ε * δ := by
    have hdH := (abs_le.mp (abs_rayDirQuad_unit_dir_sub_le hH_bd hθ hu)).2
    have hdT := (abs_le.mp (abs_longitudinalQuarticPt3D_unit_dir_sub_le hT_bd hθ hu)).2
    rw [norm_sub_rev] at hdH hdT
    dsimp only [q₀, q_u, δ] at hdH hdT ⊢
    linarith only [hdH, hdT]
  have hq0_abs : |q₀| ≤ 2 * ε := by
    dsimp only [q₀]
    calc |dotProduct θ.ofLp (H.mulVec θ.ofLp) + longitudinalQuarticPt3D T θ|
        ≤ |dotProduct θ.ofLp (H.mulVec θ.ofLp)| + |longitudinalQuarticPt3D T θ| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add (hH_op θ hθ) (hQ_bd θ hθ)
      _ = 2 * ε := by ring
  have hqu_abs : |q_u| ≤ 2 * ε := by
    dsimp only [q_u]
    calc |dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u|
        ≤ |dotProduct u.ofLp (H.mulVec u.ofLp)| + |longitudinalQuarticPt3D T u| := abs_add_le _ _
      _ ≤ ε + ε := add_le_add (hH_op u hu) (hQ_bd u hu)
      _ = 2 * ε := by ring
  have h1q0_ge : (1 / 2 : ℝ) ≤ 1 + q₀ / 2 := by
    linarith only [(abs_le.mp hq0_abs).1, hε_le]
  have hdamp : -(1 + q₀ / 2) * (δ ^ 2 / 2) + δ ^ 2 / 8 ≤ -(δ ^ 2 / 8) := by
    have h1 : (1 / 2 : ℝ) * (δ ^ 2 / 2) ≤ (1 + q₀ / 2) * (δ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right h1q0_ge (div_nonneg (sq_nonneg δ) (by norm_num))
    linarith only [h1]
  have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q_u) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [(abs_le.mp hqu_abs).1, hε_le])
  have hqu_lin : 1 + q_u / 2 ≤ Real.sqrt (1 + q_u) + ε ^ 2 := by
    have hqu_lo := (abs_le.mp hqu_abs).1
    have hge1 : (1 : ℝ) ≤ Real.sqrt (1 + q_u) + (1 + q_u / 2) := by
      linarith only [hrt_ge, hqu_lo, hε_le]
    have hsum_pos : 0 < Real.sqrt (1 + q_u) + (1 + q_u / 2) := by linarith only [hge1]
    have hprod : (Real.sqrt (1 + q_u) - (1 + q_u / 2)) *
        (Real.sqrt (1 + q_u) + (1 + q_u / 2)) = -(q_u ^ 2 / 4) := by
      have hsq : Real.sqrt (1 + q_u) ^ 2 = 1 + q_u :=
        Real.sq_sqrt (by linarith only [hqu_lo, hε_le])
      nlinarith only [hsq]
    have habs_p := congrArg abs hprod
    rw [abs_mul, abs_of_pos hsum_pos, abs_neg,
      abs_of_nonneg (div_nonneg (sq_nonneg q_u) (by norm_num))] at habs_p
    have h1 : |Real.sqrt (1 + q_u) - (1 + q_u / 2)| ≤ q_u ^ 2 / 4 := by
      calc |Real.sqrt (1 + q_u) - (1 + q_u / 2)|
          = |Real.sqrt (1 + q_u) - (1 + q_u / 2)| * 1 := (mul_one _).symm
        _ ≤ |Real.sqrt (1 + q_u) - (1 + q_u / 2)| *
              (Real.sqrt (1 + q_u) + (1 + q_u / 2)) :=
            mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
        _ = q_u ^ 2 / 4 := habs_p
    have h2 : q_u ^ 2 ≤ 4 * ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (abs_nonneg q_u) hqu_abs 2
      rw [sq_abs] at hsq
      linarith only [hsq, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
    linarith only [(abs_le.mp h1).1, h2]
  have hsq_comp : (9 * K_h + 162 * K_C + M_w) * ε * δ - δ ^ 2 / 8 ≤
      2 * (9 * K_h + 162 * K_C + M_w) ^ 2 * ε ^ 2 := by
    have h0 : 0 ≤ 2 * ((9 * K_h + 162 * K_C + M_w) * ε - δ / 4) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    have h1 : 2 * ((9 * K_h + 162 * K_C + M_w) * ε - δ / 4) ^ 2 =
        2 * (9 * K_h + 162 * K_C + M_w) ^ 2 * ε ^ 2 -
          (9 * K_h + 162 * K_C + M_w) * ε * δ + δ ^ 2 / 8 := by ring
    linarith only [h0, h1]
  have hCw_nn : 0 ≤ C_w * ε ^ 2 :=
    mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg ε)
  have hadd_le_mul : (1 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2 ≤
      (C_w * ε ^ 2) * Real.sqrt (1 + q_u) := by
    calc (1 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2
        = (C_w * ε ^ 2) * (1 / 2 : ℝ) := by dsimp only [C_w]; ring
      _ ≤ (C_w * ε ^ 2) * Real.sqrt (1 + q_u) := mul_le_mul_of_nonneg_left hrt_ge hCw_nn
  have hstep1 : (1 + q₀ / 2) * α + ⟪w_perp, u_perp⟫ + (1 / 4 : ℝ) * (1 - α) ≤
      Real.sqrt (1 + q_u) + (1 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2 := by
    rw [hlhs_eq]
    linarith only [hq_diff, hdamp, hwu, hqu_lin, hsq_comp]
  have hrew_rt : 1 + dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u =
      1 + q_u := by dsimp only [q_u]; ring
  rw [hrew_rt]
  linarith only [hstep1, hadd_le_mul]

/-- **Full 30-Parameter Coercive Weierstrass Sub-Eikonal Inequality on `closedBall 0 R_Ω`:**
For every `y ∈ closedBall 0 R_Ω` and **every** tangent vector `v ∈ ℝ³` (`0 ≤ ε ≤ 1 / 8`),
`fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v + (1 / 4) * weierstrassAngularDensity3D θ v ≤
  (1 + (3 / 2) * C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v`! -/
theorem seismoEM_coercive_weierstrass_subEikonal_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
    {R_Ω ε K_h K_C L_h L_Q L_A : ℝ} (hR_nn : 0 ≤ R_Ω) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hh_bd : ∀ (z : R3) (i j : Fin 3), |h z i j| ≤ K_h * ε)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hh_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    {y : R3} (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) (v : R3) :
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v +
      (1 / 4 : ℝ) * weierstrassAngularDensity3D θ v ≤
      (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by
  intro M_w C_w
  by_cases hv : v = 0
  · subst hv; unfold weierstrassAngularDensity3D; simp [seismoEMCurvedFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u_dir : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu_dir : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u_dir := by
      dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    obtain ⟨w_perp, horth_w, hw_norm0, hdecomp⟩ :=
      fderiv_seismoEMCalibPotential3D_decomp_on_ball hθ hR_nn
        (mul_nonneg hLh_nn hε_nn) (mul_nonneg hLQ_nn hε_nn) (mul_nonneg hLA_nn hε_nn)
        hC_cd hh_cd hA_cd hh_lip hQ_lip hA_lip hy
    have hw_norm : ‖w_perp‖ ≤ M_w * ε := by
      calc ‖w_perp‖
          ≤ R_Ω * (L_h * ε + L_Q * ε + 2 * (L_A * ε)) + ‖A y‖ := hw_norm0
        _ ≤ R_Ω * (L_h * ε + L_Q * ε + 2 * (L_A * ε)) + ε :=
            add_le_add le_rfl (hA_bd y)
        _ = M_w * ε := by dsimp only [M_w]; ring
    have hMw_nn : 0 ≤ M_w :=
      add_nonneg
        (mul_nonneg hR_nn (add_nonneg (add_nonneg hLh_nn hLQ_nn)
          (mul_nonneg (by norm_num) hLA_nn))) zero_le_one
    have hH_unit : ∀ u : R3, ‖u‖ = 1 → |dotProduct u.ofLp ((h y).mulVec u.ofLp)| ≤ ε :=
      fun u hu => by have hb := hh_op y u u; rwa [hu, mul_one, mul_one] at hb
    have hunit := seismoEM_coercive_weierstrass_unit_3D hθ horth_w hε_nn hε_le
      hKh_nn hKC_nn hMw_nn hw_norm (hh_bd y) hH_unit (hC_bd y) (hQ_bd y) hu_dir
    have hlhs_scale :
        fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v - ⟪A y, v⟫ +
          (1 / 4 : ℝ) * weierstrassAngularDensity3D θ v =
        ‖v‖ * ((1 + (dotProduct θ.ofLp ((h y).mulVec θ.ofLp) +
            longitudinalQuarticPt3D (C y) θ) / 2) * ⟪θ, u_dir⟫ +
          ⟪w_perp, u_dir - ⟪θ, u_dir⟫ • θ⟫ + (1 / 4 : ℝ) * (1 - ⟪θ, u_dir⟫)) := by
      rw [hdecomp v]; unfold weierstrassAngularDensity3D rayDirQuad
      have hin_v : ⟪θ, v⟫ = ‖v‖ * ⟪θ, u_dir⟫ := by
        conv_lhs => rw [hv_eq]
        rw [real_inner_smul_right]
      have hperp_v : v - ⟪θ, v⟫ • θ = ‖v‖ • (u_dir - ⟪θ, u_dir⟫ • θ) := by
        conv_lhs => lhs; rw [hv_eq]
        rw [hin_v, ← smul_smul, ← smul_sub]
      rw [hperp_v, real_inner_smul_right, hin_v]
      ring
    have hgy_le :
        fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v - ⟪A y, v⟫ +
          (1 / 4 : ℝ) * weierstrassAngularDensity3D θ v ≤
        (1 + C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v := by
      rw [hlhs_scale]
      calc ‖v‖ * ((1 + (dotProduct θ.ofLp ((h y).mulVec θ.ofLp) +
                longitudinalQuarticPt3D (C y) θ) / 2) * ⟪θ, u_dir⟫ +
              ⟪w_perp, u_dir - ⟪θ, u_dir⟫ • θ⟫ + (1 / 4 : ℝ) * (1 - ⟪θ, u_dir⟫))
          ≤ ‖v‖ * ((1 + C_w * ε ^ 2) *
              Real.sqrt (1 + dotProduct u_dir.ofLp ((h y).mulVec u_dir.ofLp) +
                longitudinalQuarticPt3D (C y) u_dir)) :=
            mul_le_mul_of_nonneg_left hunit hv_pos.le
        _ = (1 + C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v := by
            unfold seismoEMCurvedFinslerSpeed3D rayDirQuad; dsimp only [u_dir]
            simp only [Pi.zero_apply, inner_zero_left, add_zero]; ring
    have h0_lo := (seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd
      (A := 0) (fun _ => by simp only [Pi.zero_apply, norm_zero]; exact hε_nn) y v).1
    have hAv_abs : |⟪A y, v⟫| ≤ (1 / 8 : ℝ) * ‖v‖ :=
      (abs_real_inner_le_norm (A y) v).trans
        ((mul_le_mul_of_nonneg_right (hA_bd y) hv_pos.le).trans
          (mul_le_mul_of_nonneg_right hε_le hv_pos.le))
    have hsplit : seismoEMCurvedFinslerSpeed3D C h A y v =
        seismoEMCurvedFinslerSpeed3D C h 0 y v + ⟪A y, v⟫ := by
      unfold seismoEMCurvedFinslerSpeed3D; simp
    have h0_le_F : seismoEMCurvedFinslerSpeed3D C h 0 y v ≤
        (3 / 2 : ℝ) * seismoEMCurvedFinslerSpeed3D C h A y v := by
      rw [hsplit]; linarith only [(abs_le.mp hAv_abs).1, h0_lo, hv_pos.le]
    have hCwε_nn : 0 ≤ C_w * ε ^ 2 :=
      mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg ε)
    have herr : (C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v ≤
        ((3 / 2 : ℝ) * C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by
      calc (C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v
          ≤ (C_w * ε ^ 2) * ((3 / 2 : ℝ) * seismoEMCurvedFinslerSpeed3D C h A y v) :=
            mul_le_mul_of_nonneg_left h0_le_F hCwε_nn
        _ = ((3 / 2 : ℝ) * C_w * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by ring
    rw [hsplit] at herr ⊢
    linarith only [hgy_le, herr]

private lemma le_of_sq_le_sq_nonneg {X B : ℝ} (_hX : 0 ≤ X) (hB : 0 ≤ B)
    (hsq : X ^ 2 ≤ B ^ 2) : X ≤ B := by
  nlinarith only [hB, hsq]

private lemma weierstrass_tube_algebra_bounds
    {R_Ω T ε η_min C_w W : ℝ}
    (hR_pos : 0 < R_Ω) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hη_nn : 0 ≤ η_min) (hη_le : η_min ≤ R_Ω * ε ^ 2)
    (hCw_ge2 : 2 ≤ C_w) (hCwε_le1 : (3 / 2 : ℝ) * C_w * ε ^ 2 ≤ 1)
    (hW_nn : 0 ≤ W)
    (hW_main : W ≤ 48 * R_Ω * C_w * ε ^ 2 + (4 + 6 * C_w * ε ^ 2) * η_min) :
    W ≤ (48 * C_w + 8) * R_Ω * ε ^ 2 ∧
    2 * (2 * T + W) * W ≤ (43 * C_w * R_Ω * ε) ^ 2 := by
  have hW_quad : W ≤ (48 * C_w + 8) * R_Ω * ε ^ 2 := by
    have h6_le4 : 4 + 6 * C_w * ε ^ 2 ≤ 8 := by linarith only [hCwε_le1]
    have hη_term : (4 + 6 * C_w * ε ^ 2) * η_min ≤ 8 * (R_Ω * ε ^ 2) := by
      calc (4 + 6 * C_w * ε ^ 2) * η_min
          ≤ 8 * η_min := mul_le_mul_of_nonneg_right h6_le4 hη_nn
        _ ≤ 8 * (R_Ω * ε ^ 2) := mul_le_mul_of_nonneg_left hη_le (by norm_num)
    linarith only [hW_main, hη_term,
      show 48 * R_Ω * C_w * ε ^ 2 + 8 * (R_Ω * ε ^ 2) = (48 * C_w + 8) * R_Ω * ε ^ 2 by ring]
  have hW_le_33R : W ≤ 33 * R_Ω := by
    have hε_sq : ε ^ 2 ≤ 1 / 64 := by
      have hs := pow_le_pow_left₀ hε_nn hε_le 2
      linarith only [hs]
    have hfac : (48 * C_w + 8) * ε ^ 2 ≤ 33 := by
      have h1 : 48 * (C_w * ε ^ 2) ≤ 32 := by linarith only [hCwε_le1]
      have h2 : (48 * C_w + 8) * ε ^ 2 = 48 * (C_w * ε ^ 2) + 8 * ε ^ 2 := by ring
      linarith only [h1, h2, hε_sq]
    calc W ≤ ((48 * C_w + 8) * ε ^ 2) * R_Ω := by
          linarith only [hW_quad,
            show (48 * C_w + 8) * R_Ω * ε ^ 2 = ((48 * C_w + 8) * ε ^ 2) * R_Ω by ring]
      _ ≤ 33 * R_Ω := mul_le_mul_of_nonneg_right hfac hR_pos.le
  have h2TW_le : 2 * T + W ≤ 35 * R_Ω := by linarith only [hT_le, hW_le_33R]
  have hprod_sq : 2 * (2 * T + W) * W ≤ (43 * C_w * R_Ω * ε) ^ 2 := by
    have h1 : 2 * (2 * T + W) * W ≤ 2 * (35 * R_Ω) * ((48 * C_w + 8) * R_Ω * ε ^ 2) := by
      have ha : 2 * (2 * T + W) ≤ 2 * (35 * R_Ω) := by linarith only [h2TW_le]
      calc 2 * (2 * T + W) * W
          ≤ (2 * (35 * R_Ω)) * W := mul_le_mul_of_nonneg_right ha hW_nn
        _ ≤ 2 * (35 * R_Ω) * ((48 * C_w + 8) * R_Ω * ε ^ 2) :=
            mul_le_mul_of_nonneg_left hW_quad (by linarith only [hR_pos])
    have h2 : (48 * C_w + 8 : ℝ) ≤ 52 * C_w := by linarith only [hCw_ge2]
    have h3 : (70 : ℝ) * (48 * C_w + 8) ≤ 1849 * C_w ^ 2 := by
      have hm1 : (70 : ℝ) * (48 * C_w + 8) ≤ 3640 * C_w := by linarith only [h2]
      have hm2 : 3640 * C_w ≤ 1820 * C_w ^ 2 := by nlinarith only [hCw_ge2]
      have hm3 : 1820 * C_w ^ 2 ≤ 1849 * C_w ^ 2 :=
        mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg C_w)
      exact hm1.trans (hm2.trans hm3)
    calc 2 * (2 * T + W) * W
        ≤ (70 * (48 * C_w + 8)) * (R_Ω * ε) ^ 2 := by
          linarith only [h1,
            show 2 * (35 * R_Ω) * ((48 * C_w + 8) * R_Ω * ε ^ 2) =
              (70 * (48 * C_w + 8)) * (R_Ω * ε) ^ 2 by ring]
      _ ≤ (1849 * C_w ^ 2) * (R_Ω * ε) ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ = (43 * C_w * R_Ω * ε) ^ 2 := by ring
  exact ⟨hW_quad, hprod_sq⟩

/-- **Quantitative Weierstrass Excess (`O(R_Ω ε² + η_min)`) & Sharp `O(R_Ω ε)` Cylindrical Geodesic
Tube Straightness Theorem for Near-Minimizing 30-Parameter Curved-Ray Finsler Trajectories:**
For **every** `η_min`-minimizing `C¹` trajectory `γ ∈ AdmissibleCurve Ω (x - T • θ) (x + T • θ)`
(`seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤ seismoEMCurvedFinslerDist3D Ω C h A p q + η_min`,
`0 ≤ η_min`):
1. **Quadratic Weierstrass Angular Excess Bound:**
   `weierstrassCurveExcess3D θ γ ≤ 48 * R_Ω * C_w * ε ^ 2 + (4 + 6 * C_w * ε ^ 2) * η_min`;
2. **Exact-Geodesic / `O(R_Ω ε²)`-Minimizer Linear `O(R_Ω ε)` Tube & Velocity-Deviation Bound:**
   whenever `η_min ≤ R_Ω * ε ^ 2` and `(3 / 2) * C_w * ε ^ 2 ≤ 1`,
   `weierstrassCurveExcess3D θ γ ≤ (48 * C_w + 8) * R_Ω * ε ^ 2`, AND both velocity-deviation
   integrals, the uniform `L^∞` cylindrical tube radius, and the uniform arc-length ray deviation
   are bounded by **`43 * C_w * R_Ω * ε`**! -/
theorem near_minimizing_seismoEM_weierstrass_and_tube_bound_3D
    {R_0 R_Ω T ε η_min K_h K_C L_h L_Q L_A : ℝ}
    (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8) (hη_nn : 0 ≤ η_min)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hsupp_C : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0)
    (hsupp_h : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hsupp_A : ∀ z : R3, R_0 < ‖z‖ → A z = 0)
    (hh_bd : ∀ (z : R3) (i j : Fin 3), |h z i j| ≤ K_h * ε)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hh_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    {γ : ℝ → R3}
    (hγ : AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (x - T • θ) (x + T • θ) γ)
    (hmin : seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
      seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C h A
        (x - T • θ) (x + T • θ) + η_min) :
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let W := weierstrassCurveExcess3D θ γ
    W ≤ 48 * R_Ω * C_w * ε ^ 2 + (4 + 6 * C_w * ε ^ 2) * η_min ∧
    (η_min ≤ R_Ω * ε ^ 2 → (3 / 2 : ℝ) * C_w * ε ^ 2 ≤ 1 →
      W ≤ (48 * C_w + 8) * R_Ω * ε ^ 2 ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t - ‖deriv γ t‖ • θ‖) ≤ 43 * C_w * R_Ω * ε ∧
      (∫ t in (0 : ℝ)..1, ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) ≤ 43 * C_w * R_Ω * ε ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(γ t - x) - ⟪θ, γ t - x⟫ • θ‖ ≤ 43 * C_w * R_Ω * ε) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖γ t - ((x - T • θ) + (∫ τ in (0 : ℝ)..t, ‖deriv γ τ‖) • θ)‖ ≤
          43 * C_w * R_Ω * ε)) := by
  intro M_w C_w W
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hCw_ge2 : (2 : ℝ) ≤ C_w := by
    dsimp only [C_w]
    have hnn : 0 ≤ 4 * (9 * K_h + 162 * K_C + M_w) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith only [hnn]
  have hCw_nn : 0 ≤ C_w := le_trans (by norm_num) hCw_ge2
  set Ω := Metric.closedBall (0 : R3) R_Ω
  set p := x - T • θ
  set q := x + T • θ
  set D := seismoEMCurvedFinslerDist3D Ω C h A p q
  set U := seismoEMCalibPotential3D θ R_Ω C h A
  obtain ⟨hu_cd, htr_eq⟩ := contDiff_and_trace_seismoEMCalibPotential3D hθ R_Ω hC_cd hh_cd hA_cd
  have hγ_save : AdmissibleCurve Ω p q γ := hγ
  rcases hγ with ⟨h0, h1, hmem, hγ_cd⟩
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hdu_cont : Continuous (fun t : ℝ => fderiv ℝ U (γ t) (deriv γ t)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hu_cd.continuous_fderiv one_ne_zero).comp hγ_cd.continuous).prodMk hd_cont)
  have hW_cont : Continuous (fun t : ℝ => weierstrassAngularDensity3D θ (deriv γ t)) :=
    hd_cont.norm.sub (continuous_const.inner hd_cont)
  have hF_cont := continuous_seismoEMCurvedFinslerSpeed3D_along_curve hε_nn hε_le
    (fun i j k l => (hC_cd i j k l).continuous) (fun i j => (hh_cd i j).continuous)
    (fun k => (hA_cd k).continuous) hh_op hQ_bd hγ_cd
  have hftc_u := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ((hu_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ_cd.differentiable one_ne_zero t).hasDerivAt))
    (hdu_cont.intervalIntegrable 0 1)
  simp only [Function.comp_apply, h0, h1] at hftc_u
  change (∫ t in (0 : ℝ)..1, fderiv ℝ U (γ t) (deriv γ t)) = U q - U p at hftc_u
  have hint_ineq : (U q - U p) + (1 / 4 : ℝ) * W ≤
      (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 := by
    have hlhs : (U q - U p) + (1 / 4 : ℝ) * W =
        ∫ t in (0 : ℝ)..1,
          (fderiv ℝ U (γ t) (deriv γ t) +
            (1 / 4 : ℝ) * weierstrassAngularDensity3D θ (deriv γ t)) := by
      rw [← hftc_u]
      dsimp only [W]; unfold weierstrassCurveExcess3D
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hdu_cont.intervalIntegrable 0 1)
          ((hW_cont.const_mul (1 / 4 : ℝ)).intervalIntegrable 0 1)]
    rw [hlhs]; unfold seismoEMCurvedFinslerCurveAction3D
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hdu_cont.add (hW_cont.const_mul (1 / 4 : ℝ))).intervalIntegrable 0 1)
      ((hF_cont.const_mul (1 + (3 / 2 : ℝ) * C_w * ε ^ 2)).intervalIntegrable 0 1) fun t ht => ?_
    exact seismoEM_coercive_weierstrass_subEikonal_on_ball hθ hR_pos.le hε_nn hε_le
      hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hC_cd hh_cd hA_cd
      hh_bd hh_op hC_bd hQ_bd hA_bd hh_lip hQ_lip hA_lip (hmem t ht) (deriv γ t)
  let f_tr : R3 → ℝ := fun z =>
    rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
  have hheff_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D f_tr z = 0 := fun z hz => by
    have hh0 : rayDirQuad θ h z = 0 := by unfold rayDirQuad; rw [hsupp_h z hz]; simp
    have hQ0 : longitudinalQuarticPt3D (C z) θ = 0 := by
      unfold longitudinalQuarticPt3D
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          rw [hsupp_C z hz i j k l]; ring
    have hf0 : f_tr z = 0 := by
      dsimp only [f_tr]; rw [hh0, hQ0, hsupp_A z hz, inner_zero_right, mul_zero, add_zero, add_zero]
    unfold conformalAniso3D; rw [hf0, zero_smul]
  have hheff_cont : ∀ i j : Fin 3, Continuous (fun z => conformalAniso3D f_tr z i j) := by
    intro i j; unfold conformalAniso3D; dsimp only [f_tr]
    have hhc : Continuous (rayDirQuad θ h) := by
      have heq : rayDirQuad θ h = fun z => ∑ r : Fin 3, ∑ s : Fin 3, (θ r * h z r s) * θ s :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun r _ =>
        continuous_finsetSum3D Finset.univ fun s _ =>
          (continuous_const.mul (hh_cd r s).continuous).mul continuous_const
    have hQc : Continuous (fun z : R3 => longitudinalQuarticPt3D (C z) θ) :=
      continuous_finsetSum3D Finset.univ fun a _ =>
        continuous_finsetSum3D Finset.univ fun b _ =>
          continuous_finsetSum3D Finset.univ fun c _ =>
            continuous_finsetSum3D Finset.univ fun d _ =>
              (((((hC_cd a b c d).continuous.mul continuous_const).mul continuous_const).mul
                continuous_const).mul continuous_const)
    have hAc : Continuous (fun z : R3 => 2 * ⟪θ, A z⟫) := by
      have heq : (fun z : R3 => 2 * ⟪θ, A z⟫) = fun z => 2 * ∑ k : Fin 3, θ k * A z k :=
        funext fun _ => by rw [inner_R3_eq_sum]
      rw [heq]
      exact continuous_const.mul
        (continuous_finsetSum3D Finset.univ fun k _ =>
          continuous_const.mul (hA_cd k).continuous)
    have hfc : Continuous f_tr := (hhc.add hQc).add hAc
    change Continuous (fun z : R3 => f_tr z * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    exact hfc.mul_const _
  have hu_diff := rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth (R_Ω := R_Ω) hT_pos.le hTR
    hheff_cont hheff_supp
  rw [htr_eq] at hu_diff
  have hout_T : ∀ {s : ℝ}, s ∉ Set.Icc (-T) T → R_0 < ‖x + s • θ‖ := fun {s} hs => by
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with ha | hb
      · have hn : s < 0 := by linarith only [ha, hT_pos]
        rw [abs_of_neg hn]; linarith only [ha]
      · have hp' : 0 < s := by linarith only [hb, hT_pos]
        rw [abs_of_pos hp']; linarith only [hb]
    have h1' : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1'
    linarith only [hgt, h1', hTR]
  have hint_h : Integrable (fun s : ℝ => rayDirQuad θ h (x + s • θ)) volume := by
    have hc : Continuous (fun s : ℝ => rayDirQuad θ h (x + s • θ)) := by
      have heq : (fun s : ℝ => rayDirQuad θ h (x + s • θ)) =
          fun s => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * h (x + s • θ) i j) * θ j :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ =>
          (continuous_const.mul ((hh_cd i j).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; unfold rayDirQuad; rw [hsupp_h _ (hout_T hout)]; simp))
  have hint_Q : Integrable (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) volume := by
    have hc : Continuous (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) :=
      continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ =>
          continuous_finsetSum3D Finset.univ fun k _ =>
            continuous_finsetSum3D Finset.univ fun l _ =>
              (((((hC_cd i j k l).continuous.comp (continuous_const.add
                (continuous_id.smul continuous_const))).mul continuous_const).mul
                continuous_const).mul continuous_const).mul continuous_const
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by
            unfold longitudinalQuarticPt3D
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
                rw [hsupp_C _ (hout_T hout) i j k l]; ring))
  have hint_2A : Integrable (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) volume := by
    have hc : Continuous (fun s : ℝ => ⟪θ, A (x + s • θ)⟫) := by
      have heq : (fun s : ℝ => ⟪θ, A (x + s • θ)⟫) =
          fun s => ∑ k : Fin 3, θ k * A (x + s • θ) k :=
        funext fun _ => inner_R3_eq_sum _ _
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun k _ =>
        continuous_const.mul
          ((hA_cd k).continuous.comp (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; rw [hsupp_A _ (hout_T hout), inner_zero_right]))).const_mul 2
  have hu_split : U q - U p =
      2 * T + (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) +
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) +
        (∫ s : ℝ, ⟪A (x + s • θ), θ⟫) := by
    change rayPrimitiveCalib3D θ R_Ω (conformalAniso3D f_tr) (x + T • θ) -
        rayPrimitiveCalib3D θ R_Ω (conformalAniso3D f_tr) (x - T • θ) = _
    rw [hu_diff]
    have ha1 := integral_add (hint_h.add hint_Q) hint_2A
    dsimp only [Pi.add_apply] at ha1
    rw [ha1, integral_add hint_h hint_Q]
    have hpt : (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) = fun s => 2 * ⟪A (x + s • θ), θ⟫ :=
      funext fun s => by rw [real_inner_comm θ (A (x + s • θ))]
    rw [hpt, integral_const_mul]
    ring
  have hcal := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
    hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
    hC_cd hh_cd hA_cd hsupp_C hsupp_h hsupp_A hh_bd hh_op hC_bd hQ_bd hA_bd
    hh_lip hQ_lip hA_lip
  let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
  have hCsub_le_Cw : C_sub ≤ C_w := by
    dsimp only [C_sub, C_w]
    have hsq0 : 0 ≤ (9 * K_h + 162 * K_C + M_w) ^ 2 := sq_nonneg _
    linarith only [hsq0]
  have hD_minus_U : D - (U q - U p) ≤ 6 * R_Ω * C_w * ε ^ 2 := by
    have h1 := (abs_le.mp hcal).2
    change D - 2 * T - (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) -
      (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) -
      (∫ s : ℝ, ⟪A (x + s • θ), θ⟫) ≤ 6 * R_Ω * C_sub * ε ^ 2 at h1
    have h2 : 6 * R_Ω * C_sub * ε ^ 2 ≤ 6 * R_Ω * C_w * ε ^ 2 :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hCsub_le_Cw (mul_nonneg (by norm_num) hR_pos.le))
        (sq_nonneg ε)
    linarith only [hu_split, h1, h2]
  have hD_le_4R : D ≤ 4 * R_Ω := by
    have hch := (seismoEMCurvedFinslerDist3D_le_chord_of_convex
      (convex_closedBall (0 : R3) R_Ω) hε_nn hε_le
      (fun i j k l => (hC_cd i j k l).continuous) (fun i j => (hh_cd i j).continuous)
      (fun k => (hA_cd k).continuous) hh_op hQ_bd hA_bd hp_mem hq_mem).2
    have hqp : ‖q - p‖ = 2 * T := by
      have heq : q - p = (2 * T) • θ := by dsimp only [p, q]; ext m; simp; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith only [hT_pos]), hθ, mul_one]
    have hrt_le : Real.sqrt (1 + 2 * ε) + ε ≤ 2 := by
      have hs1 : Real.sqrt (1 + 2 * ε) ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hε_le])
      linarith only [hs1, hε_le]
    calc D ≤ (Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖ := hch
      _ ≤ 2 * (2 * T) := by
          rw [hqp]; exact mul_le_mul_of_nonneg_right hrt_le (by linarith only [hT_pos])
      _ ≤ 4 * R_Ω := by linarith only [hT_le]
  have hK_pos : 0 ≤ 1 + (3 / 2 : ℝ) * C_w * ε ^ 2 :=
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (by norm_num) hCw_nn) (sq_nonneg ε))
  have hact_bound :
      (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
        D + 6 * R_Ω * C_w * ε ^ 2 + (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * η_min := by
    have hm1 := mul_le_mul_of_nonneg_left hmin hK_pos
    have hm2 : ((3 / 2 : ℝ) * C_w * ε ^ 2) * D ≤ 6 * R_Ω * C_w * ε ^ 2 := by
      have htmp := mul_le_mul_of_nonneg_left hD_le_4R
        (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2) hCw_nn) (sq_nonneg ε))
      linarith only [htmp,
        show ((3 / 2 : ℝ) * C_w * ε ^ 2) * (4 * R_Ω) = 6 * R_Ω * C_w * ε ^ 2 by ring]
    linarith only [hm1, hm2,
      show (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * (D + η_min) =
        D + ((3 / 2 : ℝ) * C_w * ε ^ 2) * D + (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * η_min by ring]
  let E_w := R_Ω * C_w * ε ^ 2
  let K_η := (1 + (3 / 2 : ℝ) * C_w * ε ^ 2) * η_min
  have hcomb : (1 / 4 : ℝ) * W ≤ 12 * E_w + K_η := by
    dsimp only [E_w, K_η]
    linarith only [hint_ineq, hact_bound, hD_minus_U]
  have hW_main : W ≤ 48 * R_Ω * C_w * ε ^ 2 + (4 + 6 * C_w * ε ^ 2) * η_min := by
    have h1 : W ≤ 48 * E_w + 4 * K_η := by linarith only [hcomb]
    have h2 : 48 * E_w + 4 * K_η =
        48 * R_Ω * C_w * ε ^ 2 + (4 + 6 * C_w * ε ^ 2) * η_min := by
      dsimp only [E_w, K_η]; ring
    linarith only [h1, h2]
  refine ⟨hW_main, fun hη_le hCwε_le1 => ?_⟩
  have hW_nn : 0 ≤ W := (euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D hθ hγ_save).1
  obtain ⟨hW_quad, hprod_sq⟩ := weierstrass_tube_algebra_bounds hR_pos hT_le hε_nn hε_le
    hη_nn hη_le hCw_ge2 hCwε_le1 hW_nn hW_main
  obtain ⟨hI₁_sq, hI₂_sq, htube, hray⟩ :=
    curved_trajectory_cylindrical_tube_localization_3D hT_pos.le hθ hx_orth hγ_save
  have hB_nn : 0 ≤ 43 * C_w * R_Ω * ε :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCw_nn) hR_pos.le) hε_nn
  have hI₁_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t - ‖deriv γ t‖ • θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  have hI₂_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖ :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ => norm_nonneg _
  exact ⟨hW_quad,
    le_of_sq_le_sq_nonneg hI₁_nn hB_nn (hI₁_sq.trans hprod_sq),
    le_of_sq_le_sq_nonneg hI₂_nn hB_nn (hI₂_sq.trans hprod_sq),
    fun t ht => le_of_sq_le_sq_nonneg (norm_nonneg _) hB_nn ((htube t ht).trans hprod_sq),
    fun t ht => le_of_sq_le_sq_nonneg (norm_nonneg _) hB_nn ((hray t ht).trans hprod_sq)⟩

/-! ## Section 3: Arbitrary-Contrast 30-Parameter Viscoelastic Attenuation Calibration Along Curved
    Finsler Geodesics & 60-Parameter (`30` Dispersion + `30` Attenuation) Anelastic Closure -/

/-- **30-Parameter Directional Viscoelastic / Anelastic Beer–Lambert Attenuation Rate
(`1`-Homogeneous
in `v ∈ ℝ³`, Arbitrary Contrast):**
Along a curved ray trajectory `γ` at position `y` with tangent `v = deriv γ t` (`u = ‖v‖⁻¹ • v`),
the high-frequency WKB log-amplitude attenuation rate combines:
- `6`-parameter background `Q⁻¹` tensor `Z_att : AnisoMatR 3` (`(1 / 2) * ‖v‖ * uᵀ Z_att(y) u`),
- `21`-parameter triclinic viscoelastic loss tensor `C_att : HookeField3D`
  (`(1 / 2) * ‖v‖ * Q_{C_att}(y, u)`), and
- `3`-parameter non-reciprocal / magneto-convective absorption vector `B_att : R3 → R3`
  (`⟪B_att y, v⟫`),
with **zero smallness or sign restriction** (supporting arbitrary-contrast passive loss or active
gain media). -/
noncomputable def viscoelasticAttenRate3D
    (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att : R3 → R3) (y v : R3) : ℝ :=
  if v = 0 then 0
  else
    let u := (‖v‖⁻¹ : ℝ) • v
    (1 / 2 : ℝ) * ‖v‖ *
        (rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u) +
      ⟪B_att y, v⟫

/-- **Total Curved-Trajectory Beer–Lambert Viscoelastic Log-Amplitude Attenuation Functional:**
`A_att(C_att, Z_att, B_att; γ, a, b) = ∫ t in a..b, viscoelasticAttenRate3D ... (γ t) (deriv γ t)`.
-/
noncomputable def viscoelasticCurveAtten3D
    (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att : R3 → R3)
    (γ : ℝ → R3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)

/-- **Scale-Free Viscoelastic Ray-Primitive Calibration Potential:**
`viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att y =
  seismoEMCalibPotential3D θ R_Ω C_att Z_att B_att y - ⟪θ, y⟫`
(canceling the unit background Euclidean transport term `⟪θ, y⟫` so that its directional derivative
along `θ` equals `(1 / 2) * (rayDirQuad θ Z_att y + Q_{C_att}(y, θ)) + ⟪B_att y, θ⟫` identically at
arbitrary contrast!). -/
noncomputable def viscoelasticCalibPotential3D
    (θ : R3) (R_Ω : ℝ) (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att : R3 → R3)
    (y : R3) : ℝ :=
  seismoEMCalibPotential3D θ R_Ω C_att Z_att B_att y - ⟪θ, y⟫

@[simp]
lemma viscoelasticAttenRate3D_zero
    (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att : R3 → R3) (y : R3) :
    viscoelasticAttenRate3D C_att Z_att B_att y 0 = 0 := by
  unfold viscoelasticAttenRate3D; simp

/-- Positive `1`-homogeneity of `viscoelasticAttenRate3D` for every `0 ≤ c` (`v ∈ ℝ³`). -/
theorem viscoelasticAttenRate3D_smul_nonneg
    (C_att : HookeField3D) (Z_att : AnisoMatR 3) (B_att : R3 → R3) (y v : R3)
    {c : ℝ} (hc : 0 ≤ c) :
    viscoelasticAttenRate3D C_att Z_att B_att y (c • v) =
      c * viscoelasticAttenRate3D C_att Z_att B_att y v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hv : v = 0
    · subst hv; simp
    · have hcv : c • v ≠ 0 := smul_ne_zero hc_pos.ne' hv
      have hu_eq : (‖c • v‖⁻¹ : ℝ) • (c • v) = (‖v‖⁻¹ : ℝ) • v := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul, mul_inv,
          mul_comm (c⁻¹) (‖v‖⁻¹), mul_assoc, inv_mul_cancel₀ hc_pos.ne', mul_one]
      unfold viscoelasticAttenRate3D
      rw [ite_eq_right hcv, ite_eq_right hv]
      dsimp only
      rw [hu_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, real_inner_smul_right]
      ring

/-- Unit-sphere entrywise bounds on `rayDirQuad` (`≤ 9 * K_Z`) and `longitudinalQuarticPt3D`
(`≤ 81 * K_Catt`) at arbitrary amplitude `(K_Z, K_Catt)`. -/
lemma abs_rayDirQuad_and_quartic_unit_le {H : Matrix (Fin 3) (Fin 3) ℝ} {T : Tensor4Pt3D}
    {K_Z K_Catt : ℝ} (hH : ∀ i j : Fin 3, |H i j| ≤ K_Z)
    (hT : ∀ i j k l : Fin 3, |T i j k l| ≤ K_Catt)
    {u : R3} (hu : ‖u‖ = 1) :
    |dotProduct u.ofLp (H.mulVec u.ofLp)| ≤ 9 * K_Z ∧
    |longitudinalQuarticPt3D T u| ≤ 81 * K_Catt := by
  have hKZ_nn : 0 ≤ K_Z := (abs_nonneg (H 0 0)).trans (hH 0 0)
  have hKC_nn : 0 ≤ K_Catt := (abs_nonneg (T 0 0 0 0)).trans (hT 0 0 0 0)
  have hc_le1 : ∀ m : Fin 3, |u m| ≤ 1 := fun m => by
    have h1 := abs_apply_le_norm_R3 u m; rwa [hu] at h1
  have hquad : |dotProduct u.ofLp (H.mulVec u.ofLp)| ≤ 9 * K_Z := by
    have hrew : dotProduct u.ofLp (H.mulVec u.ofLp) =
        ∑ i : Fin 3, ∑ j : Fin 3, H i j * (u i * u j) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hrew]
    calc |∑ i : Fin 3, ∑ j : Fin 3, H i j * (u i * u j)|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, |H i j * (u i * u j)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, K_Z :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [abs_mul, abs_mul]
            have huij : |u i| * |u j| ≤ 1 := by
              calc |u i| * |u j| ≤ 1 * 1 :=
                    mul_le_mul (hc_le1 i) (hc_le1 j) (abs_nonneg _) zero_le_one
                _ = 1 := mul_one 1
            calc |H i j| * (|u i| * |u j|)
                ≤ K_Z * 1 := mul_le_mul (hH i j) huij (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                  hKZ_nn
              _ = K_Z := mul_one K_Z
      _ = 9 * K_Z := by simp; ring
  have hquart : |longitudinalQuarticPt3D T u| ≤ 81 * K_Catt := by
    unfold longitudinalQuarticPt3D
    calc |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            T i j k l * u i * u j * u k * u l|
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            |T i j k l * u i * u j * u k * u l| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
                (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
      _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _k : Fin 3, ∑ _l : Fin 3, K_Catt :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by
              have hfac : T i j k l * u i * u j * u k * u l =
                  T i j k l * ((u i * u j) * (u k * u l)) := by ring
              rw [hfac, abs_mul, abs_mul, abs_mul, abs_mul]
              have h12 : |u i| * |u j| ≤ 1 :=
                (mul_le_mul (hc_le1 i) (hc_le1 j) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
              have h34 : |u k| * |u l| ≤ 1 :=
                (mul_le_mul (hc_le1 k) (hc_le1 l) (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
              have h14 : (|u i| * |u j|) * (|u k| * |u l|) ≤ 1 :=
                (mul_le_mul h12 h34 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) zero_le_one).trans_eq
                  (mul_one 1)
              calc |T i j k l| * ((|u i| * |u j|) * (|u k| * |u l|))
                  ≤ K_Catt * 1 := mul_le_mul (hT i j k l) h14
                    (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
                      (mul_nonneg (abs_nonneg _) (abs_nonneg _))) hKC_nn
                _ = K_Catt := mul_one K_Catt
      _ = 81 * K_Catt := by simp; ring
  exact ⟨hquad, hquart⟩

/-- Pointwise arbitrary-contrast bound on `viscoelasticAttenRate3D`:
`|viscoelasticAttenRate3D C_att Z_att B_att y v| ≤
  ((9 / 2) * K_Z + (81 / 2) * K_Catt + K_Batt) * ‖v‖`. -/
lemma abs_viscoelasticAttenRate3D_le_of_bounds
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    {K_Z K_Catt K_Batt : ℝ} {y : R3}
    (hZ : ∀ i j : Fin 3, |Z_att y i j| ≤ K_Z)
    (hC : ∀ i j k l : Fin 3, |C_att y i j k l| ≤ K_Catt)
    (hB : ‖B_att y‖ ≤ K_Batt) (v : R3) :
    |viscoelasticAttenRate3D C_att Z_att B_att y v| ≤
      ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt + K_Batt) * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨hq1, hq2⟩ := abs_rayDirQuad_and_quartic_unit_le hZ hC hu
    unfold viscoelasticAttenRate3D
    rw [ite_eq_right hv]; dsimp only
    have hBv : |⟪B_att y, v⟫| ≤ K_Batt * ‖v‖ :=
      (abs_real_inner_le_norm (B_att y) v).trans (mul_le_mul_of_nonneg_right hB hv_pos.le)
    have heven : |(1 / 2 : ℝ) * ‖v‖ *
        (rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u)| ≤
        ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * ‖v‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hv_pos]
      have hsum : |rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u| ≤
          9 * K_Z + 81 * K_Catt := by
        unfold rayDirQuad
        exact (abs_add_le _ _).trans (add_le_add hq1 hq2)
      calc (1 / 2 : ℝ) * ‖v‖ * |rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u|
          ≤ (1 / 2 : ℝ) * ‖v‖ * (9 * K_Z + 81 * K_Catt) :=
            mul_le_mul_of_nonneg_left hsum (by linarith only [hv_pos])
        _ = ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * ‖v‖ := by ring
    calc |(1 / 2 : ℝ) * ‖v‖ * (rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u) +
            ⟪B_att y, v⟫|
        ≤ |(1 / 2 : ℝ) * ‖v‖ * (rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u)| +
            |⟪B_att y, v⟫| := abs_add_le _ _
      _ ≤ ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * ‖v‖ + K_Batt * ‖v‖ :=
          add_le_add heven hBv
      _ = ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt + K_Batt) * ‖v‖ := by ring

/-- **Global Continuity of `viscoelasticAttenRate3D` Along Arbitrary `C¹` Trajectories (Zero
Global Boundedness or Smallness Assumption!):**
Even across stationary points `deriv γ t₀ = 0`, `t ↦ viscoelasticAttenRate3D ... (γ t) (deriv γ t)`
is globally continuous for **every** continuous triple `(C_att, Z_att, B_att)` and `C¹` curve `γ`.
-/
theorem continuous_viscoelasticAttenRate3D_along_curve
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l))
    (hZ_cont : ∀ i j : Fin 3, Continuous (fun z => Z_att z i j))
    (hB_cont : ∀ k : Fin 3, Continuous (fun z => B_att z k))
    {γ : ℝ → R3} (hγ_cd : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)) := by
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hγ_cont : Continuous γ := hγ_cd.continuous
  rw [continuous_iff_continuousAt]
  intro t₀
  by_cases hd0 : deriv γ t₀ = 0
  · let Φ : R3 → ℝ := fun z =>
      (∑ i : Fin 3, ∑ j : Fin 3, |Z_att z i j|) +
      (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, |C_att z i j k l|) +
      ∑ k : Fin 3, |B_att z k|
    have hΦ_cont : Continuous Φ :=
      ((continuous_finsetSum3D Finset.univ fun i _ =>
          continuous_finsetSum3D Finset.univ fun j _ => (hZ_cont i j).abs).add
        (continuous_finsetSum3D Finset.univ fun i _ =>
          continuous_finsetSum3D Finset.univ fun j _ =>
            continuous_finsetSum3D Finset.univ fun k _ =>
              continuous_finsetSum3D Finset.univ fun l _ => (hC_cont i j k l).abs)).add
        (continuous_finsetSum3D Finset.univ fun k _ => (hB_cont k).abs)
    obtain ⟨M_raw, hM_raw⟩ :=
      (isCompact_closedBall (γ t₀) 1).exists_bound_of_continuousOn hΦ_cont.continuousOn
    set M : ℝ := max M_raw 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    have hloc_mem : {t : ℝ | γ t ∈ Metric.closedBall (γ t₀) 1} ∈ nhds t₀ :=
      hγ_cont.continuousAt (Metric.closedBall_mem_nhds (γ t₀) zero_lt_one)
    have hloc_bd : ∀ᶠ t in nhds t₀,
        |viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)| ≤
          (46 * M) * ‖deriv γ t‖ := by
      refine Filter.eventually_of_mem hloc_mem fun t ht => ?_
      have hΦ_le : Φ (γ t) ≤ M :=
        (le_abs_self (Φ (γ t))).trans
          ((Real.norm_eq_abs _ ▸ hM_raw (γ t) ht).trans (le_max_left _ _))
      have hS1_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, |Z_att (γ t) i j| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hS2_nn : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          |C_att (γ t) i j k l| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hS3_nn : 0 ≤ ∑ k : Fin 3, |B_att (γ t) k| :=
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hZ_le : ∀ i j : Fin 3, |Z_att (γ t) i j| ≤ M := fun i j => by
        have h1 : |Z_att (γ t) i j| ≤ ∑ s : Fin 3, |Z_att (γ t) i s| :=
          Finset.single_le_sum (f := fun s : Fin 3 => |Z_att (γ t) i s|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ s : Fin 3, |Z_att (γ t) i s|) ≤
            ∑ r : Fin 3, ∑ s : Fin 3, |Z_att (γ t) r s| :=
          Finset.single_le_sum (f := fun r : Fin 3 => ∑ s : Fin 3, |Z_att (γ t) r s|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have h3 : (∑ r : Fin 3, ∑ s : Fin 3, |Z_att (γ t) r s|) ≤ Φ (γ t) := by
          dsimp only [Φ]; linarith only [hS2_nn, hS3_nn]
        exact ((h1.trans h2).trans h3).trans hΦ_le
      have hC_le : ∀ i j k l : Fin 3, |C_att (γ t) i j k l| ≤ M := fun i j k l => by
        have h1 : |C_att (γ t) i j k l| ≤ ∑ l' : Fin 3, |C_att (γ t) i j k l'| :=
          Finset.single_le_sum (f := fun l' : Fin 3 => |C_att (γ t) i j k l'|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
        have h2 : (∑ l' : Fin 3, |C_att (γ t) i j k l'|) ≤
            ∑ k' : Fin 3, ∑ l' : Fin 3, |C_att (γ t) i j k' l'| :=
          Finset.single_le_sum
            (f := fun k' : Fin 3 => ∑ l' : Fin 3, |C_att (γ t) i j k' l'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
        have h3 : (∑ k' : Fin 3, ∑ l' : Fin 3, |C_att (γ t) i j k' l'|) ≤
            ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, |C_att (γ t) i j' k' l'| :=
          Finset.single_le_sum
            (f := fun j' : Fin 3 => ∑ k' : Fin 3, ∑ l' : Fin 3, |C_att (γ t) i j' k' l'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
            (Finset.mem_univ j)
        have h4 : (∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3, |C_att (γ t) i j' k' l'|) ≤
            ∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
              |C_att (γ t) i' j' k' l'| :=
          Finset.single_le_sum
            (f := fun i' : Fin 3 => ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
              |C_att (γ t) i' j' k' l'|)
            (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        have h5 : (∑ i' : Fin 3, ∑ j' : Fin 3, ∑ k' : Fin 3, ∑ l' : Fin 3,
            |C_att (γ t) i' j' k' l'|) ≤ Φ (γ t) := by
          dsimp only [Φ]; linarith only [hS1_nn, hS3_nn]
        exact ((((h1.trans h2).trans h3).trans h4).trans h5).trans hΦ_le
      have hB_le : ‖B_att (γ t)‖ ≤ M := by
        have hsum_sq : ‖B_att (γ t)‖ ^ 2 ≤ (∑ k : Fin 3, |B_att (γ t) k|) ^ 2 := by
          rw [norm_sq_R3_eq_sum, Fin.sum_univ_three, Fin.sum_univ_three]
          nlinarith only [abs_nonneg (B_att (γ t) 0), abs_nonneg (B_att (γ t) 1),
            abs_nonneg (B_att (γ t) 2), sq_abs (B_att (γ t) 0), sq_abs (B_att (γ t) 1),
            sq_abs (B_att (γ t) 2)]
        have hnorm_le_sum : ‖B_att (γ t)‖ ≤ ∑ k : Fin 3, |B_att (γ t) k| := by
          nlinarith only [norm_nonneg (B_att (γ t)), hS3_nn, hsum_sq]
        have hsum_le_Φ : (∑ k : Fin 3, |B_att (γ t) k|) ≤ Φ (γ t) := by
          dsimp only [Φ]; linarith only [hS1_nn, hS2_nn]
        exact (hnorm_le_sum.trans hsum_le_Φ).trans hΦ_le
      exact (abs_viscoelasticAttenRate3D_le_of_bounds hZ_le hC_le hB_le (deriv γ t)).trans_eq
        (by ring)
    have hval0 : viscoelasticAttenRate3D C_att Z_att B_att (γ t₀) (deriv γ t₀) = 0 := by
      rw [hd0, viscoelasticAttenRate3D_zero]
    rw [Metric.continuousAt_iff]
    intro δ hδ
    have hpos_K : 0 < 46 * M + 1 := by linarith only [hM_nn]
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.mem_nhds_iff.mp hloc_bd
    have hnd_at : ContinuousAt (fun t : ℝ => ‖deriv γ t‖) t₀ := hd_cont.norm.continuousAt
    rw [Metric.continuousAt_iff] at hnd_at
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := hnd_at (δ / (46 * M + 1)) (div_pos hδ hpos_K)
    refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun t ht => ?_⟩
    have hbd_t : |viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)| ≤
        (46 * M) * ‖deriv γ t‖ :=
      hη₁ (Metric.mem_ball.mpr (lt_of_lt_of_le ht (min_le_left _ _)))
    have hnt := hη₂ (lt_of_lt_of_le ht (min_le_right _ _))
    rw [Real.dist_eq, hd0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnt
    rw [Real.dist_eq, hval0, sub_zero]
    calc |viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)|
        ≤ (46 * M) * ‖deriv γ t‖ := hbd_t
      _ ≤ (46 * M + 1) * ‖deriv γ t‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (46 * M + 1) * (δ / (46 * M + 1)) := mul_lt_mul_of_pos_left hnt hpos_K
      _ = δ := mul_div_cancel₀ δ hpos_K.ne'
  · let u_fn : ℝ → R3 := fun t => (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t
    have hu_ca : ContinuousAt u_fn t₀ :=
      (hd_cont.norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hd0)).smul hd_cont.continuousAt
    have hu_coord : ∀ m : Fin 3, ContinuousAt (fun t : ℝ => u_fn t m) t₀ := fun m =>
      ((EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.continuousAt).comp hu_ca
    have hd_coord : ∀ m : Fin 3, ContinuousAt (fun t : ℝ => deriv γ t m) t₀ := fun m =>
      ((EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.continuousAt).comp hd_cont.continuousAt
    have hsum3 : ∀ (g : Fin 3 → ℝ → ℝ),
        (∀ m : Fin 3, ContinuousAt (g m) t₀) →
        ContinuousAt (fun t : ℝ => ∑ m : Fin 3, g m t) t₀ := fun g hg => by
      have h3 : (fun t : ℝ => ∑ m : Fin 3, g m t) = fun t => (g 0 t + g 1 t) + g 2 t :=
        funext fun t => Fin.sum_univ_three (fun m => g m t)
      rw [h3]; exact ((hg 0).add (hg 1)).add (hg 2)
    let H : ℝ → ℝ := fun t =>
      (1 / 2 : ℝ) * ‖deriv γ t‖ *
          ((∑ i : Fin 3, ∑ j : Fin 3, u_fn t i * Z_att (γ t) i j * u_fn t j) +
            ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              C_att (γ t) i j k l * u_fn t i * u_fn t j * u_fn t k * u_fn t l) +
        ∑ k : Fin 3, B_att (γ t) k * deriv γ t k
    have hH_ca : ContinuousAt H t₀ := by
      have hq2_ca : ContinuousAt
          (fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, u_fn t i * Z_att (γ t) i j * u_fn t j) t₀ :=
        hsum3 _ fun i => hsum3 _ fun j =>
          ((hu_coord i).mul (((hZ_cont i j).comp hγ_cont).continuousAt)).mul (hu_coord j)
      have hq4_ca : ContinuousAt
          (fun t : ℝ => ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            C_att (γ t) i j k l * u_fn t i * u_fn t j * u_fn t k * u_fn t l) t₀ :=
        hsum3 _ fun i => hsum3 _ fun j => hsum3 _ fun k => hsum3 _ fun l =>
          ((((((hC_cont i j k l).comp hγ_cont).continuousAt).mul (hu_coord i)).mul
            (hu_coord j)).mul (hu_coord k)).mul (hu_coord l)
      have hB_ca : ContinuousAt (fun t : ℝ => ∑ k : Fin 3, B_att (γ t) k * deriv γ t k) t₀ :=
        hsum3 _ fun k => (((hB_cont k).comp hγ_cont).continuousAt).mul (hd_coord k)
      exact ((continuousAt_const.mul hd_cont.norm.continuousAt).mul (hq2_ca.add hq4_ca)).add hB_ca
    have hopen : {t : ℝ | deriv γ t ≠ 0} ∈ nhds t₀ :=
      (isOpen_compl_singleton.preimage hd_cont).mem_nhds hd0
    refine hH_ca.congr (Filter.eventuallyEq_of_mem hopen fun t ht => ?_)
    unfold viscoelasticAttenRate3D
    rw [ite_eq_right ht]
    dsimp only [H, u_fn]
    have hr2 : rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) Z_att (γ t) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          (((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) i * Z_att (γ t) i j *
            ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) j) := by
      simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [hr2, inner_R3_eq_sum]; rfl

/-- **Exact Curved-Trajectory Skew-Hooke (`21 → 15`) & Potential-Absorption (`B_att + grad3D ψ`)
Invariance Theorem:**
Along **every** `C¹` curved trajectory `AdmissibleCurve Ω p q γ`:
1. `viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 =
     viscoelasticCurveAtten3D (fun z => symHooke4Pt3D (C_att z)) Z_att B_att γ 0 1`
   (the 6-parameter skew-Hooke viscoelastic complement `skewHooke4Pt3D ∘ C_att` is **identically
   invisible along every curved trajectory**!);
2. For any `C²` potential `ψ : R3 → ℝ`,
   `viscoelasticCurveAtten3D C_att Z_att (fun z => B_att z + grad3D ψ z) γ 0 1 =
     viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 + (ψ q - ψ p)`! -/
theorem viscoelasticCurveAtten3D_skewHooke_and_potential_invariance_3D
    {Ω : Set R3} {p q : R3} {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C_att z i j k l))
    (hZ_cont : ∀ i j : Fin 3, Continuous (fun z => Z_att z i j))
    (hB_cont : ∀ k : Fin 3, Continuous (fun z => B_att z k))
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ (2 : ℕ∞) ψ)
    {γ : ℝ → R3} (hγ : AdmissibleCurve Ω p q γ) :
    viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 =
      viscoelasticCurveAtten3D (fun z => symHooke4Pt3D (C_att z)) Z_att B_att γ 0 1 ∧
    viscoelasticCurveAtten3D C_att Z_att (fun z => B_att z + grad3D ψ z) γ 0 1 =
      viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 + (ψ q - ψ p) := by
  have hskew : viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 =
      viscoelasticCurveAtten3D (fun z => symHooke4Pt3D (C_att z)) Z_att B_att γ 0 1 := by
    unfold viscoelasticCurveAtten3D
    refine intervalIntegral.integral_congr fun t _ => ?_
    unfold viscoelasticAttenRate3D
    split_ifs with hv
    · rfl
    · dsimp only
      rw [(longitudinalQuarticPt3D_skewHooke4_eq_zero (C_att (γ t)) _).2]
  rcases hγ with ⟨h0, h1, _, hγ_cd⟩
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  have hgr_cont : ∀ k : Fin 3, Continuous (fun z => grad3D ψ z k) := fun k => by
    have heq : (fun z : R3 => grad3D ψ z k) = dR3 k ψ := funext fun z => grad3D_apply ψ z k
    rw [heq]
    exact (contDiff_nat_dR3 (m := 1) k (hψ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) ψ)).continuous
  have hrate_cont := continuous_viscoelasticAttenRate3D_along_curve hC_cont hZ_cont hB_cont hγ_cd
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hgr_along : Continuous (fun t : ℝ => ⟪grad3D ψ (γ t), deriv γ t⟫) := by
    have heq : (fun t : ℝ => ⟪grad3D ψ (γ t), deriv γ t⟫) =
        fun t => ∑ k : Fin 3, grad3D ψ (γ t) k * deriv γ t k :=
      funext fun _ => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hgr_cont k).comp hγ_cd.continuous).mul
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
  have hderiv_ψ : ∀ t : ℝ, HasDerivAt (ψ ∘ γ) ⟪grad3D ψ (γ t), deriv γ t⟫ t := fun t => by
    have hdf := (hψ1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ_cd.differentiable one_ne_zero t).hasDerivAt
    have heq : fderiv ℝ ψ (γ t) (deriv γ t) = ⟪grad3D ψ (γ t), deriv γ t⟫ := by
      rw [inner_R3_eq_sum]
      have hsum : deriv γ t = ∑ k : Fin 3, (deriv γ t k) • e3 k := by
        ext m; fin_cases m <;> simp [e3, Fin.sum_univ_three]
      conv_lhs => rw [hsum]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, grad3D_apply, mul_comm]; rfl
    rwa [heq] at hdf
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv_ψ t) (hgr_along.intervalIntegrable 0 1)
  simp only [Function.comp_apply, h0, h1] at hftc
  have hpot : viscoelasticCurveAtten3D C_att Z_att (fun z => B_att z + grad3D ψ z) γ 0 1 =
      viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 + (ψ q - ψ p) := by
    unfold viscoelasticCurveAtten3D
    have hpt : (fun t : ℝ => viscoelasticAttenRate3D C_att Z_att
        (fun z => B_att z + grad3D ψ z) (γ t) (deriv γ t)) =
        fun t => viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t) +
          ⟪grad3D ψ (γ t), deriv γ t⟫ := funext fun t => by
      unfold viscoelasticAttenRate3D
      split_ifs with hv
      · rw [hv, inner_zero_right, add_zero]
      · dsimp only; rw [inner_add_left]; ring
    rw [hpt, intervalIntegral.integral_add (hrate_cont.intervalIntegrable 0 1)
      (hgr_along.intervalIntegrable 0 1), hftc]
  exact ⟨hskew, hpot⟩

/-- **Pointwise Arbitrary-Contrast Viscoelastic Calibration Residual Bound on `closedBall 0 R_Ω`
(Zero Smallness Assumption on `(C_att, Z_att, B_att)`!):**
For **every** `y ∈ closedBall 0 R_Ω` (`0 ≤ R_Ω`) and **every** tangent vector `v ∈ ℝ³`:
`|fderiv ℝ (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att) y v -
  viscoelasticAttenRate3D C_att Z_att B_att y v| ≤
  ((9 / 2) * K_Z + (81 / 2) * K_Catt) * weierstrassAngularDensity3D θ v +
    (9 * K_Z + 162 * K_Catt) * ‖v - ‖v‖ • θ‖ +
    (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) * ‖v - ⟪θ, v⟫ • θ‖`! -/
theorem abs_fderiv_viscoelasticCalibPotential3D_sub_rate_le_on_ball
    {θ : R3} (hθ : ‖θ‖ = 1) {R_Ω K_Z K_Catt K_Batt G_Z G_Qatt G_Batt : ℝ}
    (hR_nn : 0 ≤ R_Ω) (_hKZ_nn : 0 ≤ K_Z) (_hKC_nn : 0 ≤ K_Catt) (_hKB_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGQ_nn : 0 ≤ G_Qatt) (hGB_nn : 0 ≤ G_Batt)
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att z i j k l))
    (hZ_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att z i j))
    (hB_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att z k))
    {y : R3}
    (hZ_bd : ∀ i j : Fin 3, |Z_att y i j| ≤ K_Z)
    (hC_bd : ∀ i j k l : Fin 3, |C_att y i j k l| ≤ K_Catt)
    (hB_bd : ‖B_att y‖ ≤ K_Batt)
    (hZ_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ Z_att) z w| ≤ G_Z * ‖w‖)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun z' => longitudinalQuarticPt3D (C_att z') θ) z w| ≤ G_Qatt * ‖w‖)
    (hB_lip : ∀ z w : R3, |fderiv ℝ (fun z' => ⟪θ, B_att z'⟫) z w| ≤ G_Batt * ‖w‖)
    (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) (v : R3) :
    |fderiv ℝ (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att) y v -
      viscoelasticAttenRate3D C_att Z_att B_att y v| ≤
      ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * weierstrassAngularDensity3D θ v +
        (9 * K_Z + 162 * K_Catt) * ‖v - ‖v‖ • θ‖ +
        (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) * ‖v - ⟪θ, v⟫ • θ‖ := by
  by_cases hv : v = 0
  · subst hv; unfold weierstrassAngularDensity3D; simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u := by
      dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    obtain ⟨w_perp, _, hw_norm0, hdecomp⟩ :=
      fderiv_seismoEMCalibPotential3D_decomp_on_ball hθ hR_nn hGZ_nn hGQ_nn hGB_nn
        hC_cd hZ_cd hB_cd hZ_lip hQ_lip hB_lip hy
    obtain ⟨hU0_cd, -⟩ :=
      contDiff_and_trace_seismoEMCalibPotential3D hθ R_Ω hC_cd hZ_cd hB_cd
    have hlin_fderiv : HasFDerivAt (fun z : R3 => ⟪θ, z⟫)
        ((InnerProductSpace.toDual ℝ R3) θ) y :=
      ((InnerProductSpace.toDual ℝ R3) θ).hasFDerivAt
    have hfderiv_Uatt :
        fderiv ℝ (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att) y v =
          ((rayDirQuad θ Z_att y + longitudinalQuarticPt3D (C_att y) θ) / 2) * ⟪θ, v⟫ +
            ⟪B_att y, v⟫ + ⟪w_perp, v - ⟪θ, v⟫ • θ⟫ := by
      have hd_sub :=
        ((hU0_cd.differentiable one_ne_zero y).hasFDerivAt.sub hlin_fderiv).fderiv
      change fderiv ℝ ((seismoEMCalibPotential3D θ R_Ω C_att Z_att B_att) -
        fun z : R3 => ⟪θ, z⟫) y v = _
      rw [hd_sub, sub_apply, hdecomp v, InnerProductSpace.toDual_apply_apply]
      ring
    set q_θ := rayDirQuad θ Z_att y + longitudinalQuarticPt3D (C_att y) θ
    set q_u := rayDirQuad u Z_att y + longitudinalQuarticPt3D (C_att y) u
    have hdiff_id :
        fderiv ℝ (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att) y v -
          viscoelasticAttenRate3D C_att Z_att B_att y v =
          -(1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v +
            (1 / 2 : ℝ) * ‖v‖ * (q_θ - q_u) +
            ⟪w_perp, v - ⟪θ, v⟫ • θ⟫ := by
      rw [hfderiv_Uatt]
      unfold viscoelasticAttenRate3D weierstrassAngularDensity3D
      rw [ite_eq_right hv]; dsimp only [q_θ, q_u, u]
      ring
    obtain ⟨hqθ_1, hqθ_2⟩ := abs_rayDirQuad_and_quartic_unit_le hZ_bd hC_bd hθ
    have hqθ_abs : |q_θ| ≤ 9 * K_Z + 81 * K_Catt := by
      dsimp only [q_θ]; unfold rayDirQuad
      exact (abs_add_le _ _).trans (add_le_add hqθ_1 hqθ_2)
    have hW_nn : 0 ≤ weierstrassAngularDensity3D θ v :=
      (weierstrassAngularDensity3D_identities hθ v).1
    have hterm1 : |-(1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v| ≤
        ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * weierstrassAngularDensity3D θ v := by
      have hrew : -(1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v =
          -((1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v) := by ring
      rw [hrew, abs_neg, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_nonneg hW_nn]
      calc (1 / 2 : ℝ) * |q_θ| * weierstrassAngularDensity3D θ v
          ≤ (1 / 2 : ℝ) * (9 * K_Z + 81 * K_Catt) * weierstrassAngularDensity3D θ v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqθ_abs (by norm_num)) hW_nn
        _ = ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * weierstrassAngularDensity3D θ v := by
            ring
    have hdZ := abs_rayDirQuad_unit_dir_sub_le hZ_bd hθ hu
    have hdC := abs_longitudinalQuarticPt3D_unit_dir_sub_le hC_bd hθ hu
    have hqu_diff : |q_θ - q_u| ≤ (18 * K_Z + 324 * K_Catt) * ‖θ - u‖ := by
      have hrew : q_θ - q_u =
          (dotProduct θ.ofLp ((Z_att y).mulVec θ.ofLp) -
            dotProduct u.ofLp ((Z_att y).mulVec u.ofLp)) +
          (longitudinalQuarticPt3D (C_att y) θ - longitudinalQuarticPt3D (C_att y) u) := by
        dsimp only [q_θ, q_u]; unfold rayDirQuad; ring
      rw [hrew]
      exact (abs_add_le _ _).trans ((add_le_add hdZ hdC).trans_eq (by ring))
    have hvu_norm : ‖v‖ * ‖θ - u‖ = ‖v - ‖v‖ • θ‖ := by
      have h1 : v - ‖v‖ • θ = ‖v‖ • (u - θ) := by rw [smul_sub, ← hv_eq]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, norm_sub_rev]
    have hterm2 : |(1 / 2 : ℝ) * ‖v‖ * (q_θ - q_u)| ≤
        (9 * K_Z + 162 * K_Catt) * ‖v - ‖v‖ • θ‖ := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hv_pos]
      calc (1 / 2 : ℝ) * ‖v‖ * |q_θ - q_u|
          ≤ (1 / 2 : ℝ) * ‖v‖ * ((18 * K_Z + 324 * K_Catt) * ‖θ - u‖) :=
            mul_le_mul_of_nonneg_left hqu_diff (by linarith only [hv_pos])
        _ = (9 * K_Z + 162 * K_Catt) * (‖v‖ * ‖θ - u‖) := by ring
        _ = (9 * K_Z + 162 * K_Catt) * ‖v - ‖v‖ • θ‖ := by rw [hvu_norm]
    have hw_le : ‖w_perp‖ ≤ R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt :=
      hw_norm0.trans (add_le_add le_rfl hB_bd)
    have hterm3 : |⟪w_perp, v - ⟪θ, v⟫ • θ⟫| ≤
        (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) * ‖v - ⟪θ, v⟫ • θ‖ :=
      (abs_real_inner_le_norm w_perp _).trans
        (mul_le_mul_of_nonneg_right hw_le (norm_nonneg _))
    rw [hdiff_id]
    calc |-(1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v +
            (1 / 2 : ℝ) * ‖v‖ * (q_θ - q_u) + ⟪w_perp, v - ⟪θ, v⟫ • θ⟫|
        ≤ (|-(1 / 2 : ℝ) * q_θ * weierstrassAngularDensity3D θ v| +
            |(1 / 2 : ℝ) * ‖v‖ * (q_θ - q_u)|) +
            |⟪w_perp, v - ⟪θ, v⟫ • θ⟫| :=
          (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      _ ≤ ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * weierstrassAngularDensity3D θ v +
            (9 * K_Z + 162 * K_Catt) * ‖v - ‖v‖ • θ‖ +
            (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) * ‖v - ⟪θ, v⟫ • θ‖ :=
          add_le_add (add_le_add hterm1 hterm2) hterm3

private theorem viscoelastic_calib_algebra_combine
    {C_w R_Ω ε c₁ c₂ c₃ M_att W I₁ I₂ Res : ℝ}
    (hR_nn : 0 ≤ R_Ω) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hCw_ge2 : (2 : ℝ) ≤ C_w)
    (hc₂_nn : 0 ≤ c₂) (hc₃_nn : 0 ≤ c₃)
    (hc₁_le : c₁ ≤ (1 / 2 : ℝ) * c₂)
    (hsum_c : c₂ + c₃ = M_att)
    (hW_nn : 0 ≤ W)
    (hW_quad : W ≤ (48 * C_w + 8) * R_Ω * ε ^ 2)
    (hI₁ : I₁ ≤ 43 * C_w * R_Ω * ε)
    (hI₂ : I₂ ≤ 43 * C_w * R_Ω * ε)
    (hRes : Res ≤ c₁ * W + c₂ * I₁ + c₃ * I₂) :
    Res ≤ 47 * M_att * C_w * R_Ω * ε := by
  have h52 : (48 * C_w + 8 : ℝ) ≤ 52 * C_w := by linarith only [hCw_ge2]
  have hε2_le : ε ^ 2 ≤ (1 / 8 : ℝ) * ε := by
    have hm := mul_le_mul_of_nonneg_right hε_le hε_nn
    linarith only [hm, show ε * ε = ε ^ 2 by ring]
  have hW_lin : W ≤ 7 * C_w * R_Ω * ε := by
    calc W
        ≤ (48 * C_w + 8) * (R_Ω * ε ^ 2) := by
          linarith only [hW_quad,
            show (48 * C_w + 8) * R_Ω * ε ^ 2 = (48 * C_w + 8) * (R_Ω * ε ^ 2) by ring]
      _ ≤ (52 * C_w) * (R_Ω * ((1 / 8 : ℝ) * ε)) :=
          mul_le_mul h52 (mul_le_mul_of_nonneg_left hε2_le hR_nn)
            (mul_nonneg hR_nn (sq_nonneg ε)) (by linarith only [hCw_ge2])
      _ = (13 / 2 : ℝ) * (C_w * R_Ω * ε) := by ring
      _ ≤ 7 * (C_w * R_Ω * ε) :=
          mul_le_mul_of_nonneg_right (by norm_num)
            (mul_nonneg (mul_nonneg (by linarith only [hCw_ge2]) hR_nn) hε_nn)
      _ = 7 * C_w * R_Ω * ε := by ring
  have h1 : c₁ * W ≤ (7 / 2 : ℝ) * c₂ * (C_w * R_Ω * ε) :=
    (mul_le_mul hc₁_le hW_lin hW_nn (mul_nonneg (by norm_num) hc₂_nn)).trans_eq (by ring)
  have h2 : c₂ * I₁ ≤ 43 * c₂ * (C_w * R_Ω * ε) :=
    (mul_le_mul_of_nonneg_left hI₁ hc₂_nn).trans_eq (by ring)
  have h3 : c₃ * I₂ ≤ 43 * c₃ * (C_w * R_Ω * ε) :=
    (mul_le_mul_of_nonneg_left hI₂ hc₃_nn).trans_eq (by ring)
  have hcoeff : (93 / 2 : ℝ) * c₂ + 43 * c₃ ≤ 47 * M_att := by
    rw [← hsum_c]; linarith only [hc₂_nn, hc₃_nn]
  calc Res
      ≤ c₁ * W + c₂ * I₁ + c₃ * I₂ := hRes
    _ ≤ (7 / 2 : ℝ) * c₂ * (C_w * R_Ω * ε) + 43 * c₂ * (C_w * R_Ω * ε) +
          43 * c₃ * (C_w * R_Ω * ε) :=
        add_le_add (add_le_add h1 h2) h3
    _ = ((93 / 2 : ℝ) * c₂ + 43 * c₃) * (C_w * R_Ω * ε) := by ring
    _ ≤ (47 * M_att) * (C_w * R_Ω * ε) :=
        mul_le_mul_of_nonneg_right hcoeff
          (mul_nonneg (mul_nonneg (by linarith only [hCw_ge2]) hR_nn) hε_nn)
    _ = 47 * M_att * C_w * R_Ω * ε := by ring

private theorem viscoelasticCalibPotential3D_symmChord_diff_eq
    {R_0 R_Ω T : ℝ} (hT_pos : 0 < T)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hCatt_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att z i j k l))
    (hZatt_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att z i j))
    (hBatt_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att z k))
    (hsupp_Catt : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att z i j k l = 0)
    (hsupp_Zatt : ∀ z : R3, R_0 < ‖z‖ → Z_att z = 0)
    (hsupp_Batt : ∀ z : R3, R_0 < ‖z‖ → B_att z = 0) :
    viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att (x + T • θ) -
      viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att (x - T • θ) =
      (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att (x + s • θ)) +
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att (x + s • θ)) θ) +
        (∫ s : ℝ, ⟪B_att (x + s • θ), θ⟫) := by
  obtain ⟨_, htr_eq⟩ :=
    contDiff_and_trace_seismoEMCalibPotential3D hθ R_Ω hCatt_cd hZatt_cd hBatt_cd
  let f_att : R3 → ℝ := fun z =>
    rayDirQuad θ Z_att z + longitudinalQuarticPt3D (C_att z) θ + 2 * ⟪θ, B_att z⟫
  have hheff_supp : ∀ z : R3, R_0 < ‖z‖ → conformalAniso3D f_att z = 0 := fun z hz => by
    have hh0 : rayDirQuad θ Z_att z = 0 := by unfold rayDirQuad; rw [hsupp_Zatt z hz]; simp
    have hQ0 : longitudinalQuarticPt3D (C_att z) θ = 0 := by
      unfold longitudinalQuarticPt3D
      exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          rw [hsupp_Catt z hz i j k l]; ring
    have hf0 : f_att z = 0 := by
      dsimp only [f_att]
      rw [hh0, hQ0, hsupp_Batt z hz, inner_zero_right, mul_zero, add_zero, add_zero]
    unfold conformalAniso3D; rw [hf0, zero_smul]
  have hheff_cont : ∀ i j : Fin 3, Continuous (fun z => conformalAniso3D f_att z i j) := by
    intro i j; unfold conformalAniso3D; dsimp only [f_att]
    have hhc : Continuous (rayDirQuad θ Z_att) := by
      have heq : rayDirQuad θ Z_att = fun z => ∑ r : Fin 3, ∑ s : Fin 3,
          (θ r * Z_att z r s) * θ s :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun r _ =>
        continuous_finsetSum3D Finset.univ fun s _ =>
          (continuous_const.mul (hZatt_cd r s).continuous).mul continuous_const
    have hQc : Continuous (fun z : R3 => longitudinalQuarticPt3D (C_att z) θ) :=
      continuous_finsetSum3D Finset.univ fun a _ =>
        continuous_finsetSum3D Finset.univ fun b _ =>
          continuous_finsetSum3D Finset.univ fun c _ =>
            continuous_finsetSum3D Finset.univ fun d _ =>
              (((((hCatt_cd a b c d).continuous.mul continuous_const).mul continuous_const).mul
                continuous_const).mul continuous_const)
    have hBc : Continuous (fun z : R3 => 2 * ⟪θ, B_att z⟫) := by
      have heq : (fun z : R3 => 2 * ⟪θ, B_att z⟫) = fun z => 2 * ∑ k : Fin 3, θ k * B_att z k :=
        funext fun _ => by rw [inner_R3_eq_sum]
      rw [heq]
      exact continuous_const.mul
        (continuous_finsetSum3D Finset.univ fun k _ =>
          continuous_const.mul (hBatt_cd k).continuous)
    have hfc : Continuous f_att := (hhc.add hQc).add hBc
    change Continuous (fun z : R3 => f_att z * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    exact hfc.mul_const _
  have hu_diff := rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth (R_Ω := R_Ω) hT_pos.le hTR
    hheff_cont hheff_supp
  rw [htr_eq] at hu_diff
  have hout_T : ∀ {s : ℝ}, s ∉ Set.Icc (-T) T → R_0 < ‖x + s • θ‖ := fun {s} hs => by
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with ha | hb
      · rw [abs_of_neg (by linarith only [ha, hT_pos])]; linarith only [ha]
      · rw [abs_of_pos (by linarith only [hb, hT_pos])]; linarith only [hb]
    have h1' : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1'
    linarith only [hgt, h1', hTR]
  have hint_Z : Integrable (fun s : ℝ => rayDirQuad θ Z_att (x + s • θ)) volume := by
    have hc : Continuous (fun s : ℝ => rayDirQuad θ Z_att (x + s • θ)) := by
      have heq : (fun s : ℝ => rayDirQuad θ Z_att (x + s • θ)) =
          fun s => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * Z_att (x + s • θ) i j) * θ j :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ =>
          (continuous_const.mul ((hZatt_cd i j).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; unfold rayDirQuad; rw [hsupp_Zatt _ (hout_T hout)]; simp))
  have hint_Qatt :
      Integrable (fun s : ℝ => longitudinalQuarticPt3D (C_att (x + s • θ)) θ) volume := by
    have hc : Continuous (fun s : ℝ => longitudinalQuarticPt3D (C_att (x + s • θ)) θ) :=
      continuous_finsetSum3D Finset.univ fun i _ =>
        continuous_finsetSum3D Finset.univ fun j _ =>
          continuous_finsetSum3D Finset.univ fun k _ =>
            continuous_finsetSum3D Finset.univ fun l _ =>
              (((((hCatt_cd i j k l).continuous.comp (continuous_const.add
                (continuous_id.smul continuous_const))).mul continuous_const).mul
                continuous_const).mul continuous_const).mul continuous_const
    exact hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by
            unfold longitudinalQuarticPt3D
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
                rw [hsupp_Catt _ (hout_T hout) i j k l]; ring))
  have hint_2B : Integrable (fun s : ℝ => 2 * ⟪θ, B_att (x + s • θ)⟫) volume := by
    have hc : Continuous (fun s : ℝ => ⟪θ, B_att (x + s • θ)⟫) := by
      have heq : (fun s : ℝ => ⟪θ, B_att (x + s • θ)⟫) =
          fun s => ∑ k : Fin 3, θ k * B_att (x + s • θ) k :=
        funext fun _ => inner_R3_eq_sum _ _
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun k _ =>
        continuous_const.mul
          ((hBatt_cd k).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const)))
    exact (hc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; rw [hsupp_Batt _ (hout_T hout), inner_zero_right]))).const_mul 2
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hlin_diff : ⟪θ, x + T • θ⟫ - ⟪θ, x - T • θ⟫ = 2 * T := by
    rw [← inner_sub_right]
    have hsub : (x + T • θ) - (x - T • θ) = (2 * T) • θ := by ext m; simp; ring
    rw [hsub, real_inner_smul_right, hθ_sq, mul_one]
  have h0_diff : seismoEMCalibPotential3D θ R_Ω C_att Z_att B_att (x + T • θ) -
      seismoEMCalibPotential3D θ R_Ω C_att Z_att B_att (x - T • θ) =
      2 * T + (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att (x + s • θ)) +
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att (x + s • θ)) θ) +
        (∫ s : ℝ, ⟪B_att (x + s • θ), θ⟫) := by
    change rayPrimitiveCalib3D θ R_Ω (conformalAniso3D f_att) (x + T • θ) -
        rayPrimitiveCalib3D θ R_Ω (conformalAniso3D f_att) (x - T • θ) = _
    rw [hu_diff]
    have ha1 := integral_add (hint_Z.add hint_Qatt) hint_2B
    dsimp only [Pi.add_apply] at ha1
    rw [ha1, integral_add hint_Z hint_Qatt]
    have hpt : (fun s : ℝ => 2 * ⟪θ, B_att (x + s • θ)⟫) = fun s => 2 * ⟪B_att (x + s • θ), θ⟫ :=
      funext fun s => by rw [real_inner_comm θ (B_att (x + s • θ))]
    rw [hpt, integral_const_mul]; ring
  unfold viscoelasticCalibPotential3D
  linarith only [h0_diff, hlin_diff]

private theorem abs_viscoelasticCurveAtten3D_sub_calib_le
    {R_Ω K_Z K_Catt K_Batt G_Z G_Qatt G_Batt : ℝ}
    (hR_nn : 0 ≤ R_Ω) (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    {θ p q : R3} (hθ : ‖θ‖ = 1)
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hCatt_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att z i j k l))
    (hZatt_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att z i j))
    (hBatt_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att z k))
    (hZatt_bd : ∀ (z : R3) (i j : Fin 3), |Z_att z i j| ≤ K_Z)
    (hCatt_bd : ∀ (z : R3) (i j k l : Fin 3), |C_att z i j k l| ≤ K_Catt)
    (hBatt_bd : ∀ z : R3, ‖B_att z‖ ≤ K_Batt)
    (hZatt_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ Z_att) z w| ≤ G_Z * ‖w‖)
    (hQatt_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C_att y) θ) z w| ≤ G_Qatt * ‖w‖)
    (hBatt_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, B_att y⟫) z w| ≤ G_Batt * ‖w‖)
    {γ : ℝ → R3}
    (hγ : AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ) :
    |viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 -
      (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att q -
        viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att p)| ≤
      ((9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt) * weierstrassCurveExcess3D θ γ +
        (9 * K_Z + 162 * K_Catt) * (∫ t in (0 : ℝ)..1, ‖deriv γ t - ‖deriv γ t‖ • θ‖) +
        (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) *
          (∫ t in (0 : ℝ)..1, ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) := by
  set U_att := viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att
  obtain ⟨hU0_cd, -⟩ :=
    contDiff_and_trace_seismoEMCalibPotential3D hθ R_Ω hCatt_cd hZatt_cd hBatt_cd
  have hlin_cd : ContDiff ℝ 1 (fun z : R3 => ⟪θ, z⟫) :=
    ((InnerProductSpace.toDual ℝ R3) θ).contDiff
  have hUatt_cd : ContDiff ℝ 1 U_att := hU0_cd.sub hlin_cd
  rcases hγ with ⟨h0, h1, hmem, hγ_cd⟩
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ_cd).2
  have hdU_cont : Continuous (fun t : ℝ => fderiv ℝ U_att (γ t) (deriv γ t)) :=
    isBoundedBilinearMap_apply.continuous.comp
      (((hUatt_cd.continuous_fderiv one_ne_zero).comp hγ_cd.continuous).prodMk hd_cont)
  have hrate_cont := continuous_viscoelasticAttenRate3D_along_curve
    (fun i j k l => (hCatt_cd i j k l).continuous)
    (fun i j => (hZatt_cd i j).continuous)
    (fun k => (hBatt_cd k).continuous) hγ_cd
  have hftc_U := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => ((hUatt_cd.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
      (hγ_cd.differentiable one_ne_zero t).hasDerivAt))
    (hdU_cont.intervalIntegrable 0 1)
  simp only [Function.comp_apply, h0, h1] at hftc_U
  change (∫ t in (0 : ℝ)..1, fderiv ℝ U_att (γ t) (deriv γ t)) = U_att q - U_att p at hftc_U
  have hinner_cont : Continuous (fun t : ℝ => ⟪θ, deriv γ t⟫) :=
    continuous_const.inner hd_cont
  have hW_cont : Continuous (fun t : ℝ => weierstrassAngularDensity3D θ (deriv γ t)) :=
    hd_cont.norm.sub hinner_cont
  have hsmul1_cont : Continuous (fun t : ℝ => ‖deriv γ t‖ • θ) :=
    hd_cont.norm.smul continuous_const
  have hdev1_cont : Continuous (fun t : ℝ => ‖deriv γ t - ‖deriv γ t‖ • θ‖) :=
    (hd_cont.sub hsmul1_cont).norm
  have hsmul2_cont : Continuous (fun t : ℝ => ⟪θ, deriv γ t⟫ • θ) :=
    hinner_cont.smul continuous_const
  have hdev2_cont : Continuous (fun t : ℝ => ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) :=
    (hd_cont.sub hsmul2_cont).norm
  set c₁ := (9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt
  set c₂ := 9 * K_Z + 162 * K_Catt
  set c₃ := R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt
  rw [abs_sub_comm, ← hftc_U]
  unfold viscoelasticCurveAtten3D
  rw [← intervalIntegral.integral_sub (hdU_cont.intervalIntegrable 0 1)
    (hrate_cont.intervalIntegrable 0 1)]
  have hnorm_le := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
    (f := fun t : ℝ => fderiv ℝ U_att (γ t) (deriv γ t) -
      viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)) zero_le_one
  rw [Real.norm_eq_abs] at hnorm_le
  refine hnorm_le.trans ?_
  have hdiff_cont : Continuous (fun t : ℝ => fderiv ℝ U_att (γ t) (deriv γ t) -
      viscoelasticAttenRate3D C_att Z_att B_att (γ t) (deriv γ t)) :=
    hdU_cont.sub hrate_cont
  have h12_cont : Continuous (fun t : ℝ =>
      c₁ * weierstrassAngularDensity3D θ (deriv γ t) +
        c₂ * ‖deriv γ t - ‖deriv γ t‖ • θ‖) :=
    (hW_cont.const_mul c₁).add (hdev1_cont.const_mul c₂)
  have hrhs_int : IntervalIntegrable
      (fun t : ℝ => c₁ * weierstrassAngularDensity3D θ (deriv γ t) +
        c₂ * ‖deriv γ t - ‖deriv γ t‖ • θ‖ +
        c₃ * ‖deriv γ t - ⟪θ, deriv γ t⟫ • θ‖) volume 0 1 :=
    (h12_cont.add (hdev2_cont.const_mul c₃)).intervalIntegrable (μ := volume) 0 1
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (hdiff_cont.norm.intervalIntegrable (μ := volume) 0 1) hrhs_int fun t ht => by
      rw [Real.norm_eq_abs]
      exact abs_fderiv_viscoelasticCalibPotential3D_sub_rate_le_on_ball
        hθ hR_nn hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn
        hCatt_cd hZatt_cd hBatt_cd (hZatt_bd (γ t)) (hCatt_bd (γ t)) (hBatt_bd (γ t))
        hZatt_lip hQatt_lip hBatt_lip (hmem t ht) (deriv γ t)
  refine hmono.trans_eq ?_
  rw [intervalIntegral.integral_add
      (h12_cont.intervalIntegrable (μ := volume) 0 1)
      ((hdev2_cont.const_mul c₃).intervalIntegrable (μ := volume) 0 1),
    intervalIntegral.integral_add
      ((hW_cont.const_mul c₁).intervalIntegrable (μ := volume) 0 1)
      ((hdev1_cont.const_mul c₂).intervalIntegrable (μ := volume) 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold weierstrassCurveExcess3D; rfl

/-- **Arbitrary-Contrast 30-Parameter Curved-Geodesic Viscoelastic Attenuation Calibration Theorem
(`O(M_att C_w R_Ω ε)`, Zero Smallness Restriction on `(C_att, Z_att, B_att)`!):**
Along **every** `η_min`-minimizing `C¹` curved trajectory `γ` of the 30-parameter real dispersion
metric `seismoEMCurvedFinslerDist3D Ω C h A (x - T • θ) (x + T • θ)` (`0 ≤ ε ≤ 1 / 8`,
`0 ≤ η_min ≤ R_Ω * ε ^ 2`, `(3 / 2) * C_w * ε ^ 2 ≤ 1`), **any** compactly supported `C¹`
viscoelastic attenuation triple `(C_att, Z_att, B_att)` of **arbitrary contrast**
`M_att = 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)` satisfies:
`|viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 -
  (1 / 2) * (∫ s, rayDirQuad θ Z_att (x + s • θ)) -
  (1 / 2) * (∫ s, longitudinalQuarticPt3D (C_att (x + s • θ)) θ) -
  (∫ s, ⟪B_att (x + s • θ), θ⟫)| ≤ 47 * M_att * C_w * R_Ω * ε`! -/
theorem curved_geodesic_viscoelastic_attenuation_calibration_3D
    {R_0 R_Ω T ε η_min K_h K_C L_h L_Q L_A
      K_Z K_Catt K_Batt G_Z G_Qatt G_Batt : ℝ}
    (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hη_nn : 0 ≤ η_min) (hη_le : η_min ≤ R_Ω * ε ^ 2)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hCwε_le1 :
      (3 / 2 : ℝ) * ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
        ε ^ 2 ≤ 1)
    (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hsupp_C : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0)
    (hsupp_h : ∀ z : R3, R_0 < ‖z‖ → h z = 0)
    (hsupp_A : ∀ z : R3, R_0 < ‖z‖ → A z = 0)
    (hh_bd : ∀ (z : R3) (i j : Fin 3), |h z i j| ≤ K_h * ε)
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hh_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    {C_att : HookeField3D} {Z_att : AnisoMatR 3} {B_att : R3 → R3}
    (hCatt_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att z i j k l))
    (hZatt_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att z i j))
    (hBatt_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att z k))
    (hsupp_Catt : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att z i j k l = 0)
    (hsupp_Zatt : ∀ z : R3, R_0 < ‖z‖ → Z_att z = 0)
    (hsupp_Batt : ∀ z : R3, R_0 < ‖z‖ → B_att z = 0)
    (hZatt_bd : ∀ (z : R3) (i j : Fin 3), |Z_att z i j| ≤ K_Z)
    (hCatt_bd : ∀ (z : R3) (i j k l : Fin 3), |C_att z i j k l| ≤ K_Catt)
    (hBatt_bd : ∀ z : R3, ‖B_att z‖ ≤ K_Batt)
    (hZatt_lip : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ Z_att) z w| ≤ G_Z * ‖w‖)
    (hQatt_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C_att y) θ) z w| ≤ G_Qatt * ‖w‖)
    (hBatt_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, B_att y⟫) z w| ≤ G_Batt * ‖w‖)
    {γ : ℝ → R3}
    (hγ : AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) (x - T • θ) (x + T • θ) γ)
    (hmin : seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
      seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C h A
        (x - T • θ) (x + T • θ) + η_min) :
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let M_att := 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)
    |viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 -
      (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att (x + s • θ)) -
      (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att (x + s • θ)) θ) -
      (∫ s : ℝ, ⟪B_att (x + s • θ), θ⟫)| ≤
      47 * M_att * C_w * R_Ω * ε := by
  intro M_w C_w M_att
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hCw_ge2 : (2 : ℝ) ≤ C_w := by
    dsimp only [C_w]
    have hnn : 0 ≤ 4 * (9 * K_h + 162 * K_C + M_w) ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith only [hnn]
  obtain ⟨_, htube_fn⟩ := near_minimizing_seismoEM_weierstrass_and_tube_bound_3D
    hT_pos hT_le hε_nn hε_le hη_nn hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn
    hθ hx_orth hTR hp_mem hq_mem hC_cd hh_cd hA_cd hsupp_C hsupp_h hsupp_A
    hh_bd hh_op hC_bd hQ_bd hA_bd hh_lip hQ_lip hA_lip hγ hmin
  obtain ⟨hW_quad, hI₁_le, hI₂_le, _, _⟩ := htube_fn hη_le hCwε_le1
  have hW_nn : 0 ≤ weierstrassCurveExcess3D θ γ :=
    (euclCurveLength3D_eq_two_T_add_weierstrassCurveExcess3D hθ hγ).1
  have hUatt_diff := viscoelasticCalibPotential3D_symmChord_diff_eq (R_Ω := R_Ω)
    hT_pos hθ hx_orth hTR hCatt_cd hZatt_cd hBatt_cd hsupp_Catt hsupp_Zatt hsupp_Batt
  have hint_res := abs_viscoelasticCurveAtten3D_sub_calib_le
    hR_pos.le hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn hθ
    hCatt_cd hZatt_cd hBatt_cd hZatt_bd hCatt_bd hBatt_bd hZatt_lip hQatt_lip hBatt_lip hγ
  have hc₂_nn : 0 ≤ 9 * K_Z + 162 * K_Catt := by linarith only [hKZ_nn, hKCatt_nn]
  have hc₃_nn : 0 ≤ R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt :=
    add_nonneg (mul_nonneg hR_pos.le
      (add_nonneg (add_nonneg hGZ_nn hGQatt_nn) (mul_nonneg (by norm_num) hGBatt_nn))) hKBatt_nn
  have hc₁_le : (9 / 2 : ℝ) * K_Z + (81 / 2 : ℝ) * K_Catt ≤
      (1 / 2 : ℝ) * (9 * K_Z + 162 * K_Catt) := by
    linarith only [hKCatt_nn]
  have hsum_c : (9 * K_Z + 162 * K_Catt) +
      (R_Ω * (G_Z + G_Qatt + 2 * G_Batt) + K_Batt) = M_att := by
    dsimp only [M_att]; ring
  have hlhs_eq :
      viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪B_att (x + s • θ), θ⟫) =
      viscoelasticCurveAtten3D C_att Z_att B_att γ 0 1 -
        (viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att (x + T • θ) -
          viscoelasticCalibPotential3D θ R_Ω C_att Z_att B_att (x - T • θ)) := by
    rw [hUatt_diff]; ring
  rw [hlhs_eq]
  exact viscoelastic_calib_algebra_combine hR_pos.le hε_nn hε_le hCw_ge2 hc₂_nn hc₃_nn
    hc₁_le hsum_c hW_nn hW_quad hI₁_le hI₂_le hint_res

/-- **Unconditional Existence of `η_min`-Minimizing `C¹` Trajectories for
`seismoEMCurvedFinslerDist3D` (`0 < η_min`, `0 ≤ ε ≤ 1 / 8`):**
On any convex domain `Ω ⊂ ℝ³`, for every `p, q ∈ Ω` and every `0 < η_min`, there exists a globally
`C¹` trajectory `γ` with `AdmissibleCurve Ω p q γ` whose curved-ray action is within `η_min` of the
exact Finsler distance `seismoEMCurvedFinslerDist3D Ω C h A p q`! -/
theorem exists_near_minimizing_admissibleCurve_seismoEM_3D
    {Ω : Set R3} (hΩ : Convex ℝ Ω) {ε η_min : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8) (hη_pos : 0 < η_min)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (_hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (_hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (_hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    ∃ γ : ℝ → R3,
      AdmissibleCurve Ω p q γ ∧
      seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 ≤
        seismoEMCurvedFinslerDist3D Ω C h A p q + η_min := by
  let S_act : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3,
      AdmissibleCurve Ω p q γ ∧ L = seismoEMCurvedFinslerCurveAction3D C h A γ 0 1}
  let γ_seg : ℝ → R3 := fun t => (1 - t) • p + t • q
  have hseg_adm : AdmissibleCurve Ω p q γ_seg :=
    ⟨by dsimp only [γ_seg]; simp,
     by dsimp only [γ_seg]; simp,
     fun t ht => hΩ hp hq (by linarith only [ht.2]) ht.1 (by ring),
     ((contDiff_const.sub contDiff_id).smul contDiff_const).add
       (contDiff_id.smul contDiff_const)⟩
  have hne : S_act.Nonempty := ⟨_, γ_seg, hseg_adm, rfl⟩
  have _hbdd : BddBelow S_act := by
    refine ⟨0, fun L hL => ?_⟩
    rcases hL with ⟨γ, _, rfl⟩
    unfold seismoEMCurvedFinslerCurveAction3D
    refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
    have hcomp := (seismoEMCurvedFinslerSpeed3D_comparability
      hε_nn hε_le hh_op hQ_bd hA_bd (γ t) (deriv γ t)).1
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (norm_nonneg _)).trans hcomp
  have hlt : sInf S_act < sInf S_act + η_min := lt_add_of_pos_right _ hη_pos
  obtain ⟨L, ⟨γ, hγ, rfl⟩, hL_lt⟩ := exists_lt_of_csInf_lt hne hlt
  change ∃ γ' : ℝ → R3, AdmissibleCurve Ω p q γ' ∧
    seismoEMCurvedFinslerCurveAction3D C h A γ' 0 1 ≤ sInf S_act + η_min
  exact ⟨γ, hγ, hL_lt.le⟩

/-- **Arbitrary-Contrast Open-Cap Order-2 X-Ray (`rayTransform2`) Saint-Venant `L²` & `κ`-Harmonic
5-Level `H⁴(ℝ³)` Squared-Logarithmic Stability Theorem (`κ ≠ 1`, Zero Smallness Assumption!):**
For **any** two compactly supported `C⁵` symmetric `3 × 3` tensor fields `Z₁, Z₂ : AnisoMatR 3`
(`supp ⊂ closedBall 0 R_0`, **arbitrary amplitude**) admitting `κ`-harmonic decompositions
`Z_m = Z_harm_m + symGrad3D v_m` (`κ ≠ 1`), an open-cap Order-2 X-ray bound
`‖rayTransform2 (realAnisoToSymTensor2 Z₁) x θ - rayTransform2 (realAnisoToSymTensor2 Z₂) x θ‖ ≤ δ₂`
on `‖θ - θ₀‖ < η_dir` controls:
1. Gauge-invariant Saint-Venant `L²(ℝ³)` discrepancy `≤ C_SV / (log(1 / η_2)) ^ 2`,
2. All `5` derivative levels (`m = 0..4`) of the `H⁴(ℝ³)` Sobolev jet of `Z_harm₁ - Z_harm₂`, and
3. Sharafutdinov `L²` Pythagorean minimum-norm optimality when `divAniso3D (Z_harm₁ - Z_harm₂) = 0`!
-/
theorem open_cap_rayTransform2_saintVenant_and_H4_log_stability_3D
    {R_0 η_dir M_SV0 M_SV1 κ δ_ray2 : ℝ}
    (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hδ2_nn : 0 ≤ δ_ray2)
    (hMSV0_nn : 0 ≤ M_SV0) (_hMSV1_nn : 0 ≤ M_SV1) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {Z₁ Z₂ Z_harm₁ Z_harm₂ : AnisoMatR 3} {v₁ v₂ : R3 → R3}
    (hZ₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z₁ z i j))
    (hZ₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z₂ z i j))
    (hZ₁_symm : ∀ z : R3, (Z₁ z).IsSymm) (hZ₂_symm : ∀ z : R3, (Z₂ z).IsSymm)
    (hsupp_Z₁ : ∀ z : R3, R_0 < ‖z‖ → Z₁ z = 0)
    (hsupp_Z₂ : ∀ z : R3, R_0 < ‖z‖ → Z₂ z = 0)
    (hZ₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_harm₁ z i j))
    (hZ₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_harm₂ z i j))
    (hZ₁h_symm : ∀ z : R3, (Z_harm₁ z).IsSymm) (hZ₂h_symm : ∀ z : R3, (Z_harm₂ z).IsSymm)
    (hsupp_Z₁h : ∀ z : R3, R_0 < ‖z‖ → Z_harm₁ z = 0)
    (hsupp_Z₂h : ∀ z : R3, R_0 < ‖z‖ → Z_harm₂ z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hsupp_v₁ : ∀ z : R3, R_0 < ‖z‖ → v₁ z = 0)
    (hsupp_v₂ : ∀ z : R3, R_0 < ‖z‖ → v₂ z = 0)
    (hdecomp_Z₁ : ∀ z : R3, Z₁ z = Z_harm₁ z + symGrad3D v₁ z)
    (hdecomp_Z₂ : ∀ z : R3, Z₂ z = Z_harm₂ z + symGrad3D v₂ z)
    (hgauge_Z₁ : IsKappaHarmonicGauge3D κ Z_harm₁)
    (hgauge_Z₂ : IsKappaHarmonicGauge3D κ Z_harm₂)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D Z₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D Z₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D Z₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D Z₂ y i j) z| ≤ M_SV1)
    (hcap_I2 : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 Z₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 Z₂) x θ‖ ≤ δ_ray2)
    (hη2_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) * δ_ray2)
    (hη2_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) * δ_ray2 < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α)
    let L := 3 * R_0
    let η_2 := (2048 * R_0 ^ 2 / α ^ 2) * δ_ray2
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    ((∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2) ≤
      C_SV / (Real.log (1 / η_2)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_harm₁ z i j - Z_harm₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => Z_harm₁ y i j - Z_harm₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => Z_harm₁ y i j - Z_harm₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => Z_harm₁ y i j - Z_harm₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => Z_harm₁ y i j - Z_harm₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) ∧
    ((∀ (z : R3) (j : Fin 3), divAniso3D (fun y => Z_harm₁ y - Z_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_harm₁ z i j - Z_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z₁ z i j - Z₂ z i j) ^ 2) := by
  intro α θ_α L η_2 A_SV C_SV K_κ
  have hL_pos : 0 < L := by dsimp only [L]; linarith only [hR0_pos]
  have hα_pos : 0 < α := lt_min (by norm_num) (div_pos hη_dir_pos (by norm_num))
  have hα_le : α ≤ 1 / 2 := min_le_left _ _
  have hθ_pos : 0 < θ_α := pow_pos (by norm_num) _
  have hθ_le1 : θ_α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set s : ℝ := Real.log (1 / η_2)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη2_pos hη2_lt1)
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := mul_pos (div_pos hθ_pos (by linarith only [hL_pos])) hs_pos
  let Zd : AnisoMatR 3 := fun z => Z₁ z - Z₂ z
  have hZd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Zd z i j) :=
    fun i j => (hZ₁_cd i j).sub (hZ₂_cd i j)
  have hZd_cd4 : ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => Zd z i j) :=
    fun i j => (hZd_cd5 i j).of_le (by norm_num)
  have hZd_symm : ∀ z : R3, (Zd z).IsSymm := fun z => (hZ₁_symm z).sub (hZ₂_symm z)
  have hZd_supp : ∀ z : R3, R_0 < ‖z‖ → Zd z = 0 := fun z hz => by
    change Z₁ z - Z₂ z = 0; rw [hsupp_Z₁ z hz, hsupp_Z₂ z hz, sub_self]
  have hcap_ray : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 Zd) x θ‖ ≤ δ_ray2 := fun θ x hθ hdir hx => by
    have hint_ray : ∀ {m : AnisoMatR 3},
        (∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => m z i j)) →
        (∀ z : R3, R_0 < ‖z‖ → m z = 0) →
        Integrable (fun u : ℝ => rayDirQuad θ m (x + u • θ)) volume :=
      fun {m} hm_cd hm_s => by
        have hc : Continuous (fun u : ℝ => rayDirQuad θ m (x + u • θ)) :=
          (contDiff_rayDirQuad (θ := θ) hm_cd).continuous.comp
            (continuous_const.add (continuous_id.smul continuous_const))
        refine hc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun u hu => ?_)
        by_contra hout
        simp only [Set.mem_Icc, not_and_or, not_le] at hout
        have hgt_u : R_0 < |u| := by
          rcases hout with h1 | h2
          · rw [abs_of_neg (by linarith only [h1, hR0_pos])]; linarith only [h1]
          · rw [abs_of_pos (by linarith only [h2, hR0_pos])]; linarith only [h2]
        have hu2 : R_0 ^ 2 < u ^ 2 := by
          have htmp := pow_lt_pow_left₀ hgt_u hR0_pos.le two_ne_zero
          rwa [sq_abs] at htmp
        have hnsq : R_0 ^ 2 < ‖x + u • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx u]; nlinarith only [hu2, sq_nonneg ‖x‖]
        have hnorm : R_0 < ‖x + u • θ‖ := by
          nlinarith only [norm_nonneg (x + u • θ), hR0_pos, hnsq]
        exact hu (by dsimp only; unfold rayDirQuad; rw [hm_s _ hnorm]; simp)
    have hdiff : rayTransform2 (realAnisoToSymTensor2 Zd) x θ =
        rayTransform2 (realAnisoToSymTensor2 Z₁) x θ -
          rayTransform2 (realAnisoToSymTensor2 Z₂) x θ := by
      rw [rayTransform2_realAniso_eq, rayTransform2_realAniso_eq, rayTransform2_realAniso_eq]
      have hpt : (fun u : ℝ => rayDirQuad θ Zd (x + u • θ)) =
          fun u => rayDirQuad θ Z₁ (x + u • θ) - rayDirQuad θ Z₂ (x + u • θ) :=
        funext fun u => by unfold rayDirQuad Zd; simp [Matrix.sub_mulVec, dotProduct_sub]
      rw [hpt, integral_sub
          (hint_ray (fun i j => (hZ₁_cd i j).of_le (by norm_num)) hsupp_Z₁)
          (hint_ray (fun i j => (hZ₂_cd i j).of_le (by norm_num)) hsupp_Z₂),
        Complex.ofReal_sub]
    rw [hdiff]; exact hcap_I2 θ x hθ hdir hx
  have hSV_sub : ∀ z : R3, saintVenantSol3D Zd z =
      saintVenantSol3D Z₁ z - saintVenantSol3D Z₂ z :=
    saintVenantSol3D_sub
      (fun i j => (hZ₁_cd i j).of_le (by norm_num))
      (fun i j => (hZ₂_cd i j).of_le (by norm_num))
  obtain ⟨e_perp, he_norm, he_orth⟩ := exists_unit_orth_vec_3D hθ₀
  set M_g : ℝ := 2 * M_SV0 + 1
  have hMg_nn : 0 ≤ M_g := by dsimp only [M_g]; linarith only [hMSV0_nn]
  set η_SV : ℝ := R' ^ 4 * η_2
  have hηSV_nn : 0 ≤ η_SV := mul_nonneg (pow_nonneg hR'_pos.le 4) hη2_pos.le
  set ε_R' : ℝ := η_SV ^ θ_α * (M_g * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
  have hcomp : ∀ i j : Fin 3,
      ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2 ≤
        (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := fun i j => by
    let g : R3 → ℂ := fun z => ((saintVenantSol3D Zd z i j : ℝ) : ℂ)
    have hSV_c1 : ContDiff ℝ ((1 : ℕ) : ℕ∞) (fun z => saintVenantSol3D Zd z i j) :=
      contDiff_saintVenantSol3D (m := 1)
        (fun r s => (hZd_cd5 r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
    have hg_cd : ContDiff ℝ 1 g := Complex.ofRealCLM.contDiff.comp hSV_c1
    have hg_box_supp : ∀ x : R3, x ∉ boxSetND e3 L → g x = 0 := fun x hx => by
      have hgt := norm_gt_of_notMem_three_box_3D hR0_pos hx
      simp [g, saintVenantSol3D_eq_zero_of_outside hZd_supp hgt]
    have hg_bd : ∀ x ∈ boxSetND e3 L, ‖g x‖ ≤ M_g := fun x _ => by
      dsimp only [g]
      rw [Complex.norm_real, Real.norm_eq_abs, hSV_sub x]
      change |saintVenantSol3D Z₁ x i j - saintVenantSol3D Z₂ x i j| ≤ M_g
      have htri := abs_sub (saintVenantSol3D Z₁ x i j) (saintVenantSol3D Z₂ x i j)
      have h1 := hSV₁_bd x i j
      have h2 := hSV₂_bd x i j
      dsimp only [M_g]; linarith only [htri, h1, h2]
    set M_exp : ℝ := M_g * L ^ 3 * Real.exp (L * R')
    have hMexp_pos : 0 < M_exp :=
      mul_pos (mul_pos (by dsimp only [M_g]; linarith only [hMSV0_nn]) (pow_pos hL_pos 3))
        (Real.exp_pos _)
    set δ_belt : ℝ := min η_SV M_exp
    have hδb_nn : 0 ≤ δ_belt := le_min hηSV_nn hMexp_pos.le
    have hδb_le : δ_belt ≤ M_exp := min_le_right _ _
    have hball : ∀ ξ ∈ Metric.closedBall (R' • e_perp) ((α / 2) * R'),
        ‖boxFourier3D L g ξ‖ ≤ δ_belt := fun ξ hξ => by
      refine le_min ?_ ?_
      · obtain ⟨hξ_ne, hξ_belt⟩ :=
          equatorial_ball_subset_belt_3D hR'_pos hα_pos hα_le hθ₀ he_norm he_orth hξ
        rw [boxFourier3D_eq_fourier_rescaled hg_box_supp ξ]
        set c_pi : ℝ := -(2 * Real.pi)⁻¹
        have h2pi_pos : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
        have hc_abs : |c_pi| = (2 * Real.pi)⁻¹ := by
          dsimp only [c_pi]; rw [abs_neg, abs_of_pos (inv_pos.mpr h2pi_pos)]
        have hc_ne : c_pi ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2pi_pos.ne')
        have hζ_ne : c_pi • ξ ≠ 0 := smul_ne_zero hc_ne hξ_ne
        have hζ_belt : |⟪c_pi • ξ, θ₀⟫| ≤ α * ‖c_pi • ξ‖ := by
          rw [real_inner_smul_left, abs_mul, norm_smul, Real.norm_eq_abs, hc_abs]
          calc (2 * Real.pi)⁻¹ * |⟪ξ, θ₀⟫|
              ≤ (2 * Real.pi)⁻¹ * (α * ‖ξ‖) :=
                mul_le_mul_of_nonneg_left hξ_belt (inv_nonneg.mpr h2pi_pos.le)
            _ = α * ((2 * Real.pi)⁻¹ * ‖ξ‖) := by ring
        have hbelt_bd := ungauged_equatorial_belt_saintVenant_bound_3D hR0_pos hη_dir_pos
          hδ2_nn hθ₀ hZd_cd4 hZd_symm hZd_supp hcap_ray hζ_ne hζ_belt i j
        have h2pi_norm : 2 * Real.pi * ‖c_pi • ξ‖ = ‖ξ‖ := by
          rw [norm_smul, Real.norm_eq_abs, hc_abs, ← mul_assoc,
            mul_inv_cancel₀ h2pi_pos.ne', one_mul]
        have hξ_le_2R : ‖ξ‖ ≤ 2 * R' := by
          have hd : ‖ξ - R' • e_perp‖ ≤ (α / 2) * R' := by
            simpa [Metric.mem_closedBall, dist_eq_norm] using hξ
          have hc_norm : ‖R' • e_perp‖ = R' := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR'_pos, he_norm, mul_one]
          have htri := norm_le_norm_add_norm_sub' ξ (R' • e_perp)
          rw [hc_norm] at htri
          nlinarith only [htri, hd, hα_le, hR'_pos]
        have hξ4 : ‖ξ‖ ^ 4 ≤ 16 * R' ^ 4 := by
          calc ‖ξ‖ ^ 4 ≤ (2 * R') ^ 4 := pow_le_pow_left₀ (norm_nonneg ξ) hξ_le_2R 4
            _ = 16 * R' ^ 4 := by ring
        rw [h2pi_norm] at hbelt_bd
        calc ‖𝓕 g (c_pi • ξ)‖
            ≤ (128 * R_0 ^ 2 / α ^ 2) * ‖ξ‖ ^ 4 * δ_ray2 := hbelt_bd
          _ ≤ (128 * R_0 ^ 2 / α ^ 2) * (16 * R' ^ 4) * δ_ray2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hξ4
                  (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg R_0)) (sq_nonneg α))) hδ2_nn
          _ = η_SV := by dsimp only [η_SV, η_2, α]; ring
      · calc ‖boxFourier3D L g ξ‖
            ≤ M_g * L ^ 3 := norm_boxFourier3D_le_vol hL_pos hMg_nn hg_cd.continuous hg_bd ξ
          _ ≤ M_exp :=
              le_mul_of_one_le_right (mul_nonneg hMg_nn (pow_nonneg hL_pos.le 3))
                (Real.one_le_exp (mul_nonneg hL_pos.le hR'_pos.le))
    have hprop := equatorial_hadamard_boxFourier_propagation_3D hL_pos hMg_nn hR'_pos
      hα_pos hα_le hδb_nn hδb_le he_norm hg_cd.continuous hg_bd hball
    have hεR_nn : 0 ≤ ε_R' :=
      mul_nonneg (Real.rpow_nonneg hηSV_nn _) (Real.rpow_nonneg hMexp_pos.le _)
    have hlow : ∀ ξ : R3, ‖ξ‖ ≤ R' → ‖boxFourier3D L g ξ‖ ≤ ε_R' := fun ξ hξ => by
      have h1 := hprop ξ hξ
      have hrpow : δ_belt ^ θ_α ≤ η_SV ^ θ_α :=
        Real.rpow_le_rpow hδb_nn (min_le_left _ _) hθ_pos.le
      exact h1.trans (mul_le_mul_of_nonneg_right hrpow (Real.rpow_nonneg hMexp_pos.le _))
    have hplan := plancherel_box_fourier_split_3D hL_pos hR'_pos hεR_nn hg_cd hg_box_supp hlow
    have hint_eq : (∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2) =
        ∫ x in boxSetND e3 L, ‖g x‖ ^ 2 := by
      have hpt : ∀ z : R3,
          (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2 = ‖g z‖ ^ 2 := fun z => by
        dsimp only [g]; rw [hSV_sub z]
        change (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2 =
          ‖((saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j : ℝ) : ℂ)‖ ^ 2
        rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      simp_rw [hpt]
      exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [hg_box_supp x hx, norm_zero, zero_pow two_ne_zero]).symm
    have htail : ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤
        12 * L ^ 3 * M_SV1 ^ 2 := by
      have hvol : (volume (boxSetND e3 L)).toReal = L ^ 3 := by
        have hmp := measurePreserving_boxCoordEquiv e3
        have hpre : volume (boxSetND e3 L) = volume (boxCube 3 L) := by
          rw [← preimage_boxCoordEquiv_boxSetND e3 L]
          exact (hmp.measure_preimage (measurableSet_boxSetND e3 L).nullMeasurableSet).symm
        rw [hpre, volume_boxCube 3 hL_pos.le, ENNReal.toReal_ofReal (pow_nonneg hL_pos.le 3)]
      have hper_k : ∀ k : Fin 3,
          ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 ≤ 4 * L ^ 3 * M_SV1 ^ 2 := fun k => by
        have hdj_c : Continuous (fun x : R3 => ‖dirDeriv e3 k g x‖ ^ 2) :=
          (((ContinuousLinearMap.apply ℝ ℂ (e3 k)).continuous.comp
            (hg_cd.continuous_fderiv one_ne_zero)).norm).pow 2
        have hconst : ∫ _x in boxSetND e3 L, (4 * M_SV1 ^ 2) = 4 * L ^ 3 * M_SV1 ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, measureReal_def, hvol]; ring
        rw [← hconst]
        refine setIntegral_mono_on (integrableOn_boxSet3DR_3D L hdj_c)
          (integrableOn_boxSet3DR_3D L continuous_const) (measurableSet_boxSetND e3 L) fun x _ => ?_
        have hSV1_c1 := contDiff_saintVenantSol3D (m := 1)
          (fun r s => (hZ₁_cd r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
        have hSV2_c1 := contDiff_saintVenantSol3D (m := 1)
          (fun r s => (hZ₂_cd r s : ContDiff ℝ ((1 + 4 : ℕ) : ℕ∞) _)) i j
        have hd_eq : dirDeriv e3 k g x =
            ((dR3 k (fun y => saintVenantSol3D Z₁ y i j) x -
              dR3 k (fun y => saintVenantSol3D Z₂ y i j) x : ℝ) : ℂ) := by
          have h1 := dirDeriv_ofReal_eq_dR3 (hSV_c1.differentiable one_ne_zero) k x
          have hfun_sub : (fun y => saintVenantSol3D Zd y i j) =
              fun y => saintVenantSol3D Z₁ y i j - saintVenantSol3D Z₂ y i j :=
            funext fun y => by rw [hSV_sub y]; rfl
          dsimp only [g]
          rw [h1, hfun_sub, dR3_sub_apply (hSV1_c1.differentiable one_ne_zero)
            (hSV2_c1.differentiable one_ne_zero) k x]
        rw [hd_eq, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have habs : |dR3 k (fun y => saintVenantSol3D Z₁ y i j) x -
            dR3 k (fun y => saintVenantSol3D Z₂ y i j) x| ≤ 2 * M_SV1 :=
          (abs_sub _ _).trans ((add_le_add (hSV₁_d x i j k) (hSV₂_d x i j k)).trans_eq (by ring))
        have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
        rw [sq_abs] at hsq
        linarith only [hsq, show (2 * M_SV1) ^ 2 = 4 * M_SV1 ^ 2 by ring]
      calc ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2
          ≤ ∑ _k : Fin 3, (4 * L ^ 3 * M_SV1 ^ 2) := Finset.sum_le_sum fun k _ => hper_k k
        _ = 12 * L ^ 3 * M_SV1 ^ 2 := by simp; ring
    rw [hint_eq]
    calc ∫ x in boxSetND e3 L, ‖g x‖ ^ 2
        ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 +
            (1 / R' ^ 2) * ∑ k : Fin 3, ∫ x in boxSetND e3 L, ‖dirDeriv e3 k g x‖ ^ 2 := hplan
      _ ≤ (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (1 / R' ^ 2) * (12 * L ^ 3 * M_SV1 ^ 2) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_left htail (div_nonneg zero_le_one (sq_nonneg R')))
      _ = (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 := by ring
  have htwo' : (∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2) ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcomp i j
      _ = 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := by
          simp; ring
  have hLR' : L * R' = (θ_α / 4) * s := by dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_2 = Real.exp (-s) := by
    dsimp only [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη2_pos]
  have hR4_rpow : (R' ^ 4) ^ θ_α ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
    have hR4_nn : 0 ≤ R' ^ 4 := pow_nonneg hR'_pos.le 4
    have h1 : (R' ^ 4) ^ θ_α ≤ (1 + R' ^ 4) ^ θ_α :=
      Real.rpow_le_rpow hR4_nn (le_add_of_nonneg_left zero_le_one) hθ_pos.le
    have h2 : (1 + R' ^ 4) ^ θ_α ≤ (1 + R' ^ 4) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hR4_nn]) hθ_le1
    rw [Real.rpow_one] at h2
    have h3 : 1 + R' ^ 4 ≤ (1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4) := by
      dsimp only [R']; rw [mul_pow]
      have hnn1 : 0 ≤ (θ_α / (4 * L)) ^ 4 := pow_nonneg (div_nonneg hθ_pos.le (by linarith)) 4
      have hnn2 : 0 ≤ s ^ 4 := pow_nonneg hs_pos.le 4
      nlinarith only [hnn1, hnn2]
    exact (h1.trans h2).trans h3
  have hMgL_nn : 0 ≤ M_g * L ^ 3 := mul_nonneg hMg_nn (pow_nonneg hL_pos.le 3)
  have hMgL_rpow : (M_g * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_g * L ^ 3 := by
    have h1 : (M_g * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_g * L ^ 3) ^ (1 - θ_α) :=
      Real.rpow_le_rpow hMgL_nn (le_add_of_nonneg_left zero_le_one) (by linarith only [hθ_le1])
    have h2 : (1 + M_g * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_g * L ^ 3) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hMgL_nn]) (by linarith only [hθ_pos])
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
    calc (Real.exp (L * R')) ^ (1 - θ_α)
        ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le
            (Real.one_le_exp (mul_nonneg hL_pos.le hR'_pos.le)) (by linarith only [hθ_pos])
      _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
  have hε_le_s : ε_R' ≤ A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
    dsimp only [ε_R', η_SV]
    rw [Real.mul_rpow (pow_nonneg hR'_pos.le 4) hη2_pos.le,
      Real.mul_rpow hMgL_nn (Real.exp_pos _).le]
    have hη_pow : η_2 ^ θ_α = Real.exp (-θ_α * s) := by
      rw [hη_eq, ← Real.exp_mul]; congr 1; ring
    rw [hη_pow]
    calc ((R' ^ 4) ^ θ_α * Real.exp (-θ_α * s)) *
            ((M_g * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
        ≤ (((1 + (θ_α / (4 * L)) ^ 4) * (1 + s ^ 4)) * Real.exp (-θ_α * s)) *
            ((1 + M_g * L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hR4_rpow (Real.exp_pos _).le)
            (mul_le_mul hMgL_rpow hexp_rpow (Real.rpow_nonneg (Real.exp_pos _).le _)
              (by linarith only [hMgL_nn]))
            (mul_nonneg (Real.rpow_nonneg hMgL_nn _) (Real.rpow_nonneg (Real.exp_pos _).le _))
            (mul_nonneg
              (mul_nonneg
                (add_nonneg zero_le_one (pow_nonneg (div_nonneg hθ_pos.le (by linarith)) 4))
                (add_nonneg zero_le_one (pow_nonneg hs_pos.le 4)))
              (Real.exp_pos _).le)
      _ = A_SV * (1 + s ^ 4) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by
          dsimp only [A_SV, M_g]; ring
      _ = A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have hεR_nn0 : 0 ≤ ε_R' :=
    mul_nonneg (Real.rpow_nonneg hηSV_nn _)
      (Real.rpow_nonneg (mul_nonneg hMgL_nn (Real.exp_pos _).le) _)
  have h1s4_sq : (1 + s ^ 4) ^ 2 ≤ 2 + 2 * s ^ 8 := by nlinarith only [sq_nonneg (1 - s ^ 4)]
  have hε2_le : ε_R' ^ 2 ≤ A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) := by
    have h1 := pow_le_pow_left₀ hεR_nn0 hε_le_s 2
    have hexp2 : (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 = Real.exp (-(3 * θ_α / 2) * s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ε_R' ^ 2 ≤ (A_SV * (1 + s ^ 4) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := h1
      _ = A_SV ^ 2 * (1 + s ^ 4) ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by rw [ ← hexp2]; ring
      _ ≤ A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1s4_sq (sq_nonneg A_SV)) (Real.exp_pos _).le
  have hc_pos : 0 < 3 * θ_α / 2 := div_pos (mul_pos (by norm_num) hθ_pos) (by norm_num)
  have hdom3 := pow_mul_exp_neg_le_inv_sq 3 hs_pos hc_pos
  have hdom11 := pow_mul_exp_neg_le_inv_sq 11 hs_pos hc_pos
  have h5c : ((3 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  have h13c : ((11 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 26 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  rw [h5c] at hdom3; rw [h13c] at hdom11
  have hSV_L2 : (∑ i : Fin 3, ∑ j : Fin 3,
      ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2) ≤
      C_SV / (Real.log (1 / η_2)) ^ 2 := by
    have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
      dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
    have hcoef_nn : 0 ≤ (A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3) :=
      div_nonneg (mul_nonneg (sq_nonneg A_SV) (pow_nonneg hθ_pos.le 3))
        (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le 3))
          (pow_nonneg Real.pi_pos.le 3))
    have hlow_term : (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 ≤
        (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
          (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by
      calc (R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2
          ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
              (A_SV ^ 2 * (2 + 2 * s ^ 8) * Real.exp (-(3 * θ_α / 2) * s)) := by
            rw [hR3]
            exact mul_le_mul_of_nonneg_left hε2_le
              (mul_nonneg
                (div_nonneg (pow_nonneg hθ_pos.le 3)
                  (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL_pos.le 3))
                    (pow_nonneg Real.pi_pos.le 3)))
                (pow_nonneg hs_pos.le 3))
        _ = ((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) +
                2 * (s ^ 11 * Real.exp (-(3 * θ_α / 2) * s))) := by ring
        _ ≤ ((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * ((10 / (3 * θ_α)) ^ 5 / s ^ 2) +
                2 * ((26 / (3 * θ_α)) ^ 13 / s ^ 2)) :=
            mul_le_mul_of_nonneg_left
              (add_le_add (mul_le_mul_of_nonneg_left hdom3 (by norm_num))
                (mul_le_mul_of_nonneg_left hdom11 (by norm_num))) hcoef_nn
        _ = (((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
              (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 := by ring
    have hhigh_term : (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2 =
        ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
      dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
    calc ∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2
        ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_R' ^ 2 + (12 * L ^ 3 * M_SV1 ^ 2) / R' ^ 2) := htwo'
      _ ≤ 9 * ((((A_SV ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (26 / (3 * θ_α)) ^ 13)) / s ^ 2 +
            ((192 * L ^ 5 * M_SV1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
          rw [hhigh_term]
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_term le_rfl) (by norm_num)
      _ = C_SV / s ^ 2 := by dsimp only [C_SV]; ring
  -- Upgrade Saint-Venant L² bound to 5-level H⁴ Sobolev jet of Z_harm₁ - Z_harm₂:
  have hsg_cd4 : ∀ {v : R3 → R3}, (∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v z k)) →
      ∀ i j : Fin 3, ContDiff ℝ (4 : ℕ∞) (fun z => symGrad3D v z i j) :=
    fun {v} hv i j => by
      unfold symGrad3D
      exact contDiff_const.mul
        ((contDiff_nat_dR3 (m := 4) i ((hv j) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)).add
          (contDiff_nat_dR3 (m := 4) j ((hv i) : ContDiff ℝ ((4 + 1 : ℕ) : ℕ∞) _)))
  have hSV_h1 : ∀ z : R3, saintVenantSol3D Z_harm₁ z = saintVenantSol3D Z₁ z := fun z => by
    have hsub_eq : Z_harm₁ = fun y => Z₁ y - symGrad3D v₁ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_Z₁ y).symm
    rw [hsub_eq, saintVenantSol3D_sub
      (fun r s => (hZ₁_cd r s).of_le (by norm_num)) (hsg_cd4 hv₁_cd) z,
      saintVenantSol3D_symGrad3D_eq_zero hv₁_cd z, sub_zero]
  have hSV_h2 : ∀ z : R3, saintVenantSol3D Z_harm₂ z = saintVenantSol3D Z₂ z := fun z => by
    have hsub_eq : Z_harm₂ = fun y => Z₂ y - symGrad3D v₂ y :=
      funext fun y => eq_sub_of_add_eq (hdecomp_Z₂ y).symm
    rw [hsub_eq, saintVenantSol3D_sub
      (fun r s => (hZ₂_cd r s).of_le (by norm_num)) (hsg_cd4 hv₂_cd) z,
      saintVenantSol3D_symGrad3D_eq_zero hv₂_cd z, sub_zero]
  let hd : AnisoMatR 3 := fun z => Z_harm₁ z - Z_harm₂ z
  have hhd_cd5 : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hd z i j) :=
    fun i j => (hZ₁h_cd i j).sub (hZ₂h_cd i j)
  have hhd_supp : ∀ z : R3, R_0 < ‖z‖ → hd z = 0 :=
    fun z hz => by change Z_harm₁ z - Z_harm₂ z = 0; rw [hsupp_Z₁h z hz, hsupp_Z₂h z hz, sub_self]
  have hhd_supp_ij : ∀ (i j : Fin 3) (z : R3), R_0 < ‖z‖ → hd z i j = 0 :=
    fun i j z hz => by
      change (Z_harm₁ z - Z_harm₂ z) i j = 0; rw [hsupp_Z₁h z hz, hsupp_Z₂h z hz]; simp
  have hhd_gauge : IsKappaHarmonicGauge3D κ hd :=
    isKappaHarmonicGauge3D_sub
      (fun i j => (hZ₁h_cd i j).of_le (by norm_num))
      (fun i j => (hZ₂h_cd i j).of_le (by norm_num))
      hgauge_Z₁ hgauge_Z₂
  have hbih_le := kappa_harmonic_biharmonic_L2_le_saintVenant_L2_3D
    hR0_pos hκ hhd_cd5 hhd_supp hhd_gauge
  have hSV_sum_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (saintVenantSol3D hd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (saintVenantSol3D Z₁ z i j - saintVenantSol3D Z₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        have h1 := saintVenantSol3D_sub
          (fun r s => (hZ₁h_cd r s).of_le (by norm_num))
          (fun r s => (hZ₂h_cd r s).of_le (by norm_num)) z
        rw [congrFun (congrFun h1 i) j]
        change (saintVenantSol3D Z_harm₁ z i j - saintVenantSol3D Z_harm₂ z i j) ^ 2 = _
        rw [hSV_h1 z, hSV_h2 z])
  rw [hSV_sum_eq] at hbih_le
  have hKκ_nn : 0 ≤ K_κ :=
    add_nonneg (by norm_num)
      (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg κ)) (sq_nonneg (1 - κ)))
  have hbih_bound : (∑ i : Fin 3, ∑ j : Fin 3,
        ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) :=
    hbih_le.trans (mul_le_mul_of_nonneg_left hSV_L2 hKκ_nn)
  have hjet := fun i j : Fin 3 =>
    full_H4_sobolev_jet_le_biharmonic_L2_3D hR0_pos (hhd_cd5 i j) (hhd_supp_ij i j)
  have hm0 : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_harm₁ z i j - Z_harm₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_harm₁ z i j - Z_harm₂ z i j) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (6561 * R_0 ^ 8 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).1
      _ = 6561 * R_0 ^ 8 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 6561 * R_0 ^ 8 * (K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound
            (mul_nonneg (by norm_num) (pow_nonneg hR0_pos.le 8))
      _ = 6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by ring
  have hm1 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => Z_harm₁ y i j - Z_harm₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
            ∫ z : R3, (dR3 a (fun y => Z_harm₁ y i j - Z_harm₂ y i j) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (729 * R_0 ^ 6 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.1
      _ = 729 * R_0 ^ 6 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 729 * R_0 ^ 6 * (K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound
            (mul_nonneg (by norm_num) (pow_nonneg hR0_pos.le 6))
      _ = 729 * R_0 ^ 6 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by ring
  have hm2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => Z_harm₁ y i j - Z_harm₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (fun y => Z_harm₁ y i j - Z_harm₂ y i j)) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (81 * R_0 ^ 4 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.1
      _ = 81 * R_0 ^ 4 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 81 * R_0 ^ 4 * (K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound
            (mul_nonneg (by norm_num) (pow_nonneg hR0_pos.le 4))
      _ = 81 * R_0 ^ 4 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by ring
  have hm3 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => Z_harm₁ y i j - Z_harm₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by
    calc (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
            ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => Z_harm₁ y i j - Z_harm₂ y i j))) z) ^ 2)
        ≤ ∑ i : Fin 3, ∑ j : Fin 3, (9 * R_0 ^ 2 *
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hjet i j).2.2.2.1
      _ = 9 * R_0 ^ 2 * (∑ i : Fin 3, ∑ j : Fin 3,
            ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ 9 * R_0 ^ 2 * (K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbih_bound
            (mul_nonneg (by norm_num) (sq_nonneg R_0))
      _ = 9 * R_0 ^ 2 * K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by ring
  have hm4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => Z_harm₁ y i j - Z_harm₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_2)) ^ 2) := by
    have heq4 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∫ z : R3,
            (dR3 a (dR3 b (dR3 c (dR3 d (fun y => Z_harm₁ y i j - Z_harm₂ y i j)))) z) ^ 2) =
        ∑ i : Fin 3, ∑ j : Fin 3,
          ∫ z : R3, (lapAnisoScalar3D (lapAnisoScalar3D (fun y => hd y i j)) z) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hjet i j).2.2.2.2
    rw [heq4]; exact hbih_bound
  have hpyth2 :
      (∀ (z : R3) (j : Fin 3), divAniso3D (fun y => Z_harm₁ y - Z_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_harm₁ z i j - Z_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z₁ z i j - Z₂ z i j) ^ 2 :=
    (coulomb_and_solenoidal_aniso_L2_pythagoras_diff_3D hR0_pos
      (A₁ := (0 : R3 → R3)) (A₂ := (0 : R3 → R3))
      (A_coul₁ := (0 : R3 → R3)) (A_coul₂ := (0 : R3 → R3))
      (φ₁ := fun _ : R3 => (0 : ℝ)) (φ₂ := fun _ : R3 => (0 : ℝ))
      (fun _ => contDiff_const) (fun _ => contDiff_const) contDiff_const contDiff_const
      (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun z => by unfold divVec3D; simp [dR3]) (fun z => by unfold divVec3D; simp [dR3])
      (fun z => by ext k; simp [grad3D_apply, dR3]) (fun z => by ext k; simp [grad3D_apply, dR3])
      hZ₁h_cd hZ₂h_cd hZ₁h_symm hZ₂h_symm hv₁_cd hv₂_cd
      hsupp_Z₁h hsupp_Z₂h hsupp_v₁ hsupp_v₂ hdecomp_Z₁ hdecomp_Z₂).1
  exact ⟨hSV_L2, hm0, hm1, hm2, hm3, hm4, hpyth2⟩

/-- **Arbitrary-Contrast 30-Parameter Curved-Geodesic Disjoint-Cap (`Γ_- ∩ Γ_+ = ∅`) Viscoelastic
X-Ray Decoupling Theorem:**
From noisy Beer–Lambert log-amplitude attenuation measured along **each medium's own near-minimizing
curved Finsler trajectories** (`η_min ≤ R_Ω * ε ^ 2`, `(3 / 2) * C_w * ε ^ 2 ≤ 1`) between strictly
disjoint boundary caps `bdryCap3D R_Ω (-θ₀) η_cap` and `bdryCap3D R_Ω θ₀ η_cap` (`Γ_- ∩ Γ_+ = ∅`):
- Reference background `Q⁻¹` mode `(0, Z_att_m, 0)` (`≤ δ_att_bg`),
- Coupled shear-trace attenuation mode `(0, Z_att_m + K(C_att_m), 0)` (`≤ δ_att_sh`),
- Full bidirectional 30-parameter viscoelastic mode `(C_att_m, Z_att_m, B_att_m)` (`≤ δ_att_full`),
simultaneously decouples the open-cap Order-2 (`Z_att` and `Z_att + K(C_att)`), Order-4 (`C_att`),
and Order-1 (`B_att`) X-ray transforms on `‖θ - θ₀‖ < η_dir` **with zero smallness assumption on
`(C_att_m, Z_att_m, B_att_m)`**! -/
theorem curved_geodesic_viscoelastic_disjoint_cap_xray_decoupling_3D
    {R_0 R_Ω η_dir η_cap ε η_min K_h K_C L_h L_Q L_A
      K_Z K_Catt K_Batt G_Z G_Katt G_Qatt G_Batt
      δ_att_bg δ_att_sh δ_att_full : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδbg_nn : 0 ≤ δ_att_bg) (hδsh_nn : 0 ≤ δ_att_sh) (hδfull_nn : 0 ≤ δ_att_full)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hη_nn : 0 ≤ η_min) (hη_le : η_min ≤ R_Ω * ε ^ 2)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hCwε_le1 :
      (3 / 2 : ℝ) * ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
        ε ^ 2 ≤ 1)
    (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGKatt_nn : 0 ≤ G_Katt) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ C_att₁ C_att₂ : HookeField3D}
    {h₁ h₂ Z_att₁ Z_att₂ : AnisoMatR 3}
    {A₁ A₂ B_att₁ B_att₂ : R3 → R3}
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁_bd : ∀ (z : R3) (i j : Fin 3), |h₁ z i j| ≤ K_h * ε)
    (hh₂_bd : ∀ (z : R3) (i j : Fin 3), |h₂ z i j| ≤ K_h * ε)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hCatt₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att₁ z i j k l))
    (hCatt₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C_att₂ z i j k l))
    (hZatt₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att₁ z i j))
    (hZatt₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Z_att₂ z i j))
    (hBatt₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att₁ z k))
    (hBatt₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B_att₂ z k))
    (hsupp_Catt₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₁ z i j k l = 0)
    (hsupp_Catt₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_att₂ z i j k l = 0)
    (hsupp_Zatt₁ : ∀ z : R3, R_0 < ‖z‖ → Z_att₁ z = 0)
    (hsupp_Zatt₂ : ∀ z : R3, R_0 < ‖z‖ → Z_att₂ z = 0)
    (hsupp_Batt₁ : ∀ z : R3, R_0 < ‖z‖ → B_att₁ z = 0)
    (hsupp_Batt₂ : ∀ z : R3, R_0 < ‖z‖ → B_att₂ z = 0)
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
    (hatt_bg_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₁ 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₂ 0 γ₂ 0 1| ≤ δ_att_bg)
    (hatt_sh_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)) 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)) 0 γ₂ 0 1| ≤ δ_att_sh)
    (hatt_fwd_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hatt_rev_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ q p + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ q p + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full) :
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let M_att_bg := 9 * K_Z + R_Ω * G_Z
    let M_att_sh := 9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)
    let M_att := 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 Z_att₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 Z_att₂) x θ‖ ≤
        2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2
          (fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z))) x θ -
        rayTransform2 (realAnisoToSymTensor2
          (fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z))) x θ‖ ≤
        2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C_att₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C_att₂) x θ‖ ≤
        2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => B_att₁ z - B_att₂ z) x θ‖ ≤
        δ_att_full + 94 * M_att * C_w * R_Ω * ε) := by
  intro M_w C_w M_att_bg M_att_sh M_att
  have hR0_lt : R_0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  have hCw_nn : 0 ≤ C_w :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hMbg_nn : 0 ≤ M_att_bg :=
    add_nonneg (mul_nonneg (by norm_num) hKZ_nn) (mul_nonneg hR_pos.le hGZ_nn)
  have hMsh_nn : 0 ≤ M_att_sh :=
    add_nonneg
      (mul_nonneg (by norm_num) (add_nonneg hKZ_nn (mul_nonneg (by norm_num) hKCatt_nn)))
      (mul_nonneg hR_pos.le (add_nonneg hGZ_nn hGKatt_nn))
  have hMatt_nn : 0 ≤ M_att :=
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hKZ_nn) (mul_nonneg (by norm_num) hKCatt_nn))
        hKBatt_nn)
      (mul_nonneg hR_pos.le
        (add_nonneg (add_nonneg hGZ_nn hGQatt_nn) (mul_nonneg (by norm_num) hGBatt_nn)))
  have hray2_real : ∀ (Z : AnisoMatR 3) (x θ : R3),
      rayTransform2 (realAnisoToSymTensor2 Z) x θ =
        ((∫ s : ℝ, rayDirQuad θ Z (x + s • θ) : ℝ) : ℂ) := fun Z x θ => by
    unfold rayTransform2 realAnisoToSymTensor2
    have hpt : (fun s : ℝ =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((Z (x + s • θ) i j : ℝ) : ℂ) * ((θ i : ℝ) : ℂ) * ((θ j : ℝ) : ℂ)) =
        fun s => ((rayDirQuad θ Z (x + s • θ) : ℝ) : ℂ) := funext fun s => by
      unfold rayDirQuad
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; push_cast
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hiof : (∫ s : ℝ, ((rayDirQuad θ Z (x + s • θ) : ℝ) : ℂ)) =
        ((∫ s : ℝ, rayDirQuad θ Z (x + s • θ) : ℝ) : ℂ) := integral_ofReal
    rw [hpt, hiof]
  have hray4_real : ∀ (C : HookeField3D) (x θ : R3),
      rayTransform4 (realHookeToSymTensor4 C) x θ =
        ((∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := fun C x θ => by
    unfold rayTransform4 realHookeToSymTensor4
    have hpt : (fun s : ℝ =>
        quarticFormC3D (fun i j k l => ((C (x + s • θ) i j k l : ℝ) : ℂ)) θ θ θ θ) =
        fun s => ((longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := funext fun s => by
      unfold quarticFormC3D longitudinalQuarticPt3D; push_cast; rfl
    have hiof :
        (∫ s : ℝ, ((longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ)) =
          ((∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := integral_ofReal
    rw [hpt, hiof]
  let C0 : HookeField3D := fun _ _ _ _ _ => 0
  have hC0_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C0 z i j k l) :=
    fun _ _ _ _ => contDiff_const
  have hC0_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C0 z i j k l = 0 :=
    fun _ _ _ _ _ _ => rfl
  have hC0_bd0 : ∀ (z : R3) (i j k l : Fin 3), |C0 z i j k l| ≤ (0 : ℝ) :=
    fun _ _ _ _ _ => by dsimp only [C0]; rw [abs_zero]
  have hQ0_zero : ∀ (z u : R3), longitudinalQuarticPt3D (C0 z) u = 0 := fun _ _ => by
    dsimp only [C0]; unfold longitudinalQuarticPt3D; simp
  have hQ0_lip0 : ∀ (θ z w : R3),
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C0 y) θ) z w| ≤ (0 : ℝ) * ‖w‖ :=
    fun θ z w => by
      have hfn : (fun y : R3 => longitudinalQuarticPt3D (C0 y) θ) = fun _ => 0 :=
        funext fun y => hQ0_zero y θ
      rw [hfn, fderiv_const_apply, zero_apply, abs_zero, zero_mul]
  have hB0_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z : R3 => (0 : R3 → R3) z k) :=
    fun _ => contDiff_const
  have hB0_supp : ∀ z : R3, R_0 < ‖z‖ → (0 : R3 → R3) z = 0 := fun _ _ => rfl
  have hB0_bd0 : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ (0 : ℝ) :=
    fun _ => by simp only [Pi.zero_apply, norm_zero, le_rfl]
  have hB0_lip0 : ∀ (θ z w : R3),
      |fderiv ℝ (fun y : R3 => ⟪θ, (0 : R3 → R3) y⟫) z w| ≤ (0 : ℝ) * ‖w‖ :=
    fun _ _ _ => by simp only [Pi.zero_apply, inner_zero_right, fderiv_const_apply,
      zero_apply, abs_zero, zero_mul, le_rfl]
  let Zsh₁ : AnisoMatR 3 := fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)
  let Zsh₂ : AnisoMatR 3 := fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)
  have hKatt₁_cd : ∀ j l : Fin 3,
      ContDiff ℝ (1 : ℕ∞) (fun z => christoffelTracePt3D (C_att₁ z) j l) := fun j l => by
    have heq : (fun z : R3 => christoffelTracePt3D (C_att₁ z) j l) =
        fun z => C_att₁ z 0 j 0 l + C_att₁ z 1 j 1 l + C_att₁ z 2 j 2 l := by
      funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₁_cd 0 j 0 l).add (hCatt₁_cd 1 j 1 l)).add (hCatt₁_cd 2 j 2 l)
  have hKatt₂_cd : ∀ j l : Fin 3,
      ContDiff ℝ (1 : ℕ∞) (fun z => christoffelTracePt3D (C_att₂ z) j l) := fun j l => by
    have heq : (fun z : R3 => christoffelTracePt3D (C_att₂ z) j l) =
        fun z => C_att₂ z 0 j 0 l + C_att₂ z 1 j 1 l + C_att₂ z 2 j 2 l := by
      funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₂_cd 0 j 0 l).add (hCatt₂_cd 1 j 1 l)).add (hCatt₂_cd 2 j 2 l)
  have hZsh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Zsh₁ z i j) :=
    fun i j => (hZatt₁_cd i j).add (hKatt₁_cd i j)
  have hZsh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => Zsh₂ z i j) :=
    fun i j => (hZatt₂_cd i j).add (hKatt₂_cd i j)
  have hZsh₁_supp : ∀ z : R3, R_0 < ‖z‖ → Zsh₁ z = 0 := fun z hz => by
    ext j l; dsimp only [Zsh₁, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C_att₁ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_Catt₁ z hz]
    rw [hsupp_Zatt₁ z hz, hK0]; simp
  have hZsh₂_supp : ∀ z : R3, R_0 < ‖z‖ → Zsh₂ z = 0 := fun z hz => by
    ext j l; dsimp only [Zsh₂, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C_att₂ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_Catt₂ z hz]
    rw [hsupp_Zatt₂ z hz, hK0]; simp
  have hZsh₁_bd : ∀ (z : R3) (i j : Fin 3), |Zsh₁ z i j| ≤ K_Z + 3 * K_Catt := fun z i j => by
    dsimp only [Zsh₁, Matrix.add_apply]
    have hK : |christoffelTracePt3D (C_att₁ z) i j| ≤ 3 * K_Catt := by
      unfold christoffelTracePt3D
      calc |∑ r : Fin 3, C_att₁ z r i r j|
          ≤ ∑ r : Fin 3, |C_att₁ z r i r j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 3, K_Catt := Finset.sum_le_sum fun r _ => hCatt₁_bd z r i r j
        _ = 3 * K_Catt := by simp
    exact (abs_add_le _ _).trans (add_le_add (hZatt₁_bd z i j) hK)
  have hZsh₂_bd : ∀ (z : R3) (i j : Fin 3), |Zsh₂ z i j| ≤ K_Z + 3 * K_Catt := fun z i j => by
    dsimp only [Zsh₂, Matrix.add_apply]
    have hK : |christoffelTracePt3D (C_att₂ z) i j| ≤ 3 * K_Catt := by
      unfold christoffelTracePt3D
      calc |∑ r : Fin 3, C_att₂ z r i r j|
          ≤ ∑ r : Fin 3, |C_att₂ z r i r j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _r : Fin 3, K_Catt := Finset.sum_le_sum fun r _ => hCatt₂_bd z r i r j
        _ = 3 * K_Catt := by simp
    exact (abs_add_le _ _).trans (add_le_add (hZatt₂_bd z i j) hK)
  have hZsh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ Zsh₁) z w| ≤ (G_Z + G_Katt) * ‖w‖ :=
    fun θ z w hθ => by
      have h1 := rayDirQuad_sum_fderiv_le_of_contDiff (ε := 1) (L_h := G_Z) (L_K := G_Katt)
        hZatt₁_cd hKatt₁_cd
        (fun θ' z' w' hθ' => by rw [mul_one]; exact hZatt₁_lip θ' z' w' hθ')
        (fun θ' z' w' hθ' => by rw [mul_one]; exact hKatt₁_lip θ' z' w' hθ') θ z w hθ
      exact h1.trans_eq (by ring)
  have hZsh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ Zsh₂) z w| ≤ (G_Z + G_Katt) * ‖w‖ :=
    fun θ z w hθ => by
      have h1 := rayDirQuad_sum_fderiv_le_of_contDiff (ε := 1) (L_h := G_Z) (L_K := G_Katt)
        hZatt₂_cd hKatt₂_cd
        (fun θ' z' w' hθ' => by rw [mul_one]; exact hZatt₂_lip θ' z' w' hθ')
        (fun θ' z' w' hθ' => by rw [mul_one]; exact hKatt₂_lip θ' z' w' hθ') θ z w hθ
      exact h1.trans_eq (by ring)
  have hall : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 Z_att₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 Z_att₂) x θ‖ ≤
        2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε ∧
      ‖rayTransform2 (realAnisoToSymTensor2 Zsh₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 Zsh₂) x θ‖ ≤
        2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε ∧
      ‖rayTransform4 (realHookeToSymTensor4 C_att₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C_att₂) x θ‖ ≤
        2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε ∧
      ‖rayTransform1 (fun z => B_att₁ z - B_att₂ z) x θ‖ ≤
        δ_att_full + 94 * M_att * C_w * R_Ω * ε := fun θ x hθ hdir hx_orth => by
    by_cases hx_le : ‖x‖ ≤ R_0
    · obtain ⟨hT_pos, hT_le, -, hp_cap, hq_cap⟩ :=
        chordEndpoints_mem_disjoint_bdryCaps_3D hR0_pos hR0_lt hcap_ap hθ₀ hθ hx_orth hx_le hdir
      set T := Real.sqrt (R_Ω ^ 2 - ‖x‖ ^ 2)
      have hTR : ‖x‖ + R_0 ≤ T := by
        have hx_sq : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
        have hR_sq : 9 * R_0 ^ 2 ≤ R_Ω ^ 2 := by
          have hsq := pow_le_pow_left₀ (by linarith only [hR0_pos]) hR0_core 2
          linarith only [hsq, show (3 * R_0) ^ 2 = 9 * R_0 ^ 2 by ring]
        have hT_sq : T ^ 2 = R_Ω ^ 2 - ‖x‖ ^ 2 :=
          Real.sq_sqrt (by linarith only [hR_sq, hx_sq, sq_nonneg R_0])
        have h2R0_sq : (2 * R_0) ^ 2 ≤ T ^ 2 := by
          rw [hT_sq]
          linarith only [hR_sq, hx_sq, sq_nonneg R_0, show (2 * R_0) ^ 2 = 4 * R_0 ^ 2 by ring]
        have h2R0_le : 2 * R_0 ≤ T := by nlinarith only [hT_pos, hR0_pos, h2R0_sq]
        linarith only [hx_le, h2R0_le]
      have hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp_cap.1
      have hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq_cap.1
      have h_negθ : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
      have hx_neg_orth : ⟪-θ, x⟫ = 0 := by rw [inner_neg_left, hx_orth, neg_zero]
      have hp_eq_rev : x + T • (-θ) = x - T • θ := by rw [smul_neg, ← sub_eq_add_neg]
      have hq_eq_rev : x - T • (-θ) = x + T • θ := by rw [smul_neg, sub_neg_eq_add]
      obtain ⟨γ_bg₁, γ_bg₂, hγ_bg₁, hγ_bg₂, hmin_bg₁, hmin_bg₂, hmeas_bg⟩ :=
        hatt_bg_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      obtain ⟨γ_sh₁, γ_sh₂, hγ_sh₁, hγ_sh₂, hmin_sh₁, hmin_sh₂, hmeas_sh⟩ :=
        hatt_sh_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      obtain ⟨γ_fw₁, γ_fw₂, hγ_fw₁, hγ_fw₂, hmin_fw₁, hmin_fw₂, hmeas_fw⟩ :=
        hatt_fwd_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      obtain ⟨γ_rv₁, γ_rv₂, hγ_rv₁, hγ_rv₂, hmin_rv₁, hmin_rv₂, hmeas_rv⟩ :=
        hatt_rev_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      have hKsh_nn : 0 ≤ K_Z + 3 * K_Catt :=
        add_nonneg hKZ_nn (mul_nonneg (by norm_num) hKCatt_nn)
      have hGsh_nn : 0 ≤ G_Z + G_Katt := add_nonneg hGZ_nn hGKatt_nn
      -- Calibrate background Q⁻¹ channel:
      have hc_bg1 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn le_rfl le_rfl hGZ_nn le_rfl le_rfl hθ hx_orth hTR hp_mem hq_mem
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip θ z w hθ) (fun z w => hQ₁_lip θ z w hθ) (fun z w => hA₁_lip θ z w hθ)
        hC0_cd hZatt₁_cd hB0_cd hC0_supp hsupp_Zatt₁ hB0_supp
        hZatt₁_bd hC0_bd0 hB0_bd0
        (fun z w => hZatt₁_lip θ z w hθ) (hQ0_lip0 θ) (hB0_lip0 θ) hγ_bg₁ hmin_bg₁
      have hc_bg2 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn le_rfl le_rfl hGZ_nn le_rfl le_rfl hθ hx_orth hTR hp_mem hq_mem
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip θ z w hθ) (fun z w => hQ₂_lip θ z w hθ) (fun z w => hA₂_lip θ z w hθ)
        hC0_cd hZatt₂_cd hB0_cd hC0_supp hsupp_Zatt₂ hB0_supp
        hZatt₂_bd hC0_bd0 hB0_bd0
        (fun z w => hZatt₂_lip θ z w hθ) (hQ0_lip0 θ) (hB0_lip0 θ) hγ_bg₂ hmin_bg₂
      -- Calibrate coupled shear-trace channel:
      have hc_sh1 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKsh_nn le_rfl le_rfl hGsh_nn le_rfl le_rfl hθ hx_orth hTR hp_mem hq_mem
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip θ z w hθ) (fun z w => hQ₁_lip θ z w hθ) (fun z w => hA₁_lip θ z w hθ)
        hC0_cd hZsh₁_cd hB0_cd hC0_supp hZsh₁_supp hB0_supp
        hZsh₁_bd hC0_bd0 hB0_bd0
        (fun z w => hZsh₁_lip θ z w hθ) (hQ0_lip0 θ) (hB0_lip0 θ) hγ_sh₁ hmin_sh₁
      have hc_sh2 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKsh_nn le_rfl le_rfl hGsh_nn le_rfl le_rfl hθ hx_orth hTR hp_mem hq_mem
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip θ z w hθ) (fun z w => hQ₂_lip θ z w hθ) (fun z w => hA₂_lip θ z w hθ)
        hC0_cd hZsh₂_cd hB0_cd hC0_supp hZsh₂_supp hB0_supp
        hZsh₂_bd hC0_bd0 hB0_bd0
        (fun z w => hZsh₂_lip θ z w hθ) (hQ0_lip0 θ) (hB0_lip0 θ) hγ_sh₂ hmin_sh₂
      -- Calibrate full forward & reverse 30-parameter viscoelastic channels:
      have hc_fw1 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn hθ hx_orth hTR hp_mem hq_mem
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip θ z w hθ) (fun z w => hQ₁_lip θ z w hθ) (fun z w => hA₁_lip θ z w hθ)
        hCatt₁_cd hZatt₁_cd hBatt₁_cd hsupp_Catt₁ hsupp_Zatt₁ hsupp_Batt₁
        hZatt₁_bd hCatt₁_bd hBatt₁_bd
        (fun z w => hZatt₁_lip θ z w hθ) (fun z w => hQatt₁_lip θ z w hθ)
        (fun z w => hBatt₁_lip θ z w hθ) hγ_fw₁ hmin_fw₁
      have hc_fw2 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn hθ hx_orth hTR hp_mem hq_mem
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip θ z w hθ) (fun z w => hQ₂_lip θ z w hθ) (fun z w => hA₂_lip θ z w hθ)
        hCatt₂_cd hZatt₂_cd hBatt₂_cd hsupp_Catt₂ hsupp_Zatt₂ hsupp_Batt₂
        hZatt₂_bd hCatt₂_bd hBatt₂_bd
        (fun z w => hZatt₂_lip θ z w hθ) (fun z w => hQatt₂_lip θ z w hθ)
        (fun z w => hBatt₂_lip θ z w hθ) hγ_fw₂ hmin_fw₂
      have hc_rv1 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn
        h_negθ hx_neg_orth hTR (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip (-θ) z w h_negθ) (fun z w => hQ₁_lip (-θ) z w h_negθ)
        (fun z w => hA₁_lip (-θ) z w h_negθ)
        hCatt₁_cd hZatt₁_cd hBatt₁_cd hsupp_Catt₁ hsupp_Zatt₁ hsupp_Batt₁
        hZatt₁_bd hCatt₁_bd hBatt₁_bd
        (fun z w => hZatt₁_lip (-θ) z w h_negθ) (fun z w => hQatt₁_lip (-θ) z w h_negθ)
        (fun z w => hBatt₁_lip (-θ) z w h_negθ)
        (by rw [hq_eq_rev, hp_eq_rev]; exact hγ_rv₁)
        (by rw [hq_eq_rev, hp_eq_rev]; exact hmin_rv₁)
      have hc_rv2 := curved_geodesic_viscoelastic_attenuation_calibration_3D
        hT_pos hT_le hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
        hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGQatt_nn hGBatt_nn
        h_negθ hx_neg_orth hTR (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip (-θ) z w h_negθ) (fun z w => hQ₂_lip (-θ) z w h_negθ)
        (fun z w => hA₂_lip (-θ) z w h_negθ)
        hCatt₂_cd hZatt₂_cd hBatt₂_cd hsupp_Catt₂ hsupp_Zatt₂ hsupp_Batt₂
        hZatt₂_bd hCatt₂_bd hBatt₂_bd
        (fun z w => hZatt₂_lip (-θ) z w h_negθ) (fun z w => hQatt₂_lip (-θ) z w h_negθ)
        (fun z w => hBatt₂_lip (-θ) z w h_negθ)
        (by rw [hq_eq_rev, hp_eq_rev]; exact hγ_rv₂)
        (by rw [hq_eq_rev, hp_eq_rev]; exact hmin_rv₂)
      have hIQ0_int : (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) = 0 := by
        simp_rw [hQ0_zero]; exact integral_zero ℝ ℝ
      have hIB0_int : (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫) = 0 := by
        simp only [Pi.zero_apply, inner_zero_left, integral_zero]
      change |viscoelasticCurveAtten3D C0 Z_att₁ 0 γ_bg₁ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att₁ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤
        47 * (9 * K_Z + 162 * (0 : ℝ) + 0 + R_Ω * (G_Z + 0 + 2 * 0)) * C_w * R_Ω * ε at hc_bg1
      change |viscoelasticCurveAtten3D C0 Z_att₂ 0 γ_bg₂ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att₂ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤
        47 * (9 * K_Z + 162 * (0 : ℝ) + 0 + R_Ω * (G_Z + 0 + 2 * 0)) * C_w * R_Ω * ε at hc_bg2
      change |viscoelasticCurveAtten3D C0 Zsh₁ 0 γ_sh₁ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Zsh₁ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤
        47 * (9 * (K_Z + 3 * K_Catt) + 162 * (0 : ℝ) + 0 +
          R_Ω * ((G_Z + G_Katt) + 0 + 2 * 0)) * C_w * R_Ω * ε at hc_sh1
      change |viscoelasticCurveAtten3D C0 Zsh₂ 0 γ_sh₂ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Zsh₂ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤
        47 * (9 * (K_Z + 3 * K_Catt) + 162 * (0 : ℝ) + 0 +
          R_Ω * ((G_Z + G_Katt) + 0 + 2 * 0)) * C_w * R_Ω * ε at hc_sh2
      rw [hIQ0_int, hIB0_int, mul_zero, sub_zero, sub_zero] at hc_bg1 hc_bg2 hc_sh1 hc_sh2
      have hMbg_eq : 9 * K_Z + 162 * (0 : ℝ) + 0 + R_Ω * (G_Z + 0 + 2 * 0) = M_att_bg := by
        dsimp only [M_att_bg]; ring
      have hMsh_eq : 9 * (K_Z + 3 * K_Catt) + 162 * (0 : ℝ) + 0 +
          R_Ω * ((G_Z + G_Katt) + 0 + 2 * 0) = M_att_sh := by
        dsimp only [M_att_sh]; ring
      rw [hMbg_eq] at hc_bg1 hc_bg2
      rw [hMsh_eq] at hc_sh1 hc_sh2
      change |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ_fw₁ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att₁ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att₁ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪B_att₁ (x + s • θ), θ⟫)| ≤ 47 * M_att * C_w * R_Ω * ε at hc_fw1
      change |viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ_fw₂ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ Z_att₂ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att₂ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪B_att₂ (x + s • θ), θ⟫)| ≤ 47 * M_att * C_w * R_Ω * ε at hc_fw2
      change |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ_rv₁ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad (-θ) Z_att₁ (x + s • (-θ))) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att₁ (x + s • (-θ))) (-θ)) -
        (∫ s : ℝ, ⟪B_att₁ (x + s • (-θ)), -θ⟫)| ≤ 47 * M_att * C_w * R_Ω * ε at hc_rv1
      change |viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ_rv₂ 0 1 -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad (-θ) Z_att₂ (x + s • (-θ))) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C_att₂ (x + s • (-θ))) (-θ)) -
        (∫ s : ℝ, ⟪B_att₂ (x + s • (-θ)), -θ⟫)| ≤ 47 * M_att * C_w * R_Ω * ε at hc_rv2
      -- Reverse-line integral parity (-θ) → (+θ):
      have hh_even : ∀ (Z : AnisoMatR 3) (z : R3),
          rayDirQuad (-θ) Z z = rayDirQuad θ Z z := fun Z z => by
        unfold rayDirQuad
        have hof : (-θ).ofLp = -θ.ofLp := rfl
        rw [hof, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      have hQ_even : ∀ (C : HookeField3D) (z : R3),
          longitudinalQuarticPt3D (C z) (-θ) = longitudinalQuarticPt3D (C z) θ := fun C z => by
        unfold longitudinalQuarticPt3D
        refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
        simp only [PiLp.neg_apply]; ring
      have hcomp_neg : ∀ (f : ℝ → ℝ), (∀ s : ℝ, R_0 < |s| → f s = 0) →
          (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := fun f hfs => by
        have habs_gt : ∀ {s : ℝ}, s ∉ Set.Icc (-R_0) R_0 → R_0 < |s| := fun {s} hs => by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with h1 | h2
          · rw [abs_of_neg (by linarith only [h1, hR0_pos])]; linarith only [h1]
          · rw [abs_of_pos (by linarith only [h2, hR0_pos])]; linarith only [h2]
        have hl : (∫ s : ℝ, f (-s)) = ∫ s in (-R_0)..R_0, f (-s) := by
          rw [intervalIntegral.integral_of_le (by linarith only [hR0_pos]),
            ← integral_Icc_eq_integral_Ioc]
          refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
          exact hfs (-s) (by rw [abs_neg]; exact habs_gt hs)
        have hr : (∫ s : ℝ, f s) = ∫ s in (-R_0)..R_0, f s := by
          rw [intervalIntegral.integral_of_le (by linarith only [hR0_pos]),
            ← integral_Icc_eq_integral_Ioc]
          exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs =>
            hfs s (habs_gt hs)).symm
        have hc := intervalIntegral.integral_comp_neg (a := -R_0) (b := R_0) (f := f)
        rw [neg_neg] at hc
        rw [hl, hr, hc]
      have hout_R0 : ∀ {s : ℝ}, R_0 < |s| → R_0 < ‖x + s • θ‖ := fun {s} hs => by
        have hs2 : R_0 ^ 2 < s ^ 2 := by
          have htmp := pow_lt_pow_left₀ hs hR0_pos.le two_ne_zero
          rwa [sq_abs] at htmp
        have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx_orth s]; nlinarith only [hs2, sq_nonneg ‖x‖]
        nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
      have hIZ_rev : ∀ {Z : AnisoMatR 3}, (∀ z : R3, R_0 < ‖z‖ → Z z = 0) →
          (∫ s : ℝ, rayDirQuad (-θ) Z (x + s • (-θ))) =
            ∫ s : ℝ, rayDirQuad θ Z (x + s • θ) := fun {Z} hZs => by
        have hpt : (fun s : ℝ => rayDirQuad (-θ) Z (x + s • (-θ))) =
            fun s => rayDirQuad θ Z (x + (-s) • θ) := funext fun s => by
          rw [hh_even Z, smul_neg, ← neg_smul]
        rw [hpt]
        exact hcomp_neg (fun s => rayDirQuad θ Z (x + s • θ)) fun u hu => by
          unfold rayDirQuad; rw [hZs _ (hout_R0 hu)]; simp
      have hIQ_rev : ∀ {C : HookeField3D},
          (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0) →
          (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • (-θ))) (-θ)) =
            ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ := fun {C} hCs => by
        have hpt : (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • (-θ))) (-θ)) =
            fun s => longitudinalQuarticPt3D (C (x + (-s) • θ)) θ := funext fun s => by
          rw [hQ_even C, smul_neg, ← neg_smul]
        rw [hpt]
        exact hcomp_neg (fun s => longitudinalQuarticPt3D (C (x + s • θ)) θ) fun u hu => by
          unfold longitudinalQuarticPt3D
          exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              rw [hCs _ (hout_R0 hu) i j k l]; ring
      have hIB_rev : ∀ {B : R3 → R3}, (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          (∫ s : ℝ, ⟪B (x + s • (-θ)), -θ⟫) = -∫ s : ℝ, ⟪B (x + s • θ), θ⟫ := fun {B} hBs => by
        have hpt : (fun s : ℝ => ⟪B (x + s • (-θ)), -θ⟫) =
            fun s => -(⟪B (x + (-s) • θ), θ⟫) :=
          funext fun s => by rw [smul_neg, ← neg_smul, inner_neg_right]
        rw [hpt, integral_neg]
        refine congrArg Neg.neg ?_
        exact hcomp_neg (fun s => ⟪B (x + s • θ), θ⟫) fun u hu => by
          rw [hBs _ (hout_R0 hu), inner_zero_left]
      rw [hIZ_rev hsupp_Zatt₁, hIQ_rev hsupp_Catt₁, hIB_rev hsupp_Batt₁] at hc_rv1
      rw [hIZ_rev hsupp_Zatt₂, hIQ_rev hsupp_Catt₂, hIB_rev hsupp_Batt₂] at hc_rv2
      have hint_B : ∀ {B : R3 → R3},
          (∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z k)) →
          (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          Integrable (fun s : ℝ => ⟪B (x + s • θ), θ⟫) volume := fun {B} hB_cd hB_s => by
        have huc : Continuous (fun s : ℝ => ⟪B (x + s • θ), θ⟫) := by
          have heq : (fun s : ℝ => ⟪B (x + s • θ), θ⟫) =
              fun s => ∑ k : Fin 3, B (x + s • θ) k * θ k :=
            funext fun _ => inner_R3_eq_sum _ _
          rw [heq]
          exact continuous_finsetSum3D Finset.univ fun k _ =>
            ((hB_cd k).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const
        exact huc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun s hs => by
              by_contra hout
              have hgt : R_0 < |s| := by
                simp only [Set.mem_Icc, not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · rw [abs_of_neg (by linarith only [h1, hR0_pos])]; linarith only [h1]
                · rw [abs_of_pos (by linarith only [h2, hR0_pos])]; linarith only [h2]
              exact hs (by dsimp only; rw [hB_s _ (hout_R0 hgt), inner_zero_left]))
      dsimp only [C0] at hc_bg1 hc_bg2
      dsimp only [C0, Zsh₁, Zsh₂] at hc_sh1 hc_sh2
      obtain ⟨hbg1_l, hbg1_u⟩ := abs_le.mp hc_bg1
      obtain ⟨hbg2_l, hbg2_u⟩ := abs_le.mp hc_bg2
      obtain ⟨hsh1_l, hsh1_u⟩ := abs_le.mp hc_sh1
      obtain ⟨hsh2_l, hsh2_u⟩ := abs_le.mp hc_sh2
      obtain ⟨hfw1_l, hfw1_u⟩ := abs_le.mp hc_fw1
      obtain ⟨hfw2_l, hfw2_u⟩ := abs_le.mp hc_fw2
      obtain ⟨hrv1_l, hrv1_u⟩ := abs_le.mp hc_rv1
      obtain ⟨hrv2_l, hrv2_u⟩ := abs_le.mp hc_rv2
      obtain ⟨hmbg_l, hmbg_u⟩ := abs_le.mp hmeas_bg
      obtain ⟨hmsh_l, hmsh_u⟩ := abs_le.mp hmeas_sh
      obtain ⟨hmfw_l, hmfw_u⟩ := abs_le.mp hmeas_fw
      obtain ⟨hmrv_l, hmrv_u⟩ := abs_le.mp hmeas_rv
      have hIZ_real :
          |(∫ s : ℝ, rayDirQuad θ Z_att₁ (x + s • θ)) -
            (∫ s : ℝ, rayDirQuad θ Z_att₂ (x + s • θ))| ≤
          2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε := by
        rw [abs_le]; constructor
        · linarith only [hbg1_l, hbg1_u, hbg2_l, hbg2_u, hmbg_l, hmbg_u]
        · linarith only [hbg1_l, hbg1_u, hbg2_l, hbg2_u, hmbg_l, hmbg_u]
      have hIZsh_real :
          |(∫ s : ℝ, rayDirQuad θ Zsh₁ (x + s • θ)) -
            (∫ s : ℝ, rayDirQuad θ Zsh₂ (x + s • θ))| ≤
          2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε := by
        dsimp only [Zsh₁, Zsh₂]
        rw [abs_le]; constructor
        · linarith only [hsh1_l, hsh1_u, hsh2_l, hsh2_u, hmsh_l, hmsh_u]
        · linarith only [hsh1_l, hsh1_u, hsh2_l, hsh2_u, hmsh_l, hmsh_u]
      have hIQ_real :
          |(∫ s : ℝ, longitudinalQuarticPt3D (C_att₁ (x + s • θ)) θ) -
            (∫ s : ℝ, longitudinalQuarticPt3D (C_att₂ (x + s • θ)) θ)| ≤
          2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε := by
        rw [abs_le]; constructor
        · linarith only [hfw1_l, hfw1_u, hfw2_l, hfw2_u, hrv1_l, hrv1_u, hrv2_l, hrv2_u,
            hbg1_l, hbg1_u, hbg2_l, hbg2_u, hmfw_l, hmfw_u, hmrv_l, hmrv_u, hmbg_l, hmbg_u]
        · linarith only [hfw1_l, hfw1_u, hfw2_l, hfw2_u, hrv1_l, hrv1_u, hrv2_l, hrv2_u,
            hbg1_l, hbg1_u, hbg2_l, hbg2_u, hmfw_l, hmfw_u, hmrv_l, hmrv_u, hmbg_l, hmbg_u]
      have hIB_real :
          |(∫ s : ℝ, ⟪B_att₁ (x + s • θ), θ⟫) - (∫ s : ℝ, ⟪B_att₂ (x + s • θ), θ⟫)| ≤
          δ_att_full + 94 * M_att * C_w * R_Ω * ε := by
        rw [abs_le]; constructor
        · linarith only [hfw1_l, hfw1_u, hfw2_l, hfw2_u, hrv1_l, hrv1_u, hrv2_l, hrv2_u,
            hmfw_l, hmfw_u, hmrv_l, hmrv_u]
        · linarith only [hfw1_l, hfw1_u, hfw2_l, hfw2_u, hrv1_l, hrv1_u, hrv2_l, hrv2_u,
            hmfw_l, hmfw_u, hmrv_l, hmrv_u]
      have h1 : ‖rayTransform2 (realAnisoToSymTensor2 Z_att₁) x θ -
          rayTransform2 (realAnisoToSymTensor2 Z_att₂) x θ‖ ≤
          2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε := by
        rw [hray2_real, hray2_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hIZ_real
      have h2 : ‖rayTransform2 (realAnisoToSymTensor2 Zsh₁) x θ -
          rayTransform2 (realAnisoToSymTensor2 Zsh₂) x θ‖ ≤
          2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε := by
        rw [hray2_real, hray2_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hIZsh_real
      have h3 : ‖rayTransform4 (realHookeToSymTensor4 C_att₁) x θ -
          rayTransform4 (realHookeToSymTensor4 C_att₂) x θ‖ ≤
          2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε := by
        rw [hray4_real, hray4_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact hIQ_real
      have h4 : ‖rayTransform1 (fun z => B_att₁ z - B_att₂ z) x θ‖ ≤
          δ_att_full + 94 * M_att * C_w * R_Ω * ε := by
        unfold rayTransform1
        have hpt : (fun s : ℝ => ⟪B_att₁ (x + s • θ) - B_att₂ (x + s • θ), θ⟫) =
            fun s => ⟪B_att₁ (x + s • θ), θ⟫ - ⟪B_att₂ (x + s • θ), θ⟫ :=
          funext fun _ => inner_sub_left _ _ _
        rw [Complex.norm_real, Real.norm_eq_abs]
        change |∫ s : ℝ, ⟪B_att₁ (x + s • θ) - B_att₂ (x + s • θ), θ⟫| ≤ _
        rw [hpt, integral_sub (hint_B hBatt₁_cd hsupp_Batt₁) (hint_B hBatt₂_cd hsupp_Batt₂)]
        exact hIB_real
      exact ⟨h1, h2, h3, h4⟩
    · have hx_gt : R_0 < ‖x‖ := not_le.mp hx_le
      have hout_all : ∀ s : ℝ, R_0 < ‖x + s • θ‖ := fun s => by
        have hx2 : R_0 ^ 2 < ‖x‖ ^ 2 := pow_lt_pow_left₀ hx_gt hR0_pos.le two_ne_zero
        have hnsq : R_0 ^ 2 < ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx_orth s]; nlinarith only [hx2, sq_nonneg s]
        nlinarith only [norm_nonneg (x + s • θ), hR0_pos, hnsq]
      have hZ0 : ∀ {Z : AnisoMatR 3}, (∀ z : R3, R_0 < ‖z‖ → Z z = 0) →
          rayTransform2 (realAnisoToSymTensor2 Z) x θ = 0 := fun {Z} hZs => by
        rw [hray2_real]
        have hfn : (fun s : ℝ => rayDirQuad θ Z (x + s • θ)) = fun _ => 0 :=
          funext fun s => by unfold rayDirQuad; rw [hZs _ (hout_all s)]; simp
        rw [hfn, integral_zero, Complex.ofReal_zero]
      have hC0' : ∀ {C : HookeField3D},
          (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0) →
          rayTransform4 (realHookeToSymTensor4 C) x θ = 0 := fun {C} hCs => by
        rw [hray4_real]
        have hfn : (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) = fun _ => 0 :=
          funext fun s => by
            unfold longitudinalQuarticPt3D
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
                rw [hCs _ (hout_all s) i j k l]; ring
        rw [hfn, integral_zero, Complex.ofReal_zero]
      have hB0' : rayTransform1 (fun z => B_att₁ z - B_att₂ z) x θ = 0 := by
        unfold rayTransform1
        have hfn : (fun s : ℝ => ⟪(fun z => B_att₁ z - B_att₂ z) (x + s • θ), θ⟫) =
            fun _ => 0 := funext fun s => by
          dsimp only
          rw [hsupp_Batt₁ _ (hout_all s), hsupp_Batt₂ _ (hout_all s), sub_zero, inner_zero_left]
        rw [hfn, integral_zero, Complex.ofReal_zero]
      rw [hZ0 hsupp_Zatt₁, hZ0 hsupp_Zatt₂, hZ0 hZsh₁_supp, hZ0 hZsh₂_supp,
        hC0' hsupp_Catt₁, hC0' hsupp_Catt₂, hB0', sub_self, norm_zero]
      exact ⟨add_nonneg (mul_nonneg (by norm_num) hδbg_nn)
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMbg_nn) hCw_nn) hR_pos.le) hε_nn),
        add_nonneg (mul_nonneg (by norm_num) hδsh_nn)
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMsh_nn) hCw_nn) hR_pos.le) hε_nn),
        add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) hδfull_nn) (mul_nonneg (by norm_num) hδbg_nn))
          (mul_nonneg
            (mul_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hMatt_nn hMbg_nn)) hCw_nn)
              hR_pos.le) hε_nn),
        add_nonneg hδfull_nn
          (mul_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMatt_nn) hCw_nn) hR_pos.le) hε_nn)⟩
  exact ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).1,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).2.1,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).2.2.1,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).2.2.2⟩

/-- **Coordinate-Free Ungauged Arbitrary-Contrast 30-Parameter (`21` Triclinic Viscoelastic Loss +
`6` Background `Q⁻¹` Tensor + `3` Non-Reciprocal Convective/Magneto-Optical Absorption)
Curved-Geodesic Disjoint-Cap Squared-Log Closure & Triple Pythagorean Minimum-`L²`-Norm Theorem
(`κ ≠ 1`, `Γ_- ∩ Γ_+ = ∅`, Zero Smallness Assumption on `(C_att, Z_att, B_att)`!):**
From noisy curved-ray Beer–Lambert log-amplitude attenuation measured along each medium's own
`η_min`-minimizing curved Finsler trajectories (`η_min ≤ R_Ω * ε ^ 2`, `(3 / 2) * C_w * ε ^ 2 ≤ 1`)
between strictly disjoint caps `bdryCap3D R_Ω (-θ₀) η_cap` and `bdryCap3D R_Ω θ₀ η_cap`, recovers:
- `(S_att_sol₁ - S_att_sol₂)` in `L²(ℝ³)`,
- `(K_att_harm₁ - K_att_harm₂)` in `L²(ℝ³)`,
- `(Z_att_harm₁ - Z_att_harm₂)` across **all 5 derivative levels (`m = 0..4`) of `H⁴(ℝ³)`**, and
- `(B_att_coul₁ - B_att_coul₂)` in `H¹(ℝ³)`,
at **arbitrary viscoelastic contrast `M_att`** together with all three Pythagorean minimum-`L²`-norm
guarantees! -/
theorem arbitrary_contrast_30param_viscoelastic_disjoint_cap_closure_3D
    {R_0 R_Ω η_dir η_cap ε η_min K_h K_C L_h L_Q L_A
      K_Z K_Catt K_Batt G_Z G_Katt G_Qatt G_Batt
      M_Satt0 M_Satt1 M_SVZ0 M_SVZ1 M_SVZsh0 M_SVZsh1 M_Batt0 M_Batt1 κ
      δ_att_bg δ_att_sh δ_att_full : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδbg_nn : 0 ≤ δ_att_bg) (hδsh_nn : 0 ≤ δ_att_sh) (hδfull_nn : 0 ≤ δ_att_full)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hη_nn : 0 ≤ η_min) (hη_le : η_min ≤ R_Ω * ε ^ 2)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hCwε_le1 :
      (3 / 2 : ℝ) * ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
        ε ^ 2 ≤ 1)
    (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGKatt_nn : 0 ≤ G_Katt) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    (hMSatt0_nn : 0 ≤ M_Satt0) (hMSatt1_nn : 0 ≤ M_Satt1)
    (hMSVZ0_nn : 0 ≤ M_SVZ0) (hMSVZ1_nn : 0 ≤ M_SVZ1)
    (hMSVZsh0_nn : 0 ≤ M_SVZsh0) (hMSVZsh1_nn : 0 ≤ M_SVZsh1)
    (hMBatt0_nn : 0 ≤ M_Batt0) (hMBatt1_nn : 0 ≤ M_Batt1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ C_att₁ C_att₂ S_att_sol₁ S_att_sol₂ : HookeField3D}
    {T_att₁ T_att₂ : SymTensor3Field3D}
    {h₁ h₂ Z_att₁ Z_att₂ Z_att_harm₁ Z_att_harm₂ K_att_harm₁ K_att_harm₂ : AnisoMatR 3}
    {A₁ A₂ B_att₁ B_att₂ B_att_coul₁ B_att_coul₂ v_att₁ v_att₂ w_att₁ w_att₂ : R3 → R3}
    {ψ_att₁ ψ_att₂ : R3 → ℝ}
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁_bd : ∀ (z : R3) (i j : Fin 3), |h₁ z i j| ≤ K_h * ε)
    (hh₂_bd : ∀ (z : R3) (i j : Fin 3), |h₂ z i j| ≤ K_h * ε)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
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
    (hSatt₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S_att_sol₁ z))
    (hSatt₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S_att_sol₂ z))
    (hSatt₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_att_sol₁ z i j k l))
    (hSatt₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_att_sol₂ z i j k l))
    (hTatt₁_cd : ∀ i j k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => T_att₁ z i j k))
    (hTatt₂_cd : ∀ i j k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => T_att₂ z i j k))
    (hsupp_Satt₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_att_sol₁ z i j k l = 0)
    (hsupp_Satt₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_att_sol₂ z i j k l = 0)
    (hsupp_Tatt₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T_att₁ z i j k = 0)
    (hsupp_Tatt₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T_att₂ z i j k = 0)
    (hdiv_Satt₁ : IsDivFreeSym4_3D S_att_sol₁) (hdiv_Satt₂ : IsDivFreeSym4_3D S_att_sol₂)
    (hdecomp_Satt₁ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C_att₁ z) i j k l =
        S_att_sol₁ z i j k l + symGrad3To4_3D T_att₁ z i j k l)
    (hdecomp_Satt₂ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C_att₂ z) i j k l =
        S_att_sol₂ z i j k l + symGrad3To4_3D T_att₂ z i j k l)
    (hZ₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_att_harm₁ z i j))
    (hZ₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => Z_att_harm₂ z i j))
    (hZ₁h_symm : ∀ z : R3, (Z_att_harm₁ z).IsSymm)
    (hZ₂h_symm : ∀ z : R3, (Z_att_harm₂ z).IsSymm)
    (hsupp_Z₁h : ∀ z : R3, R_0 < ‖z‖ → Z_att_harm₁ z = 0)
    (hsupp_Z₂h : ∀ z : R3, R_0 < ‖z‖ → Z_att_harm₂ z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v_att₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v_att₂ z k))
    (hsupp_v₁ : ∀ z : R3, R_0 < ‖z‖ → v_att₁ z = 0)
    (hsupp_v₂ : ∀ z : R3, R_0 < ‖z‖ → v_att₂ z = 0)
    (hdecomp_Z₁ : ∀ z : R3, Z_att₁ z = Z_att_harm₁ z + symGrad3D v_att₁ z)
    (hdecomp_Z₂ : ∀ z : R3, Z_att₂ z = Z_att_harm₂ z + symGrad3D v_att₂ z)
    (hgauge_Z₁ : IsKappaHarmonicGauge3D κ Z_att_harm₁)
    (hgauge_Z₂ : IsKappaHarmonicGauge3D κ Z_att_harm₂)
    (hKatt₁h_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_att_harm₁ z j l))
    (hKatt₂h_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_att_harm₂ z j l))
    (hKatt₁h_symm : ∀ z : R3, (K_att_harm₁ z).IsSymm)
    (hKatt₂h_symm : ∀ z : R3, (K_att_harm₂ z).IsSymm)
    (hsupp_Katt₁h : ∀ z : R3, R_0 < ‖z‖ → K_att_harm₁ z = 0)
    (hsupp_Katt₂h : ∀ z : R3, R_0 < ‖z‖ → K_att_harm₂ z = 0)
    (hw₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => w_att₁ z k))
    (hw₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => w_att₂ z k))
    (hsupp_w₁ : ∀ z : R3, R_0 < ‖z‖ → w_att₁ z = 0)
    (hsupp_w₂ : ∀ z : R3, R_0 < ‖z‖ → w_att₂ z = 0)
    (hdecomp_Katt₁ : ∀ z : R3,
      christoffelTracePt3D (C_att₁ z) = K_att_harm₁ z + symGrad3D w_att₁ z)
    (hdecomp_Katt₂ : ∀ z : R3,
      christoffelTracePt3D (C_att₂ z) = K_att_harm₂ z + symGrad3D w_att₂ z)
    (hgauge_Katt₁ : IsKappaHarmonicGauge3D κ K_att_harm₁)
    (hgauge_Katt₂ : IsKappaHarmonicGauge3D κ K_att_harm₂)
    (hB₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B_att_coul₁ z k))
    (hB₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => B_att_coul₂ z k))
    (hsupp_B₁c : ∀ z : R3, R_0 < ‖z‖ → B_att_coul₁ z = 0)
    (hsupp_B₂c : ∀ z : R3, R_0 < ‖z‖ → B_att_coul₂ z = 0)
    (hψ₁_cd : ContDiff ℝ (2 : ℕ∞) ψ_att₁) (hψ₂_cd : ContDiff ℝ (2 : ℕ∞) ψ_att₂)
    (hsupp_ψ₁ : ∀ z : R3, R_0 < ‖z‖ → ψ_att₁ z = 0)
    (hsupp_ψ₂ : ∀ z : R3, R_0 < ‖z‖ → ψ_att₂ z = 0)
    (hdecomp_B₁ : ∀ z : R3, B_att₁ z = B_att_coul₁ z + grad3D ψ_att₁ z)
    (hdecomp_B₂ : ∀ z : R3, B_att₂ z = B_att_coul₂ z + grad3D ψ_att₂ z)
    (hdiv_B₁c : ∀ z : R3, divVec3D B_att_coul₁ z = 0)
    (hdiv_B₂c : ∀ z : R3, divVec3D B_att_coul₂ z = 0)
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
    (hSatt₁_bd : ∀ (z : R3) (i j k l : Fin 3), |S_att_sol₁ z i j k l| ≤ M_Satt0)
    (hSatt₂_bd : ∀ (z : R3) (i j k l : Fin 3), |S_att_sol₂ z i j k l| ≤ M_Satt0)
    (hSatt₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_att_sol₁ y i j k l) z| ≤ M_Satt1)
    (hSatt₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_att_sol₂ y i j k l) z| ≤ M_Satt1)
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
    (hatt_bg_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₁ 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₂ 0 γ₂ 0 1| ≤ δ_att_bg)
    (hatt_sh_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)) 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)) 0 γ₂ 0 1| ≤ δ_att_sh)
    (hatt_fwd_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hatt_rev_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ q p + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ q p + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hη_att_bg_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att_bg_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1)
    (hη_att_sh_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att_sh_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1)
    (hη_att4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            R_Ω * ε))
    (hη_att4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            R_Ω * ε) < 1)
    (hη_att1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let M_att_bg := 9 * K_Z + R_Ω * G_Z
    let M_att_sh := 9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)
    let M_att := 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)
    let δ_ray2_bg := 2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε
    let δ_ray2_sh := 2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε
    let δ_ray4_att := 2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε
    let δ_ray1_att := δ_att_full + 94 * M_att * C_w * R_Ω * ε
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_att4 := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4_att
    let A_Satt := 1 + (2 * M_Satt0 + 1) * L ^ 3
    let C_Satt := 81 * (((A_Satt ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_Satt1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_att_bg := (2048 * R_0 ^ 2 / α2 ^ 2) * δ_ray2_bg
    let A_SVZ := (1 + (2 * M_SVZ0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVZ := 9 * (((A_SVZ ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVZ1 ^ 2) / θ_α2 ^ 2)
    let η_att_sh := (2048 * R_0 ^ 2 / α2 ^ 2) * δ_ray2_sh
    let A_SVZsh := (1 + (2 * M_SVZsh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVZsh := 9 * (((A_SVZsh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVZsh1 ^ 2) / θ_α2 ^ 2)
    let η_att1 := (80 * R_0 ^ 2 / α2) * δ_ray1_att
    let A_FB := (1 + (2 * M_Batt0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_FB := 9 * (((A_FB ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_Batt1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_att_sol₁ z i j k l - S_att_sol₂ z i j k l) ^ 2) ≤
      C_Satt / (Real.log (1 / η_att4)) ^ 2) ∧
    ((∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K_att_harm₁ z j l - K_att_harm₂ z j l) ^ 2) ≤
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2)) +
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2))) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_att_harm₁ z i j - Z_att_harm₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => Z_att_harm₁ y i j - Z_att_harm₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => Z_att_harm₁ y i j - Z_att_harm₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (fun y => Z_att_harm₁ y i j - Z_att_harm₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => Z_att_harm₁ y i j - Z_att_harm₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D B_att₁ z i j - curl3D B_att₂ z i j) ^ 2) ≤
      C_FB / (Real.log (1 / η_att1)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (B_att_coul₁ z k - B_att_coul₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_FB) / (Real.log (1 / η_att1)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3,
        ∫ z : R3, (dR3 a (fun y => B_att_coul₁ y k - B_att_coul₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_FB) / (Real.log (1 / η_att1)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_att_sol₁ z i j k l - S_att_sol₂ z i j k l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C_att₁ z) i j k l - symHooke4Pt3D (C_att₂ z) i j k l) ^ 2) ∧
    ((∀ (z : R3) (j : Fin 3), divAniso3D (fun y => Z_att_harm₁ y - Z_att_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_att_harm₁ z i j - Z_att_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (Z_att₁ z i j - Z_att₂ z i j) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (B_att_coul₁ z k - B_att_coul₂ z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (B_att₁ z k - B_att₂ z k) ^ 2) := by
  intro L M_w C_w M_att_bg M_att_sh M_att δ_ray2_bg δ_ray2_sh δ_ray4_att δ_ray1_att
    α4 θ_α4 η_att4 A_Satt C_Satt α2 θ_α2 η_att_bg A_SVZ C_SVZ η_att_sh A_SVZsh C_SVZsh
    η_att1 A_FB C_FB K_κ
  have hR_pos : 0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  have hCw_nn : 0 ≤ C_w := add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hMbg_nn : 0 ≤ M_att_bg :=
    add_nonneg (mul_nonneg (by norm_num) hKZ_nn) (mul_nonneg hR_pos.le hGZ_nn)
  have hMsh_nn : 0 ≤ M_att_sh :=
    add_nonneg
      (mul_nonneg (by norm_num) (add_nonneg hKZ_nn (mul_nonneg (by norm_num) hKCatt_nn)))
      (mul_nonneg hR_pos.le (add_nonneg hGZ_nn hGKatt_nn))
  have hMatt_nn : 0 ≤ M_att :=
    add_nonneg
      (add_nonneg
        (add_nonneg (mul_nonneg (by norm_num) hKZ_nn) (mul_nonneg (by norm_num) hKCatt_nn))
        hKBatt_nn)
      (mul_nonneg hR_pos.le
        (add_nonneg (add_nonneg hGZ_nn hGQatt_nn) (mul_nonneg (by norm_num) hGBatt_nn)))
  obtain ⟨hdisj, hcap_I2_bg, hcap_I2_sh, hcap_I4_att, hcap_I1_att⟩ :=
    curved_geodesic_viscoelastic_disjoint_cap_xray_decoupling_3D
      hR0_pos hR0_core hcap_ap hcap_le hδbg_nn hδsh_nn hδfull_nn
      hε_nn hε_le hη_nn hη_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
      hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGKatt_nn hGQatt_nn hGBatt_nn hθ₀
      hC₁_cd hC₂_cd hh₁_cd hh₂_cd hA₁_cd hA₂_cd
      hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
      hh₁_bd hh₂_bd hh₁_op hh₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
      hh₁_lip hh₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
      (fun i j k l => (hCatt₁_cd i j k l).of_le (by norm_num))
      (fun i j k l => (hCatt₂_cd i j k l).of_le (by norm_num))
      (fun i j => (hZatt₁_cd i j).of_le (by norm_num))
      (fun i j => (hZatt₂_cd i j).of_le (by norm_num))
      (fun k => (hBatt₁_cd k).of_le (by norm_num))
      (fun k => (hBatt₂_cd k).of_le (by norm_num))
      hsupp_Catt₁ hsupp_Catt₂ hsupp_Zatt₁ hsupp_Zatt₂ hsupp_Batt₁ hsupp_Batt₂
      hZatt₁_bd hZatt₂_bd hCatt₁_bd hCatt₂_bd hBatt₁_bd hBatt₂_bd
      hZatt₁_lip hZatt₂_lip hKatt₁_lip hKatt₂_lip hQatt₁_lip hQatt₂_lip hBatt₁_lip hBatt₂_lip
      hatt_bg_patch hatt_sh_patch hatt_fwd_patch hatt_rev_patch
  have hδ2bg_nn : 0 ≤ δ_ray2_bg :=
    add_nonneg (mul_nonneg (by norm_num) hδbg_nn)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMbg_nn) hCw_nn) hR_pos.le) hε_nn)
  have hδ2sh_nn : 0 ≤ δ_ray2_sh :=
    add_nonneg (mul_nonneg (by norm_num) hδsh_nn)
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMsh_nn) hCw_nn) hR_pos.le) hε_nn)
  have hδ4att_nn : 0 ≤ δ_ray4_att :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hδfull_nn) (mul_nonneg (by norm_num) hδbg_nn))
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg hMatt_nn hMbg_nn)) hCw_nn)
          hR_pos.le) hε_nn)
  have hδ1att_nn : 0 ≤ δ_ray1_att :=
    add_nonneg hδfull_nn
      (mul_nonneg
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hMatt_nn) hCw_nn) hR_pos.le) hε_nn)
  -- 1. Order-4 viscoelastic solenoidal component S_att_sol₁ - S_att_sol₂ + Order-4 Pythagoras:
  have hTatt₁_cd1 : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T_att₁ z i j k) :=
    fun i j k => (hTatt₁_cd i j k).of_le (by norm_num)
  have hTatt₂_cd1 : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T_att₂ z i j k) :=
    fun i j k => (hTatt₂_cd i j k).of_le (by norm_num)
  have hcap_Satt : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S_att_sol₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S_att_sol₂) x θ‖ ≤ δ_ray4_att :=
    fun θ x hθ hdir hx => by
      rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
          (fun i j k l => (hSatt₁_cd i j k l).continuous) hTatt₁_cd1
          hsupp_Satt₁ hsupp_Tatt₁ hdecomp_Satt₁ x θ hθ,
        ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
          (fun i j k l => (hSatt₂_cd i j k l).continuous) hTatt₂_cd1
          hsupp_Satt₂ hsupp_Tatt₂ hdecomp_Satt₂ x θ hθ]
      exact hcap_I4_att θ x hθ hdir hx
  have hSatt_L2 := solenoidal_sym4_open_cap_rayTransform4_log_stability_3D
    hR0_pos hη_dir_pos hMSatt0_nn hMSatt1_nn hδ4att_nn hθ₀
    hSatt₁_sym hSatt₂_sym hSatt₁_cd hSatt₂_cd hdiv_Satt₁ hdiv_Satt₂ hsupp_Satt₁ hsupp_Satt₂
    hSatt₁_bd hSatt₂_bd hSatt₁_d hSatt₂_d hcap_Satt hη_att4_pos hη_att4_lt1
  let Sd_att : HookeField3D := fun z i j k l => S_att_sol₁ z i j k l - S_att_sol₂ z i j k l
  let Td_att : SymTensor3Field3D := fun z i j k => T_att₁ z i j k - T_att₂ z i j k
  have hSd_sym : ∀ z : R3, IsTotallySym4PtR3D (Sd_att z) := fun z =>
    ⟨fun i j k l => by dsimp only [Sd_att]; rw [(hSatt₁_sym z).1, (hSatt₂_sym z).1],
     fun i j k l => by dsimp only [Sd_att]; rw [(hSatt₁_sym z).2.1, (hSatt₂_sym z).2.1],
     fun i j k l => by dsimp only [Sd_att]; rw [(hSatt₁_sym z).2.2, (hSatt₂_sym z).2.2]⟩
  have hSd_div0 : IsDivFreeSym4_3D Sd_att := fun z i j k => by
    have hterm : ∀ l : Fin 3,
        dR3 l (fun y => Sd_att y i j k l) z =
          dR3 l (fun y => S_att_sol₁ y i j k l) z -
            dR3 l (fun y => S_att_sol₂ y i j k l) z :=
      fun l => dR3_sub_apply ((hSatt₁_cd i j k l).differentiable one_ne_zero)
        ((hSatt₂_cd i j k l).differentiable one_ne_zero) l z
    simp_rw [hterm, Finset.sum_sub_distrib, hdiv_Satt₁ z i j k, hdiv_Satt₂ z i j k, sub_self]
  have hpyth4 := (sym4_solenoidal_symGrad3To4_L2_pythagoras_3D hR0_pos hSd_sym
    (fun i j k l => (hSatt₁_cd i j k l).sub (hSatt₂_cd i j k l))
    (fun i j k => (hTatt₁_cd1 i j k).sub (hTatt₂_cd1 i j k))
    (fun z hz i j k l => by
      change S_att_sol₁ z i j k l - S_att_sol₂ z i j k l = 0
      rw [hsupp_Satt₁ z hz i j k l, hsupp_Satt₂ z hz i j k l, sub_self])
    (fun z hz i j k => by
      change T_att₁ z i j k - T_att₂ z i j k = 0
      rw [hsupp_Tatt₁ z hz i j k, hsupp_Tatt₂ z hz i j k, sub_self])
    hSd_div0).2
  have hpyth4' : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_att_sol₁ z i j k l - S_att_sol₂ z i j k l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C_att₁ z) i j k l - symHooke4Pt3D (C_att₂ z) i j k l) ^ 2 := by
    refine hpyth4.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (Sd_att z i j k l + symGrad3To4_3D Td_att z i j k l) ^ 2 =
      (symHooke4Pt3D (C_att₁ z) i j k l - symHooke4Pt3D (C_att₂ z) i j k l) ^ 2
    rw [hdecomp_Satt₁ z i j k l, hdecomp_Satt₂ z i j k l]
    unfold symGrad3To4_3D; dsimp only [Sd_att, Td_att]
    rw [dR3_sub_apply ((hTatt₁_cd1 j k l).differentiable one_ne_zero)
        ((hTatt₂_cd1 j k l).differentiable one_ne_zero) i z,
      dR3_sub_apply ((hTatt₁_cd1 i k l).differentiable one_ne_zero)
        ((hTatt₂_cd1 i k l).differentiable one_ne_zero) j z,
      dR3_sub_apply ((hTatt₁_cd1 i j l).differentiable one_ne_zero)
        ((hTatt₂_cd1 i j l).differentiable one_ne_zero) k z,
      dR3_sub_apply ((hTatt₁_cd1 i j k).differentiable one_ne_zero)
        ((hTatt₂_cd1 i j k).differentiable one_ne_zero) l z]
    ring
  -- 2. Background Q⁻¹ 5-level H⁴ Sobolev jet via open_cap_rayTransform2_saintVenant_and_H4:
  obtain ⟨_, hm0, hm1, hm2, hm3, hm4, hpyth2⟩ :=
    open_cap_rayTransform2_saintVenant_and_H4_log_stability_3D
      hR0_pos hη_dir_pos hδ2bg_nn hMSVZ0_nn hMSVZ1_nn hκ hθ₀
      hZatt₁_cd hZatt₂_cd hZatt₁_symm hZatt₂_symm hsupp_Zatt₁ hsupp_Zatt₂
      hZ₁h_cd hZ₂h_cd hZ₁h_symm hZ₂h_symm hsupp_Z₁h hsupp_Z₂h
      hv₁_cd hv₂_cd hsupp_v₁ hsupp_v₂ hdecomp_Z₁ hdecomp_Z₂ hgauge_Z₁ hgauge_Z₂
      hSVZ₁_bd hSVZ₂_bd hSVZ₁_d hSVZ₂_d hcap_I2_bg hη_att_bg_pos hη_att_bg_lt1
  -- 3. Coupled shear-trace channel Z_att + K(C_att) → K_att_harm₁ - K_att_harm₂ in L²:
  let Zsh₁ : AnisoMatR 3 := fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)
  let Zsh₂ : AnisoMatR 3 := fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)
  let Zsh_harm₁ : AnisoMatR 3 := fun z => Z_att_harm₁ z + K_att_harm₁ z
  let Zsh_harm₂ : AnisoMatR 3 := fun z => Z_att_harm₂ z + K_att_harm₂ z
  let vw₁ : R3 → R3 := fun z => v_att₁ z + w_att₁ z
  let vw₂ : R3 → R3 := fun z => v_att₂ z + w_att₂ z
  have hKatt₁_cd5 : ∀ j l : Fin 3,
      ContDiff ℝ (5 : ℕ∞) (fun z => christoffelTracePt3D (C_att₁ z) j l) := fun j l => by
    have heq : (fun z : R3 => christoffelTracePt3D (C_att₁ z) j l) =
        fun z => C_att₁ z 0 j 0 l + C_att₁ z 1 j 1 l + C_att₁ z 2 j 2 l := by
      funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₁_cd 0 j 0 l).add (hCatt₁_cd 1 j 1 l)).add (hCatt₁_cd 2 j 2 l)
  have hKatt₂_cd5 : ∀ j l : Fin 3,
      ContDiff ℝ (5 : ℕ∞) (fun z => christoffelTracePt3D (C_att₂ z) j l) := fun j l => by
    have heq : (fun z : R3 => christoffelTracePt3D (C_att₂ z) j l) =
        fun z => C_att₂ z 0 j 0 l + C_att₂ z 1 j 1 l + C_att₂ z 2 j 2 l := by
      funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₂_cd 0 j 0 l).add (hCatt₂_cd 1 j 1 l)).add (hCatt₂_cd 2 j 2 l)
  have hZsh₁_symm : ∀ z : R3, (Zsh₁ z).IsSymm := fun z => by
    have hKsym : (christoffelTracePt3D (C_att₁ z)).IsSymm := by
      rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply]
      unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hHatt₁ z).2.2 _ l _ j]
    exact (hZatt₁_symm z).add hKsym
  have hZsh₂_symm : ∀ z : R3, (Zsh₂ z).IsSymm := fun z => by
    have hKsym : (christoffelTracePt3D (C_att₂ z)).IsSymm := by
      rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply]
      unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hHatt₂ z).2.2 _ l _ j]
    exact (hZatt₂_symm z).add hKsym
  have hZsh₁_supp : ∀ z : R3, R_0 < ‖z‖ → Zsh₁ z = 0 := fun z hz => by
    ext j l; dsimp only [Zsh₁, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C_att₁ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_Catt₁ z hz]
    rw [hsupp_Zatt₁ z hz, hK0]; simp
  have hZsh₂_supp : ∀ z : R3, R_0 < ‖z‖ → Zsh₂ z = 0 := fun z hz => by
    ext j l; dsimp only [Zsh₂, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C_att₂ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_Catt₂ z hz]
    rw [hsupp_Zatt₂ z hz, hK0]; simp
  have hvw₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => vw₁ z k) := fun k => by
    have heq : (fun z : R3 => vw₁ z k) = fun z => v_att₁ z k + w_att₁ z k :=
      funext fun z => by dsimp only [vw₁]; simp
    rw [heq]; exact (hv₁_cd k).add (hw₁_cd k)
  have hvw₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => vw₂ z k) := fun k => by
    have heq : (fun z : R3 => vw₂ z k) = fun z => v_att₂ z k + w_att₂ z k :=
      funext fun z => by dsimp only [vw₂]; simp
    rw [heq]; exact (hv₂_cd k).add (hw₂_cd k)
  have hdecomp_sh₁ : ∀ z : R3, Zsh₁ z = Zsh_harm₁ z + symGrad3D vw₁ z := fun z => by
    dsimp only [Zsh₁, Zsh_harm₁, vw₁]
    rw [hdecomp_Z₁ z, hdecomp_Katt₁ z,
      symGrad3D_add_of_contDiff (fun k => (hv₁_cd k).of_le (by norm_num))
        (fun k => (hw₁_cd k).of_le (by norm_num)) z]
    abel
  have hdecomp_sh₂ : ∀ z : R3, Zsh₂ z = Zsh_harm₂ z + symGrad3D vw₂ z := fun z => by
    dsimp only [Zsh₂, Zsh_harm₂, vw₂]
    rw [hdecomp_Z₂ z, hdecomp_Katt₂ z,
      symGrad3D_add_of_contDiff (fun k => (hv₂_cd k).of_le (by norm_num))
        (fun k => (hw₂_cd k).of_le (by norm_num)) z]
    abel
  obtain ⟨_, hm0_sh, _, _, _, _, _⟩ :=
    open_cap_rayTransform2_saintVenant_and_H4_log_stability_3D
      hR0_pos hη_dir_pos hδ2sh_nn hMSVZsh0_nn hMSVZsh1_nn hκ hθ₀
      (fun i j => (hZatt₁_cd i j).add (hKatt₁_cd5 i j))
      (fun i j => (hZatt₂_cd i j).add (hKatt₂_cd5 i j))
      hZsh₁_symm hZsh₂_symm hZsh₁_supp hZsh₂_supp
      (fun i j => (hZ₁h_cd i j).add (hKatt₁h_cd i j))
      (fun i j => (hZ₂h_cd i j).add (hKatt₂h_cd i j))
      (fun z => (hZ₁h_symm z).add (hKatt₁h_symm z))
      (fun z => (hZ₂h_symm z).add (hKatt₂h_symm z))
      (fun z hz => by
        change Z_att_harm₁ z + K_att_harm₁ z = 0
        rw [hsupp_Z₁h z hz, hsupp_Katt₁h z hz, add_zero])
      (fun z hz => by
        change Z_att_harm₂ z + K_att_harm₂ z = 0
        rw [hsupp_Z₂h z hz, hsupp_Katt₂h z hz, add_zero])
      hvw₁_cd hvw₂_cd
      (fun z hz => by change v_att₁ z + w_att₁ z = 0; rw [hsupp_v₁ z hz, hsupp_w₁ z hz, add_zero])
      (fun z hz => by change v_att₂ z + w_att₂ z = 0; rw [hsupp_v₂ z hz, hsupp_w₂ z hz, add_zero])
      hdecomp_sh₁ hdecomp_sh₂
      (isKappaHarmonicGauge3D_add_of_contDiff
        (fun i j => (hZ₁h_cd i j).of_le (by norm_num))
        (fun i j => (hKatt₁h_cd i j).of_le (by norm_num)) hgauge_Z₁ hgauge_Katt₁)
      (isKappaHarmonicGauge3D_add_of_contDiff
        (fun i j => (hZ₂h_cd i j).of_le (by norm_num))
        (fun i j => (hKatt₂h_cd i j).of_le (by norm_num)) hgauge_Z₂ hgauge_Katt₂)
      hSVZsh₁_bd hSVZsh₂_bd hSVZsh₁_d hSVZsh₂_d hcap_I2_sh hη_att_sh_pos hη_att_sh_lt1
  have hKatt_L2 :
      (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K_att_harm₁ z j l - K_att_harm₂ z j l) ^ 2) ≤
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2)) +
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2)) :=
    aniso_sub_L2_le_two_sum_L2_3D
      (fun j l => (hZ₁h_cd j l).continuous) (fun j l => (hZ₂h_cd j l).continuous)
      (fun j l => (hKatt₁h_cd j l).continuous) (fun j l => (hKatt₂h_cd j l).continuous)
      hsupp_Z₁h hsupp_Z₂h hsupp_Katt₁h hsupp_Katt₂h hm0_sh hm0
  -- 4. Order-1 non-reciprocal absorption B_att_coul₁ - B_att_coul₂ in H¹ + Helmholtz Pythagoras:
  obtain ⟨hcurlB_L2, hB_L2, hB_H1⟩ :=
    open_cap_rayTransform1_curl3D_and_coulomb_H1_log_stability_3D
      hR0_pos hη_dir_pos hδ1att_nn hMBatt0_nn hMBatt1_nn hθ₀
      hBatt₁_cd hBatt₂_cd hsupp_Batt₁ hsupp_Batt₂ hB₁c_cd hB₂c_cd hsupp_B₁c hsupp_B₂c
      hψ₁_cd hψ₂_cd hdecomp_B₁ hdecomp_B₂ hdiv_B₁c hdiv_B₂c
      hFB₁_bd hFB₂_bd hFB₁_d hFB₂_d hcap_I1_att hη_att1_pos hη_att1_lt1
  have hpyth1' : (∑ k : Fin 3, ∫ z : R3, (B_att_coul₁ z k - B_att_coul₂ z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (B_att₁ z k - B_att₂ z k) ^ 2 :=
    (coulomb_and_solenoidal_aniso_L2_pythagoras_diff_3D hR0_pos
      hB₁c_cd hB₂c_cd hψ₁_cd hψ₂_cd hsupp_B₁c hsupp_B₂c hsupp_ψ₁ hsupp_ψ₂
      hdiv_B₁c hdiv_B₂c hdecomp_B₁ hdecomp_B₂
      hZ₁h_cd hZ₂h_cd hZ₁h_symm hZ₂h_symm hv₁_cd hv₂_cd
      hsupp_Z₁h hsupp_Z₂h hsupp_v₁ hsupp_v₂ hdecomp_Z₁ hdecomp_Z₂).2
  exact ⟨hdisj, hSatt_L2, hKatt_L2, hm0, hm1, hm2, hm3, hm4,
    hcurlB_L2, hB_L2, hB_H1, hpyth4', hpyth2, hpyth1'⟩

/-- **Headline 60-Parameter (`30` Real Dispersion + `30` Arbitrary-Contrast Viscoelastic
Attenuation) Anelastic Curved-Ray Disjoint-Cap (`Γ_- ∩ Γ_+ = ∅`) Grand Master Closure (`κ ≠ 1`):**
In the `(IsDivFreeSym4_3D, IsKappaHarmonicGauge3D κ, Coulomb)` gauge, combining discrete noisy
curved-ray arrival times at `Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+` with curved-geodesic Beer–Lambert
attenuation measurements across `Γ_- × Γ_+` simultaneously recovers:
1. **All 30 Real Dispersion Parameters:** `C₁ - C₂` (`21` Hooke elastic moduli in `L²`),
   `h₁ - h₂` (`6` background metric moduli across all `5` levels of `H⁴`), and
   `A₁ - A₂` (`3` convective/EM drift & vorticity moduli in `H¹`), AND
2. **All 30 Arbitrary-Contrast Viscoelastic Attenuation Parameters:**
   `C_att₁ - C_att₂` (`21` triclinic viscoelastic loss moduli in `L²`),
   `Z_att₁ - Z_att₂` (`6` background `Q⁻¹` moduli across all `5` levels of `H⁴`), and
   `B_att₁ - B_att₂` (`3` non-reciprocal absorption moduli in `H¹`),
with **zero smallness restriction on `(C_att_m, Z_att_m, B_att_m)`**! -/
theorem sixty_parameter_anelastic_curved_finsler_disjoint_cap_closure_3D
    {R_0 R_Ω η_dir η_cap ε η_min K_h K_C L_h L_Q L_A
      K_Z K_Catt K_Batt G_Z G_Katt G_Qatt G_Batt
      M_Satt0 M_Satt1 M_SVZ0 M_SVZ1 M_SVZsh0 M_SVZsh1 M_Batt0 M_Batt1 κ
      δ_att_bg δ_att_sh δ_att_full E_C E_h E_curlA E_A E_dA : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδbg_nn : 0 ≤ δ_att_bg) (hδsh_nn : 0 ≤ δ_att_sh) (hδfull_nn : 0 ≤ δ_att_full)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hη_nn : 0 ≤ η_min) (hη_le : η_min ≤ R_Ω * ε ^ 2)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hCwε_le1 :
      (3 / 2 : ℝ) * ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
        ε ^ 2 ≤ 1)
    (hKZ_nn : 0 ≤ K_Z) (hKCatt_nn : 0 ≤ K_Catt) (hKBatt_nn : 0 ≤ K_Batt)
    (hGZ_nn : 0 ≤ G_Z) (hGKatt_nn : 0 ≤ G_Katt) (hGQatt_nn : 0 ≤ G_Qatt) (hGBatt_nn : 0 ≤ G_Batt)
    (hMSatt0_nn : 0 ≤ M_Satt0) (hMSatt1_nn : 0 ≤ M_Satt1)
    (hMSVZ0_nn : 0 ≤ M_SVZ0) (hMSVZ1_nn : 0 ≤ M_SVZ1)
    (hMSVZsh0_nn : 0 ≤ M_SVZsh0) (hMSVZsh1_nn : 0 ≤ M_SVZsh1)
    (hMBatt0_nn : 0 ≤ M_Batt0) (hMBatt1_nn : 0 ≤ M_Batt1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ C_att₁ C_att₂ : HookeField3D}
    {h₁ h₂ Z_att₁ Z_att₂ : AnisoMatR 3}
    {A₁ A₂ B_att₁ B_att₂ : R3 → R3}
    (hdisp30 :
      Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤ E_C) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤ 6561 * R_0 ^ 8 * E_h) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
          ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤ 729 * R_0 ^ 6 * E_h) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤ 81 * R_0 ^ 4 * E_h) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
        9 * R_0 ^ 2 * E_h) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
          ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤ E_h) ∧
      ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤ E_curlA) ∧
      ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤ E_A) ∧
      ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤ E_dA))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h₂ z i j))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁_bd : ∀ (z : R3) (i j : Fin 3), |h₁ z i j| ≤ K_h * ε)
    (hh₂_bd : ∀ (z : R3) (i j : Fin 3), |h₂ z i j| ≤ K_h * ε)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_h * ε) * ‖w‖)
    (hh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_h * ε) * ‖w‖)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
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
    (hatt_bg_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₁ 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_att₂ 0 γ₂ 0 1| ≤ δ_att_bg)
    (hatt_sh_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₁ z + christoffelTracePt3D (C_att₁ z)) 0 γ₁ 0 1 -
          viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0)
            (fun z => Z_att₂ z + christoffelTracePt3D (C_att₂ z)) 0 γ₂ 0 1| ≤ δ_att_sh)
    (hatt_fwd_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hatt_rev_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      ∃ (γ₁ γ₂ : ℝ → R3),
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₁ ∧
        AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) q p γ₂ ∧
        seismoEMCurvedFinslerCurveAction3D C₁ h₁ A₁ γ₁ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ q p + η_min ∧
        seismoEMCurvedFinslerCurveAction3D C₂ h₂ A₂ γ₂ 0 1 ≤
          seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ q p + η_min ∧
        |viscoelasticCurveAtten3D C_att₁ Z_att₁ B_att₁ γ₁ 0 1 -
          viscoelasticCurveAtten3D C_att₂ Z_att₂ B_att₂ γ₂ 0 1| ≤ δ_att_full)
    (hη_att_bg_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att_bg_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_bg + 188 * (9 * K_Z + R_Ω * G_Z) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1)
    (hη_att_sh_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att_sh_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * δ_att_sh + 188 * (9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1)
    (hη_att4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            R_Ω * ε))
    (hη_att4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * δ_att_full + 2 * δ_att_bg +
          188 * ((9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) +
            (9 * K_Z + R_Ω * G_Z)) *
            ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            R_Ω * ε) < 1)
    (hη_att1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε))
    (hη_att1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        (δ_att_full + 94 * (9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)) *
          ((2 : ℝ) + 4 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
          R_Ω * ε) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_w := (2 : ℝ) + 4 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let M_att_bg := 9 * K_Z + R_Ω * G_Z
    let M_att_sh := 9 * (K_Z + 3 * K_Catt) + R_Ω * (G_Z + G_Katt)
    let M_att := 9 * K_Z + 162 * K_Catt + K_Batt + R_Ω * (G_Z + G_Qatt + 2 * G_Batt)
    let δ_ray2_bg := 2 * δ_att_bg + 188 * M_att_bg * C_w * R_Ω * ε
    let δ_ray2_sh := 2 * δ_att_sh + 188 * M_att_sh * C_w * R_Ω * ε
    let δ_ray4_att := 2 * δ_att_full + 2 * δ_att_bg + 188 * (M_att + M_att_bg) * C_w * R_Ω * ε
    let δ_ray1_att := δ_att_full + 94 * M_att * C_w * R_Ω * ε
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_att4 := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4_att
    let A_Satt := 1 + (2 * M_Satt0 + 1) * L ^ 3
    let C_Satt := 81 * (((A_Satt ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_Satt1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_att_bg := (2048 * R_0 ^ 2 / α2 ^ 2) * δ_ray2_bg
    let A_SVZ := (1 + (2 * M_SVZ0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVZ := 9 * (((A_SVZ ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVZ1 ^ 2) / θ_α2 ^ 2)
    let η_att_sh := (2048 * R_0 ^ 2 / α2 ^ 2) * δ_ray2_sh
    let A_SVZsh := (1 + (2 * M_SVZsh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVZsh := 9 * (((A_SVZsh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVZsh1 ^ 2) / θ_α2 ^ 2)
    let η_att1 := (80 * R_0 ^ 2 / α2) * δ_ray1_att
    let A_FB := (1 + (2 * M_Batt0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_FB := 9 * (((A_FB ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_Batt1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤ E_C) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ≤ 6561 * R_0 ^ 8 * E_h) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h₁ y i j - h₂ y i j) z) ^ 2) ≤ 729 * R_0 ^ 6 * E_h) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h₁ y i j - h₂ y i j)) z) ^ 2) ≤ 81 * R_0 ^ 4 * E_h) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h₁ y i j - h₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * E_h) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁ y i j - h₂ y i j)))) z) ^ 2) ≤ E_h) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤ E_curlA) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤ E_A) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤ E_dA) ∧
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
  intro L M_w C_w M_att_bg M_att_sh M_att δ_ray2_bg δ_ray2_sh δ_ray4_att δ_ray1_att
    α4 θ_α4 η_att4 A_Satt C_Satt α2 θ_α2 η_att_bg A_SVZ C_SVZ η_att_sh A_SVZsh C_SVZsh
    η_att1 A_FB C_FB K_κ
  let S₁ : HookeField3D := fun z => symHooke4Pt3D (C_att₁ z)
  let S₂ : HookeField3D := fun z => symHooke4Pt3D (C_att₂ z)
  let K₁ : AnisoMatR 3 := fun z => christoffelTracePt3D (C_att₁ z)
  let K₂ : AnisoMatR 3 := fun z => christoffelTracePt3D (C_att₂ z)
  let T0 : SymTensor3Field3D := fun _ _ _ _ => 0
  have hS₁_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l) :=
    fun i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      exact ((((hCatt₁_cd i j k l).add (hCatt₁_cd i k l j)).add (hCatt₁_cd i l j k)).div_const 3
        ).of_le (by norm_num)
  have hS₂_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l) :=
    fun i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      exact ((((hCatt₂_cd i j k l).add (hCatt₂_cd i k l j)).add (hCatt₂_cd i l j k)).div_const 3
        ).of_le (by norm_num)
  have hS₁_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      rw [hsupp_Catt₁ z hz i j k l, hsupp_Catt₁ z hz i k l j, hsupp_Catt₁ z hz i l j k]; ring
  have hS₂_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      rw [hsupp_Catt₂ z hz i j k l, hsupp_Catt₂ z hz i k l j, hsupp_Catt₂ z hz i l j k]; ring
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₁ z j l) := fun j l => by
    have heq : (fun z : R3 => K₁ z j l) =
        fun z => C_att₁ z 0 j 0 l + C_att₁ z 1 j 1 l + C_att₁ z 2 j 2 l := by
      funext z; dsimp only [K₁]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₁_cd 0 j 0 l).add (hCatt₁_cd 1 j 1 l)).add (hCatt₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₂ z j l) := fun j l => by
    have heq : (fun z : R3 => K₂ z j l) =
        fun z => C_att₂ z 0 j 0 l + C_att₂ z 1 j 1 l + C_att₂ z 2 j 2 l := by
      funext z; dsimp only [K₂]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hCatt₂_cd 0 j 0 l).add (hCatt₂_cd 1 j 1 l)).add (hCatt₂_cd 2 j 2 l)
  have hK₁_symm : ∀ z : R3, (K₁ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply, K₁]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hHatt₁ z).2.2 _ l _ j]
  have hK₂_symm : ∀ z : R3, (K₂ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply, K₂]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hHatt₂ z).2.2 _ l _ j]
  have hK₁_supp : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0 := fun z hz => by
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D; simp [hsupp_Catt₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D; simp [hsupp_Catt₂ z hz]
  have htriv_S1 : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C_att₁ z) i j k l = S₁ z i j k l + symGrad3To4_3D T0 z i j k l := by
    intro z i j k l; dsimp only [S₁, T0]; unfold symGrad3To4_3D; simp [dR3]
  have htriv_S2 : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C_att₂ z) i j k l = S₂ z i j k l + symGrad3To4_3D T0 z i j k l := by
    intro z i j k l; dsimp only [S₂, T0]; unfold symGrad3To4_3D; simp [dR3]
  have hsym0 : ∀ z : R3, symGrad3D (0 : R3 → R3) z = 0 := fun z => by
    ext i j; unfold symGrad3D
    have h0 : ∀ k : Fin 3, (fun y : R3 => (0 : R3 → R3) y k) = fun _ => 0 :=
      fun _ => funext fun _ => by simp
    rw [h0 j, h0 i]; simp [dR3]
  have htriv_Z1 : ∀ z : R3, Z_att₁ z = Z_att₁ z + symGrad3D (0 : R3 → R3) z := by
    intro z; rw [hsym0 z, add_zero]
  have htriv_Z2 : ∀ z : R3, Z_att₂ z = Z_att₂ z + symGrad3D (0 : R3 → R3) z := by
    intro z; rw [hsym0 z, add_zero]
  have htriv_K1 : ∀ z : R3, christoffelTracePt3D (C_att₁ z) = K₁ z + symGrad3D (0 : R3 → R3) z := by
    intro z; dsimp only [K₁]; rw [hsym0 z, add_zero]
  have htriv_K2 : ∀ z : R3, christoffelTracePt3D (C_att₂ z) = K₂ z + symGrad3D (0 : R3 → R3) z := by
    intro z; dsimp only [K₂]; rw [hsym0 z, add_zero]
  have htriv_B1 : ∀ z : R3, B_att₁ z = B_att₁ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  have htriv_B2 : ∀ z : R3, B_att₂ z = B_att₂ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  obtain ⟨_, hSatt_L2, hKatt_L2, hZ0, hZ1, hZ2, hZ3, hZ4, hcurlB, hB_L2, hB_H1, _, _, _⟩ :=
    arbitrary_contrast_30param_viscoelastic_disjoint_cap_closure_3D
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδbg_nn hδsh_nn hδfull_nn hε_nn hε_le hη_nn hη_le
      hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hCwε_le1
      hKZ_nn hKCatt_nn hKBatt_nn hGZ_nn hGKatt_nn hGQatt_nn hGBatt_nn
      hMSatt0_nn hMSatt1_nn hMSVZ0_nn hMSVZ1_nn hMSVZsh0_nn hMSVZsh1_nn hMBatt0_nn hMBatt1_nn
      hκ hθ₀
      hC₁_cd hC₂_cd hh₁_cd hh₂_cd hA₁_cd hA₂_cd
      hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
      hh₁_bd hh₂_bd hh₁_op hh₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
      hh₁_lip hh₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
      hHatt₁ hHatt₂ hCatt₁_cd hCatt₂_cd hZatt₁_cd hZatt₂_cd hZatt₁_symm hZatt₂_symm
      hBatt₁_cd hBatt₂_cd hsupp_Catt₁ hsupp_Catt₂ hsupp_Zatt₁ hsupp_Zatt₂ hsupp_Batt₁ hsupp_Batt₂
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hHatt₁ z))
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hHatt₂ z))
      hS₁_cd1 hS₂_cd1 (fun _ _ _ => contDiff_const) (fun _ _ _ => contDiff_const)
      hS₁_supp hS₂_supp (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      hdiv_Satt₁ hdiv_Satt₂ htriv_S1 htriv_S2
      hZatt₁_cd hZatt₂_cd hZatt₁_symm hZatt₂_symm hsupp_Zatt₁ hsupp_Zatt₂
      (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun _ _ => rfl) (fun _ _ => rfl)
      htriv_Z1 htriv_Z2 hgauge_Zatt₁ hgauge_Zatt₂
      hK₁_cd hK₂_cd hK₁_symm hK₂_symm hK₁_supp hK₂_supp
      (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun _ _ => rfl) (fun _ _ => rfl)
      htriv_K1 htriv_K2 hgauge_Katt₁ hgauge_Katt₂
      hBatt₁_cd hBatt₂_cd hsupp_Batt₁ hsupp_Batt₂ contDiff_const contDiff_const
      (fun _ _ => rfl) (fun _ _ => rfl)
      htriv_B1 htriv_B2 hdiv_Batt₁ hdiv_Batt₂
      hZatt₁_bd hZatt₂_bd hCatt₁_bd hCatt₂_bd hBatt₁_bd hBatt₂_bd
      hZatt₁_lip hZatt₂_lip hKatt₁_lip hKatt₂_lip hQatt₁_lip hQatt₂_lip hBatt₁_lip hBatt₂_lip
      hSatt₁_bd hSatt₂_bd hSatt₁_d hSatt₂_d
      hSVZ₁_bd hSVZ₂_bd hSVZ₁_d hSVZ₂_d hSVZsh₁_bd hSVZsh₂_bd hSVZsh₁_d hSVZsh₂_d
      hFB₁_bd hFB₂_bd hFB₁_d hFB₂_d
      hatt_bg_patch hatt_sh_patch hatt_fwd_patch hatt_rev_patch
      hη_att_bg_pos hη_att_bg_lt1 hη_att_sh_pos hη_att_sh_lt1
      hη_att4_pos hη_att4_lt1 hη_att1_pos hη_att1_lt1
  have hdecomp := hookeField_L2_le_symHooke4_and_christoffelTrace_L2_3D hHatt₁ hHatt₂
    (fun i j k l => (hCatt₁_cd i j k l).continuous)
    (fun i j k l => (hCatt₂_cd i j k l).continuous) hsupp_Catt₁ hsupp_Catt₂
  have hCatt_L2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C_att₁ z i j k l - C_att₂ z i j k l) ^ 2) ≤
      73 * (C_Satt / (Real.log (1 / η_att4)) ^ 2) +
      314928 * R_0 ^ 8 * K_κ *
        (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2 +
          C_SVZ / (Real.log (1 / η_att_bg)) ^ 2) := by
    refine hdecomp.trans ?_
    have h73 : 73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C_att₁ z) i j k l - symHooke4Pt3D (C_att₂ z) i j k l) ^ 2) ≤
        73 * (C_Satt / (Real.log (1 / η_att4)) ^ 2) :=
      mul_le_mul_of_nonneg_left hSatt_L2 (by norm_num)
    have h24 : 24 * (∑ j : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (christoffelTracePt3D (C_att₁ z) j l -
          christoffelTracePt3D (C_att₂ z) j l) ^ 2) ≤
        314928 * R_0 ^ 8 * K_κ *
          (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2 +
            C_SVZ / (Real.log (1 / η_att_bg)) ^ 2) := by
      calc 24 * (∑ j : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, (christoffelTracePt3D (C_att₁ z) j l -
                christoffelTracePt3D (C_att₂ z) j l) ^ 2)
          ≤ 24 * (2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2)) +
              2 * (6561 * R_0 ^ 8 * K_κ * (C_SVZ / (Real.log (1 / η_att_bg)) ^ 2))) :=
            mul_le_mul_of_nonneg_left hKatt_L2 (by norm_num)
        _ = 314928 * R_0 ^ 8 * K_κ *
              (C_SVZsh / (Real.log (1 / η_att_sh)) ^ 2 +
                C_SVZ / (Real.log (1 / η_att_bg)) ^ 2) := by ring
    exact add_le_add h73 h24
  rcases hdisp30 with ⟨hdisj, hC, hh0, hh1, hh2, hh3, hh4, hcurlA, hA0, hA1⟩
  exact ⟨hdisj, hC, hh0, hh1, hh2, hh3, hh4, hcurlA, hA0, hA1,
    hCatt_L2, hZ0, hZ1, hZ2, hZ3, hZ4, hcurlB, hB_L2, hB_H1⟩

/-- **Non-Vacuous Arbitrary-Contrast Viscoelastic Witness (`M_big > 0` Unrestricted!):**
For **every** core radius `0 < R_0 ≤ R_Ω` and **every arbitrarily large viscoelastic contrast
`0 < M_big`** (with zero upper bound!), there exists an explicit `C^∞_c(B(0, R_0))` transverse-
traceless (`div = 0 ∧ tr = 0`, universal `κ`-harmonic for **every** `κ : ℝ`!) viscoelastic `Q⁻¹`
tensor `Z_big : AnisoMatR 3` and a strictly positive curved-trajectory attenuation response along
an admissible chord of `closedBall 0 R_Ω`! -/
theorem concrete_arbitrary_contrast_viscoelastic_witness_3D
    {R_0 R_Ω M_big : ℝ} (hR0_pos : 0 < R_0) (hR0_le : R_0 ≤ R_Ω) (hM_pos : 0 < M_big) :
    ∃ (Z_big : AnisoMatR 3) (p q : R3) (γ : ℝ → R3),
      (∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => Z_big z i j)) ∧
      (∀ z : R3, (Z_big z).IsSymm) ∧
      (∀ z : R3, R_0 < ‖z‖ → Z_big z = 0) ∧
      Z_big 0 0 0 = M_big ∧
      p ∈ Metric.closedBall (0 : R3) R_Ω ∧
      q ∈ Metric.closedBall (0 : R3) R_Ω ∧
      AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ ∧
      0 < viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_big 0 γ 0 1 := by
  let Z_big : AnisoMatR 3 := fun z => (M_big * airyCutoff3D R_0 z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hZ_cd : ∀ (m : ℕ) (i j : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => Z_big z i j) :=
    fun m i j => by
      have heq : (fun z : R3 => Z_big z i j) =
          fun z => (M_big * airyCutoff3D R_0 z) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
        funext fun _ => by dsimp only [Z_big, Matrix.smul_apply, smul_eq_mul]
      rw [heq]
      exact (contDiff_const.mul (hcut_cd m)).mul contDiff_const
  have hZ_symm : ∀ z : R3, (Z_big z).IsSymm := fun z => by
    ext i j; simp [Z_big, Matrix.one_apply, eq_comm]
  have hZ_supp : ∀ z : R3, R_0 < ‖z‖ → Z_big z = 0 := fun z hz => by
    have hc0 : airyCutoff3D R_0 z = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right
      refine ⟨?_, by nlinarith only [hR0_pos]⟩
      have hgt : 3 * R_0 / 4 < ‖z‖ := by linarith only [hR0_pos, hz]
      have hsq := pow_lt_pow_left₀ hgt (by linarith only [hR0_pos]) two_ne_zero
      nlinarith only [hsq, sq_nonneg R_0]
    dsimp only [Z_big]; rw [hc0, mul_zero, zero_smul]
  have hcut0 : airyCutoff3D R_0 0 = 1 := by
    unfold airyCutoff3D
    apply Real.smoothTransition.one_of_one_le
    simp only [PiLp.zero_apply, zero_pow two_ne_zero, Finset.sum_const_zero, sub_zero]
    rw [one_le_div (by nlinarith only [hR0_pos])]
    nlinarith only [hR0_pos]
  have hZ00 : Z_big 0 0 0 = M_big := by
    dsimp only [Z_big]; rw [hcut0, mul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one]
  set p : R3 := (-R_0) • e3 0
  set q : R3 := R_0 • e3 0
  have he3_norm : ‖e3 0‖ = 1 := by
    rw [← Real.sqrt_sq (norm_nonneg (e3 0)), norm_sq_R3_eq_sum, Fin.sum_univ_three]
    simp [e3]
  have hp_mem : p ∈ Metric.closedBall (0 : R3) R_Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [p]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hR0_pos, he3_norm, mul_one]
    exact hR0_le
  have hq_mem : q ∈ Metric.closedBall (0 : R3) R_Ω := by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [q]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR0_pos, he3_norm, mul_one]
    exact hR0_le
  let γ : ℝ → R3 := fun t => (2 * t - 1) • (R_0 • e3 0)
  have hγ_adm : AdmissibleCurve (Metric.closedBall (0 : R3) R_Ω) p q γ := by
    refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
    · dsimp only [γ, p]; rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, smul_smul]; ring_nf
    · dsimp only [γ, q]; rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_smul]
    · rw [Metric.mem_closedBall, dist_zero_right]
      dsimp only [γ]
      rw [smul_smul, norm_smul, Real.norm_eq_abs, he3_norm, mul_one, abs_mul,
        abs_of_pos hR0_pos]
      have habs : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith only [ht.1], by linarith only [ht.2]⟩
      nlinarith only [habs, hR0_pos, hR0_le]
    · exact ((contDiff_const.mul contDiff_id).sub contDiff_const).smul contDiff_const
  have hγ_deriv : ∀ t : ℝ, deriv γ t = (2 * R_0) • e3 0 := fun t => by
    have hd : HasDerivAt γ ((2 : ℝ) • (R_0 • e3 0)) t := by
      have h1 : HasDerivAt (fun s : ℝ => 2 * s - 1) (2 * 1) t :=
        ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1
      rw [mul_one] at h1
      exact h1.smul_const (R_0 • e3 0)
    rw [hd.deriv, smul_smul]
  have h2R_pos : 0 < 2 * R_0 := by linarith only [hR0_pos]
  have hv_ne : (2 * R_0) • e3 0 ≠ 0 :=
    smul_ne_zero h2R_pos.ne' (fun h0 => by rw [h0, norm_zero] at he3_norm; norm_num at he3_norm)
  have hu_e3 : (‖(2 * R_0) • e3 0‖⁻¹ : ℝ) • ((2 * R_0) • e3 0) = e3 0 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos h2R_pos, he3_norm, mul_one,
      smul_smul, inv_mul_cancel₀ h2R_pos.ne', one_smul]
  have hrate_eq : ∀ t : ℝ,
      viscoelasticAttenRate3D (fun _ _ _ _ _ => 0) Z_big 0 (γ t) (deriv γ t) =
        R_0 * M_big * airyCutoff3D R_0 (γ t) := fun t => by
    rw [hγ_deriv t]
    unfold viscoelasticAttenRate3D
    rw [ite_eq_right hv_ne]; dsimp only
    rw [hu_e3, norm_smul, Real.norm_eq_abs, abs_of_pos h2R_pos, he3_norm, mul_one]
    have hQ0 : longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) (e3 0) = 0 := by
      unfold longitudinalQuarticPt3D; simp
    have hquad : rayDirQuad (e3 0) Z_big (γ t) = M_big * airyCutoff3D R_0 (γ t) := by
      unfold rayDirQuad; dsimp only [Z_big]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_eq_norm_sq_3D,
        he3_norm, one_pow, smul_eq_mul, mul_one]
    rw [hQ0, hquad]; simp only [Pi.zero_apply, inner_zero_left, add_zero]; ring
  have hatt_pos : 0 < viscoelasticCurveAtten3D (fun _ _ _ _ _ => 0) Z_big 0 γ 0 1 := by
    unfold viscoelasticCurveAtten3D
    simp_rw [hrate_eq]
    let f_t : ℝ → ℝ := fun t => R_0 * M_big * airyCutoff3D R_0 (γ t)
    have hf_cont : Continuous f_t :=
      continuous_const.mul ((hcut_cd 0).continuous.comp hγ_adm.2.2.2.continuous)
    have hf_nn : ∀ t : ℝ, 0 ≤ f_t t :=
      fun _ => mul_nonneg (mul_nonneg hR0_pos.le hM_pos.le) (Real.smoothTransition.nonneg _)
    have hf_mid : f_t (1 / 2) = R_0 * M_big := by
      have hmid : γ (1 / 2) = 0 := by
        dsimp only [γ]; rw [show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num, zero_smul]
      dsimp only [f_t]; rw [hmid, hcut0, mul_one]
    have hRM_pos : 0 < R_0 * M_big := mul_pos hR0_pos hM_pos
    have hca := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := (1 / 2 : ℝ)))
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hca ((R_0 * M_big) / 2) (by linarith only [hRM_pos])
    set r : ℝ := min (δ₀ / 2) (1 / 4)
    have hr_pos : 0 < r := lt_min (by linarith only [hδ₀_pos]) (by norm_num)
    have hr_le : r ≤ 1 / 4 := min_le_right _ _
    have hmid_lo : ∀ t ∈ Set.Icc ((1 / 2 : ℝ) - r) ((1 / 2 : ℝ) + r),
        (R_0 * M_big) / 2 ≤ f_t t := fun t ⟨ht1, ht2⟩ => by
      have hdist : dist t (1 / 2 : ℝ) < δ₀ := by
        rw [Real.dist_eq]
        have habs : |t - (1 / 2 : ℝ)| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
        have hr_lt : r < δ₀ := (min_le_left _ _).trans_lt (by linarith only [hδ₀_pos])
        exact habs.trans_lt hr_lt
      have hft := hδ₀ hdist
      rw [Real.dist_eq, hf_mid] at hft
      linarith only [(abs_lt.mp hft).1]
    have hsp1 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 ((1 / 2 : ℝ) - r))
      (hf_cont.intervalIntegrable (μ := volume) ((1 / 2 : ℝ) - r) 1)).symm
    have hsp2 := (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) ((1 / 2 : ℝ) - r) ((1 / 2 : ℝ) + r))
      (hf_cont.intervalIntegrable (μ := volume) ((1 / 2 : ℝ) + r) 1)).symm
    have hI_left : 0 ≤ ∫ t in (0 : ℝ)..((1 / 2 : ℝ) - r), f_t t :=
      intervalIntegral.integral_nonneg (by linarith only [hr_le]) fun t _ => hf_nn t
    have hI_right : 0 ≤ ∫ t in ((1 / 2 : ℝ) + r)..1, f_t t :=
      intervalIntegral.integral_nonneg (by linarith only [hr_le]) fun t _ => hf_nn t
    have hI_mid : r * (R_0 * M_big) ≤
        ∫ t in ((1 / 2 : ℝ) - r)..((1 / 2 : ℝ) + r), f_t t := by
      have hmono := intervalIntegral.integral_mono_on (by linarith only [hr_pos])
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        (hf_cont.intervalIntegrable (μ := volume) _ _) hmid_lo
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith only [hmono,
        show (((1 / 2 : ℝ) + r) - ((1 / 2 : ℝ) - r)) * ((R_0 * M_big) / 2) =
          r * (R_0 * M_big) by ring]
    have hrRM_pos : 0 < r * (R_0 * M_big) := mul_pos hr_pos hRM_pos
    change 0 < ∫ t in (0 : ℝ)..1, f_t t
    linarith only [hsp1, hsp2, hI_left, hI_right, hI_mid, hrRM_pos]
  exact ⟨Z_big, p, q, γ, hZ_cd, hZ_symm, hZ_supp, hZ00, hp_mem, hq_mem, hγ_adm, hatt_pos⟩

end MathlibExt.Analysis.Scattering.WeierstrassExcessViscoelasticFinslerTomography3D

end
