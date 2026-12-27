/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.UngaugedDiscreteArrayTriclinicHookeClosure3D

/-!
# True Variational Curved-Ray 4th-Order qP Finsler Geodesic Boundary Rigidity, `C¹` Hermite-Cubic
  Finsler Triangle Inequality & 21-Moduli 3D Triclinic Elastic Closure (Rung 18)

This module establishes **Rung 18** of the `BDRY-RIGIDITY-3D-PARTIAL` flagship stack, upgrading our
21-moduli 3D triclinic Hooke elastic recovery (Rungs 15–17) from straight-chord travel times
(`qPStraightTravelTime3D`) to the **true nonlinear variational curved-ray 4th-order qP Finsler
boundary travel-time distance `qPFinslerDist3D`** (`sInf` over **all** globally `C¹` curved
trajectories `AdmissibleCurve Ω p q γ` inside `Ω = closedBall 0 R_Ω`), removing the straight-ray
assumption from 3D anisotropic elastic qP travel-time tomography:

1. **True 1-Homogeneous 4th-Order qP Finsler Speed `qPFinslerSpeed3D`, Curved-Ray Geodesic Distance
   `qPFinslerDist3D` & Exact 6-Parameter Skew-Hooke Variational Invariance (`Section 1`):**
   - `qPFinslerSpeed3D C y v := ‖v‖ * √(1 + Q_C(y, ‖v‖⁻¹ • v))` (branch-free 1-homogeneous Finsler
     Lagrangian on `ℝ³ × ℝ³`, continuous even across zero-velocity points `deriv γ t₀ = 0`),
     `qPFinslerCurveAction3D`, and `qPFinslerDist3D Ω C p q` (`sInf` over all `C¹`
     `AdmissibleCurve Ω p q γ`).
   - `qPFinslerDist3D_skewHooke4_invariance`: adding **any** 6-parameter non-Cauchy skew-Hooke field
     `z ↦ skewHooke4Pt3D (H z)` leaves the **entire curved-ray Finsler action on every curve `γ` AND
     the variational geodesic distance `qPFinslerDist3D Ω`** identically invariant!
   - `qPFinslerDist3D_triangle` & `abs_qPFinslerDist3D_sub_le_endpoints`: proves positive
     1-homogeneity, exact `C¹` Hermite-cubic curve-gluing additivity, the **exact curved-ray qP
     Finsler triangle inequality**, and **scale-free `√(1 + ε)` two-endpoint Lipschitz continuity**
     `|qPFinslerDist3D Ω C p q - qPFinslerDist3D Ω C p' q'| ≤ √(1 + ε) * (‖p - p'‖ + ‖q - q'‖)`
     (requiring **only `C⁰` continuity** of `C`, with zero derivative bound `L_Q`!).

2. **First-Principles Legendre-Free Angular Curvature Damping Sub-Eikonal Calibration & Two-Sided
   `O(R_Ω ε²)` Curved-Ray `qPFinslerDist3D` → `rayTransform4` (`I₄`) Theorem (`Section 2`):**
   - `qp_finsler_angular_damping_subEikonal_unit_3D` & `qp_finsler_rayPrimitive_subEikonal_on_ball`:
     proves via `‖v - θ‖² = 2 (1 - ⟪θ, v⟫)` angular curvature damping against `abs_quartic_unit_dir`
     (`324 M_C` / `324 ε`) that for **every** `y ∈ closedBall 0 R_Ω` and **every** `v ∈ ℝ³`:
     `fderiv ℝ u_θ y v ≤ (1 + (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q)²) * ε²) * qPFinslerSpeed3D C y v`
     with **zero smallness constraint** on `(162 * K_C + R_Ω * L_Q) * ε`!
   - `qPFinslerDist3D_near_isotropic_quadratic_calibration_3D` &
     `disjoint_patch_qPFinslerDist3D_to_rayTransform4_cap_3D`: integrates over **all** curved `C¹`
     trajectories (`le_csInf`) and straight chords (`csInf_le`) to calibrate curved-ray
     `qPFinslerDist3D` on `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) directly into open-cap `rayTransform4`!

3. **True Curved-Ray Variational 21-Moduli 3D Triclinic Hooke Finite Sensor-Array Squared-Log
   Stability, Exact Uniqueness & Curved-Ray Finite-Sensor `δ = 0` Aliasing Witness (`Section 3`):**
   - `curved_ray_finsler_discrete_array_21moduli_hooke_log_stability_3D` &
     `curved_ray_finsler_disjoint_patch_21moduli_hooke_exact_uniqueness_3D`: recovers **all 81 (`21`
     independent) triclinic Hooke moduli** from **true curved-ray variational Finsler arrival times
     `qPFinslerDist3D`** + `riemDist (I + K(C))` across disjoint patches / finite transceiver
     arrays!
   - `curved_ray_qPFinsler_finite_sensor_exact_invisibility_3D`: for **every** fixed finite
     transceiver set `S : Finset (R3 × R3)`, constructs a non-zero isotropic Hooke perturbation
     `C_alias ≠ 0` whose **exact curved-ray variational Finsler distance `qPFinslerDist3D Ω C_alias`
     equals flat Euclidean distance `‖e.2 - e.1‖` (`δ = 0`)** at every `e ∈ S`!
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

namespace MathlibExt.Analysis.Scattering.VariationalQuasiPFinslerBoundaryRigidity3D

/-! ## Section 1: True 1-Homogeneous 4th-Order qP Finsler Speed `qPFinslerSpeed3D`, Curved-Ray
    Geodesic Distance `qPFinslerDist3D` & Exact `C¹` Hermite-Cubic Triangle Inequality -/

/-- Branch-free 1-homogeneous 4th-order near-isotropic qP Finsler Lagrangian on `ℝ³ × ℝ³`:
`F_qP(C; y, v) = ‖v‖ * √(1 + Q_C(y, ‖v‖⁻¹ • v))` (vanishing automatically at `v = 0`). -/
noncomputable def qPFinslerSpeed3D (C : HookeField3D) (y v : R3) : ℝ :=
  ‖v‖ * Real.sqrt (1 + longitudinalQuarticPt3D (C y) ((‖v‖⁻¹ : ℝ) • v))

/-- Curved-ray qP Finsler travel-time action `∫_a^b qPFinslerSpeed3D C (γ t) (deriv γ t) dt`. -/
noncomputable def qPFinslerCurveAction3D (C : HookeField3D) (γ : ℝ → R3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, qPFinslerSpeed3D C (γ t) (deriv γ t)

/-- **True Nonlinear Variational Curved-Ray 4th-Order qP Finsler Boundary Distance:**
Infimum of `qPFinslerCurveAction3D C γ 0 1` over **all** globally `C¹` curved trajectories
`AdmissibleCurve Ω p q γ` contained in `Ω` joining `p` to `q`. -/
noncomputable def qPFinslerDist3D (Ω : Set R3) (C : HookeField3D) (p q : R3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = qPFinslerCurveAction3D C γ 0 1}

lemma qPFinslerSpeed3D_zero (C : HookeField3D) (y : R3) :
    qPFinslerSpeed3D C y 0 = 0 := by
  unfold qPFinslerSpeed3D; simp

lemma qPFinslerSpeed3D_nonneg (C : HookeField3D) (y v : R3) :
    0 ≤ qPFinslerSpeed3D C y v :=
  mul_nonneg (norm_nonneg v) (Real.sqrt_nonneg _)

/-- Positive 1-homogeneity of `qPFinslerSpeed3D`:
`qPFinslerSpeed3D C y (c • v) = c * qPFinslerSpeed3D C y v` for every `0 ≤ c`. -/
lemma qPFinslerSpeed3D_smul_nonneg (C : HookeField3D) (y v : R3) {c : ℝ} (hc : 0 ≤ c) :
    qPFinslerSpeed3D C y (c • v) = c * qPFinslerSpeed3D C y v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [qPFinslerSpeed3D_zero]
  · by_cases hv : v = 0
    · subst hv; simp [qPFinslerSpeed3D_zero]
    · unfold qPFinslerSpeed3D
      have hdir : (‖c • v‖⁻¹ : ℝ) • (c • v) = (‖v‖⁻¹ : ℝ) • v := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_inv, smul_smul]
        congr 1; field_simp [hc_pos.ne']
      rw [hdir, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_assoc]

/-- Near-isotropic metric comparability of `qPFinslerSpeed3D`:
whenever `|Q_C(y, θ)| ≤ ε ≤ 1 / 4` on `‖θ‖ = 1`, every `(y, v) ∈ ℝ³ × ℝ³` satisfies
`(3 / 4) ‖v‖ ≤ qPFinslerSpeed3D C y v ≤ √(1 + ε) ‖v‖`! -/
lemma qPFinslerSpeed3D_comparability {ε : ℝ} (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (y v : R3) :
    (3 / 4 : ℝ) * ‖v‖ ≤ qPFinslerSpeed3D C y v ∧
    qPFinslerSpeed3D C y v ≤ Real.sqrt (1 + ε) * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [qPFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := (‖v‖⁻¹ : ℝ) • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
        inv_mul_cancel₀ hv_pos.ne']
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hQ_bd y u hu)
    have hrt_lo : (3 / 4 : ℝ) ≤ Real.sqrt (1 + longitudinalQuarticPt3D (C y) u) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrt_hi : Real.sqrt (1 + longitudinalQuarticPt3D (C y) u) ≤ Real.sqrt (1 + ε) :=
      Real.sqrt_le_sqrt (by linarith)
    unfold qPFinslerSpeed3D
    refine ⟨?_, ?_⟩
    · rw [mul_comm (3 / 4 : ℝ) ‖v‖]
      exact mul_le_mul_of_nonneg_left hrt_lo hv_pos.le
    · rw [mul_comm (Real.sqrt (1 + ε)) ‖v‖]
      exact mul_le_mul_of_nonneg_left hrt_hi hv_pos.le

/-- Continuity of `t ↦ qPFinslerSpeed3D C (γ t) (deriv γ t)` along any `C¹` curve `γ` (including
across stationary points `deriv γ t₀ = 0` via squeeze against `√(1 + ε) ‖deriv γ t‖`). -/
lemma continuous_qPFinslerSpeed3D_along_curve {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => qPFinslerSpeed3D C (γ t) (deriv γ t)) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hγ_cont : Continuous γ := hγ.continuous
  by_cases hd0 : deriv γ t₀ = 0
  · rw [Metric.continuousAt_iff]
    intro δ hδ
    have hpos_K : 0 < Real.sqrt (1 + ε) + 1 := by positivity
    have hnd_at : ContinuousAt (fun t : ℝ => ‖deriv γ t‖) t₀ := hd_cont.norm.continuousAt
    rw [Metric.continuousAt_iff] at hnd_at
    obtain ⟨η, hη_pos, hη⟩ := hnd_at (δ / (Real.sqrt (1 + ε) + 1)) (div_pos hδ hpos_K)
    refine ⟨η, hη_pos, fun t ht => ?_⟩
    have h0_val : qPFinslerSpeed3D C (γ t₀) (deriv γ t₀) = 0 := by
      rw [hd0, qPFinslerSpeed3D_zero]
    rw [Real.dist_eq, h0_val, sub_zero, abs_of_nonneg (qPFinslerSpeed3D_nonneg C _ _)]
    have hnt := hη ht
    rw [Real.dist_eq, hd0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnt
    have hcomp := (qPFinslerSpeed3D_comparability hε_nn hε_le hQ_bd (γ t) (deriv γ t)).2
    calc qPFinslerSpeed3D C (γ t) (deriv γ t)
        ≤ Real.sqrt (1 + ε) * ‖deriv γ t‖ := hcomp
      _ ≤ (Real.sqrt (1 + ε) + 1) * ‖deriv γ t‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (Real.sqrt (1 + ε) + 1) * (δ / (Real.sqrt (1 + ε) + 1)) :=
          mul_lt_mul_of_pos_left hnt hpos_K
      _ = δ := mul_div_cancel₀ δ hpos_K.ne'
  · have hnorm_ne : ‖deriv γ t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
    have hu_at : ContinuousAt (fun t : ℝ => (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) t₀ :=
      (hd_cont.norm.continuousAt.inv₀ hnorm_ne).smul hd_cont.continuousAt
    have hsum3 : ∀ (g : Fin 3 → ℝ → ℝ),
        (∀ m : Fin 3, ContinuousAt (g m) t₀) →
        ContinuousAt (fun t : ℝ => ∑ m : Fin 3, g m t) t₀ := fun g hg => by
      have h3 : (fun t : ℝ => ∑ m : Fin 3, g m t) = fun t => (g 0 t + g 1 t) + g 2 t :=
        funext fun t => Fin.sum_univ_three (fun m => g m t)
      rw [h3]
      exact ((hg 0).add (hg 1)).add (hg 2)
    have hQ_at : ContinuousAt
        (fun t : ℝ => longitudinalQuarticPt3D (C (γ t)) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t)) t₀ := by
      unfold longitudinalQuarticPt3D
      refine hsum3 _ fun i => hsum3 _ fun j => hsum3 _ fun k => hsum3 _ fun l => ?_
      have hcoord : ∀ m : Fin 3,
          ContinuousAt (fun t : ℝ => ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) m) t₀ :=
        fun m => (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.continuousAt.comp hu_at
      exact (((((hC_cont i j k l).continuousAt.comp hγ_cont.continuousAt).mul
        (hcoord i)).mul (hcoord j)).mul (hcoord k)).mul (hcoord l)
    unfold qPFinslerSpeed3D
    exact hd_cont.norm.continuousAt.mul
      (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add hQ_at))

/-- **Exact Variational Curved-Ray Invariance Under Arbitrary 6-Parameter Skew-Hooke Fields:**
Adding **any** non-Cauchy skew-Hooke field `z ↦ skewHooke4Pt3D (H z)` leaves BOTH the curved-ray
Finsler action `qPFinslerCurveAction3D` along **every** curve `γ` AND the variational curved-ray
boundary travel-time distance `qPFinslerDist3D Ω` **identically invariant**! -/
theorem qPFinslerDist3D_skewHooke4_invariance (Ω : Set R3) (C H : HookeField3D) (p q : R3) :
    (∀ (γ : ℝ → R3) (a b : ℝ),
      qPFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) γ a b =
        qPFinslerCurveAction3D C γ a b) ∧
    qPFinslerDist3D Ω (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) p q =
      qPFinslerDist3D Ω C p q := by
  have hspd : ∀ y v : R3,
      qPFinslerSpeed3D (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) y v =
        qPFinslerSpeed3D C y v := fun y v => by
    unfold qPFinslerSpeed3D
    congr 2
    have hlin : longitudinalQuarticPt3D
        (fun i j k l => C y i j k l + skewHooke4Pt3D (H y) i j k l) ((‖v‖⁻¹ : ℝ) • v) =
        longitudinalQuarticPt3D (C y) ((‖v‖⁻¹ : ℝ) • v) +
          longitudinalQuarticPt3D (skewHooke4Pt3D (H y)) ((‖v‖⁻¹ : ℝ) • v) := by
      unfold longitudinalQuarticPt3D; simp only [Fin.sum_univ_three]; ring
    rw [hlin, (longitudinalQuarticPt3D_skewHooke4_eq_zero _ _).1, add_zero]
  have hact : ∀ (γ : ℝ → R3) (a b : ℝ),
      qPFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) γ a b =
        qPFinslerCurveAction3D C γ a b := fun γ a b => by
    unfold qPFinslerCurveAction3D
    exact intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
  refine ⟨hact, ?_⟩
  unfold qPFinslerDist3D
  congr 1; ext L
  exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1)⟩,
    fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1).symm⟩⟩

/-- **Exact Curved-Ray qP Finsler Action Additivity Under `C¹` Hermite-Cubic Concatenation:** -/
theorem qPFinslerCurveAction3D_smoothCubicConcat3D {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ₁ γ₂ : ℝ → R3} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    qPFinslerCurveAction3D C (smoothCubicConcat3D γ₁ γ₂) 0 1 =
      qPFinslerCurveAction3D C γ₁ 0 1 + qPFinslerCurveAction3D C γ₂ 0 1 := by
  let Γ := smoothCubicConcat3D γ₁ γ₂
  have hΓ_cd : ContDiff ℝ 1 Γ := contDiff_smoothCubicConcat3D hγ₁ hγ₂ hjoin
  have hΓ_deriv : ∀ t : ℝ, deriv Γ t = smoothCubicConcatDeriv3D γ₁ γ₂ t :=
    fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  have hcont_Γ : Continuous (fun t : ℝ => qPFinslerSpeed3D C (Γ t) (deriv Γ t)) :=
    continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hΓ_cd
  let F₁ : ℝ → ℝ := fun u => qPFinslerSpeed3D C (γ₁ u) (deriv γ₁ u)
  let F₂ : ℝ → ℝ := fun u => qPFinslerSpeed3D C (γ₂ u) (deriv γ₂ u)
  have hF₁_cont : Continuous F₁ :=
    continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hγ₁
  have hF₂_cont : Continuous F₂ :=
    continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hγ₂
  unfold qPFinslerCurveAction3D
  change ∫ t in (0 : ℝ)..1, qPFinslerSpeed3D C (Γ t) (deriv Γ t) =
    (∫ u in (0 : ℝ)..1, F₁ u) + ∫ u in (0 : ℝ)..1, F₂ u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_Γ.intervalIntegrable 0 (1 / 2)) (hcont_Γ.intervalIntegrable (1 / 2) 1)]
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  have hhalf1 : (∫ t in (0 : ℝ)..(1 / 2), qPFinslerSpeed3D C (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₁ u := by
    have hcongr : Set.EqOn (fun t : ℝ => qPFinslerSpeed3D C (Γ t) (deriv Γ t))
        (fun t : ℝ => F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t)))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      intro t ht
      dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [hΓ_deriv t]
      have hG : Γ t = γ₁ (hermiteCubic (2 * t)) := by
        dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with h
        · rfl
        · exact False.elim (h ht.2)
      have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
          (2 * hermiteCubicDeriv (2 * t)) • deriv γ₁ (hermiteCubic (2 * t)) := by
        unfold smoothCubicConcatDeriv3D; split_ifs with h
        · rfl
        · exact False.elim (h ht.2)
      have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t) := by
        have h1 := hermiteCubicDeriv_nonneg (u := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      rw [hG, hD, qPFinslerSpeed3D_smul_nonneg C _ _ hnn, mul_comm]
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
      have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x))
          (hermiteCubicDeriv (2 * t) * 2) t :=
        HasDerivAt.comp t (hasDerivAt_hermiteCubic (2 * t)) hlin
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
    dsimp only [G₁]
    rw [intervalIntegral.integral_same, sub_zero]
  have hhalf2 : (∫ t in (1 / 2 : ℝ)..1, qPFinslerSpeed3D C (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₂ u := by
    have hcongr : Set.EqOn (fun t : ℝ => qPFinslerSpeed3D C (Γ t) (deriv Γ t))
        (fun t : ℝ => F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1)))
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro t ht
      dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht
      rw [hΓ_deriv t]
      rcases eq_or_lt_of_le ht.1 with hteq | htgt
      · subst hteq
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        have hD0 : smoothCubicConcatDeriv3D γ₁ γ₂ (1 / 2) = 0 := by
          unfold smoothCubicConcatDeriv3D
          split_ifs with h
          · rw [h1, hermiteCubicDeriv_one, mul_zero, zero_smul]
          · exact False.elim (h le_rfl)
        rw [hD0, h0, hermiteCubicDeriv_zero, mul_zero, mul_zero, qPFinslerSpeed3D_zero]
      · have hG : Γ t = γ₂ (hermiteCubic (2 * t - 1)) := by
          dsimp only [Γ]; unfold smoothCubicConcat3D; split_ifs with h
          · exact False.elim ((not_le.mpr htgt) h)
          · rfl
        have hD : smoothCubicConcatDeriv3D γ₁ γ₂ t =
            (2 * hermiteCubicDeriv (2 * t - 1)) • deriv γ₂ (hermiteCubic (2 * t - 1)) := by
          unfold smoothCubicConcatDeriv3D; split_ifs with h
          · exact False.elim ((not_le.mpr htgt) h)
          · rfl
        have hnn : 0 ≤ 2 * hermiteCubicDeriv (2 * t - 1) := by
          have h1 := hermiteCubicDeriv_nonneg (u := 2 * t - 1)
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          linarith
        rw [hG, hD, qPFinslerSpeed3D_smul_nonneg C _ _ hnn, mul_comm]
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
      have hphi0 := (hasDerivAt_hermiteCubic (2 * t - 1)).comp t hlin
      have hphi : HasDerivAt (fun x : ℝ => hermiteCubic (2 * x - 1))
          (hermiteCubicDeriv (2 * t - 1) * 2) t := hphi0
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
    dsimp only [G₂]
    rw [intervalIntegral.integral_same, sub_zero]
  rw [hhalf1, hhalf2]

/-- **Exact Curved-Ray 4th-Order qP Finsler Triangle Inequality on Any Domain `Ω ⊆ ℝ³`:**
Whenever `p → q` and `q → r` admit `C¹` curves inside `Ω`,
`qPFinslerDist3D Ω C p r ≤ qPFinslerDist3D Ω C p q + qPFinslerDist3D Ω C q r`! -/
theorem qPFinslerDist3D_triangle {Ω : Set R3} {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {p q r : R3}
    (hpq : ∃ γ₁ : ℝ → R3, AdmissibleCurve Ω p q γ₁)
    (hqr : ∃ γ₂ : ℝ → R3, AdmissibleCurve Ω q r γ₂) :
    qPFinslerDist3D Ω C p r ≤ qPFinslerDist3D Ω C p q + qPFinslerDist3D Ω C q r := by
  let S_act : R3 → R3 → Set ℝ := fun a b =>
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ ∧ L = qPFinslerCurveAction3D C γ 0 1}
  have hbdd : ∀ a b : R3, BddBelow (S_act a b) := fun a b =>
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        qPFinslerSpeed3D_nonneg C (γ t) (deriv γ t)⟩
  rcases hpq with ⟨γ₁₀, hγ₁₀⟩
  rcases hqr with ⟨γ₂₀, hγ₂₀⟩
  have hne_pq : (S_act p q).Nonempty := ⟨_, γ₁₀, hγ₁₀, rfl⟩
  have hne_qr : (S_act q r).Nonempty := ⟨_, γ₂₀, hγ₂₀, rfl⟩
  have hpair : ∀ L₁ ∈ S_act p q, ∀ L₂ ∈ S_act q r,
      qPFinslerDist3D Ω C p r ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, h₁, rfl⟩ L₂ ⟨γ₂, h₂, rfl⟩
    apply csInf_le (hbdd p r)
    refine ⟨smoothCubicConcat3D γ₁ γ₂, admissibleCurve_smoothCubicConcat3D h₁ h₂, ?_⟩
    exact (qPFinslerCurveAction3D_smoothCubicConcat3D hε_nn hε_le hC_cont hQ_bd
      h₁.2.2.2 h₂.2.2.2 (h₁.2.1.trans h₂.1.symm)).symm
  have hstep1 : ∀ L₂ ∈ S_act q r,
      qPFinslerDist3D Ω C p r - L₂ ≤ qPFinslerDist3D Ω C p q := fun L₂ hL₂ =>
    le_csInf hne_pq fun L₁ hL₁ => sub_le_iff_le_add.mpr (hpair L₁ hL₁ L₂ hL₂)
  have hstep2 : qPFinslerDist3D Ω C p r - qPFinslerDist3D Ω C p q ≤
      qPFinslerDist3D Ω C q r :=
    le_csInf hne_qr fun L₂ hL₂ => sub_le_comm.mp (hstep1 L₂ hL₂)
  linarith

/-- **Straight-Chord Upper Bound on `qPFinslerDist3D` over Any Convex Domain `Ω`:**
Whenever `Ω` is convex and `p, q ∈ Ω`, the curved-ray variational qP Finsler distance is bounded
above by the straight-chord qP travel time `qPStraightTravelTime3D C p q` AND by
`√(1 + ε) * ‖q - p‖`! -/
theorem qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    qPFinslerDist3D Ω C p q ≤ qPStraightTravelTime3D C p q ∧
    qPFinslerDist3D Ω C p q ≤ Real.sqrt (1 + ε) * ‖q - p‖ := by
  let σ := straightChordCurve3D p q
  have hadm : AdmissibleCurve Ω p q σ := admissibleCurve_straightChordCurve3D hΩ hp hq
  have hbdd : BddBelow
      {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = qPFinslerCurveAction3D C γ 0 1} :=
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
        qPFinslerSpeed3D_nonneg C (γ t) (deriv γ t)⟩
  have hle_act : qPFinslerDist3D Ω C p q ≤ qPFinslerCurveAction3D C σ 0 1 :=
    csInf_le hbdd ⟨σ, hadm, rfl⟩
  have hact_eq : qPFinslerCurveAction3D C σ 0 1 = qPStraightTravelTime3D C p q := by
    unfold qPFinslerCurveAction3D qPStraightTravelTime3D
    dsimp only
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    dsimp only [σ]
    rw [(hasDerivAt_straightChordCurve3D p q u).deriv]
    rfl
  have hcont_σ : Continuous (fun t : ℝ => qPFinslerSpeed3D C (σ t) (deriv σ t)) :=
    continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hadm.2.2.2
  have hact_le : qPFinslerCurveAction3D C σ 0 1 ≤ Real.sqrt (1 + ε) * ‖q - p‖ := by
    unfold qPFinslerCurveAction3D
    calc (∫ t in (0 : ℝ)..1, qPFinslerSpeed3D C (σ t) (deriv σ t))
        ≤ ∫ _t in (0 : ℝ)..1, (Real.sqrt (1 + ε) * ‖q - p‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_σ.intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
          have hc := (qPFinslerSpeed3D_comparability hε_nn hε_le hQ_bd (σ t) (deriv σ t)).2
          have hd : deriv σ t = q - p := (hasDerivAt_straightChordCurve3D p q t).deriv
          exact hc.trans_eq (by rw [hd])
      _ = Real.sqrt (1 + ε) * ‖q - p‖ := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
  exact ⟨hle_act.trans_eq hact_eq, hle_act.trans hact_le⟩

/-- **Scale-Free `√(1 + ε)` Two-Endpoint Lipschitz Continuity of `qPFinslerDist3D`:**
On any convex domain `Ω` (`p, p', q, q' ∈ Ω`), requiring **only `C⁰` continuity of `C` and
`|Q_C| ≤ ε ≤ 1 / 4` (with zero spatial derivative bound `L_Q` and zero entry bound `M_C`!)**:
`|qPFinslerDist3D Ω C p q - qPFinslerDist3D Ω C p' q'| ≤ √(1 + ε) * (‖p - p'‖ + ‖q - q'‖)`! -/
theorem abs_qPFinslerDist3D_sub_le_endpoints {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {p p' q q' : R3} (hp : p ∈ Ω) (hp' : p' ∈ Ω) (hq : q ∈ Ω) (hq' : q' ∈ Ω) :
    |qPFinslerDist3D Ω C p q - qPFinslerDist3D Ω C p' q'| ≤
      Real.sqrt (1 + ε) * (‖p - p'‖ + ‖q - q'‖) := by
  have hadm : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ :=
    fun a ha b hb => ⟨straightChordCurve3D a b, admissibleCurve_straightChordCurve3D hΩ ha hb⟩
  have ht1 := qPFinslerDist3D_triangle hε_nn hε_le hC_cont hQ_bd
    (hadm p hp p' hp') (hadm p' hp' q hq)
  have ht2 := qPFinslerDist3D_triangle hε_nn hε_le hC_cont hQ_bd
    (hadm p' hp' q' hq') (hadm q' hq' q hq)
  have ht3 := qPFinslerDist3D_triangle hε_nn hε_le hC_cont hQ_bd
    (hadm p' hp' p hp) (hadm p hp q' hq')
  have ht4 := qPFinslerDist3D_triangle hε_nn hε_le hC_cont hQ_bd
    (hadm p hp q hq) (hadm q hq q' hq')
  have h_pp' := (qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex hΩ hε_nn hε_le
    hC_cont hQ_bd hp hp').2
  have h_p'p := (qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex hΩ hε_nn hε_le
    hC_cont hQ_bd hp' hp).2
  have h_q'q := (qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex hΩ hε_nn hε_le
    hC_cont hQ_bd hq' hq).2
  have h_qq' := (qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex hΩ hε_nn hε_le
    hC_cont hQ_bd hq hq').2
  rw [norm_sub_rev] at h_pp' h_qq'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Finite Discrete Transceiver-Array (`Fin M_- × Fin M_+`) to Continuous Disjoint-Patch Transfer
for True Variational Curved-Ray `qPFinslerDist3D`:**
Transfers noisy discrete qP arrival times (`≤ δ_clock_qP`) at `(P_minus i, Q_plus j)` across mesh
radii `(h_minus, h_plus)` to every continuous pair `(p, q) ∈ Γ_- × Γ_+` with pure metric speed
interpolation constant `2 * √(1 + ε) * (h_minus + h_plus)`! -/
theorem discrete_array_to_disjoint_patch_qPFinslerDist3D
    {M_minus M_plus : ℕ} {R_Ω η_cap ε h_minus h_plus δ_clock_qP : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {θ₀ : R3}
    {C₁ C₂ : HookeField3D}
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hqP_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ (P_minus i) (Q_plus j) -
        qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_qP) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPFinslerDist3D Ω C₁ p q - qPFinslerDist3D Ω C₂ p q| ≤
        δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus) := by
  intro Ω p hp q hq
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hpΩ : p ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp.1
  have hqΩ : q ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq.1
  obtain ⟨i, hi⟩ := hP_mesh p hp
  obtain ⟨j, hj⟩ := hQ_mesh q hq
  have hlip1 := abs_qPFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
    hC₁_cont hQ₁_bd hpΩ (hP_in i) hqΩ (hQ_in j)
  have hlip2 := abs_qPFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
    hC₂_cont hQ₂_bd hpΩ (hP_in i) hqΩ (hQ_in j)
  have hmid := hqP_disc i j
  have hmesh : Real.sqrt (1 + ε) * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤
      Real.sqrt (1 + ε) * (h_minus + h_plus) :=
    mul_le_mul_of_nonneg_left (add_le_add hi hj) (Real.sqrt_nonneg _)
  set d1 := qPFinslerDist3D Ω C₁ p q
  set d1_ij := qPFinslerDist3D Ω C₁ (P_minus i) (Q_plus j)
  set d2 := qPFinslerDist3D Ω C₂ p q
  set d2_ij := qPFinslerDist3D Ω C₂ (P_minus i) (Q_plus j)
  have htri : |d1 - d2| ≤ |d1 - d1_ij| + |d1_ij - d2_ij| + |d2 - d2_ij| := by
    have hdecomp : d1 - d2 = (d1 - d1_ij) + (d1_ij - d2_ij) - (d2 - d2_ij) := by ring
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-! ## Section 2: First-Principles Legendre-Free Angular Curvature Damping Sub-Eikonal Calibration &
    Two-Sided `O(R_Ω ε²)` Curved-Ray `qPFinslerDist3D` → `rayTransform4` (`I₄`) Theorem -/

private lemma abs_sqrt_one_add_sub_linear_r18 {q : ℝ} (hq : |q| ≤ 1 / 2) :
    |Real.sqrt (1 + q) - (1 + q / 2)| ≤ q ^ 2 / 4 := by
  obtain ⟨hlo, _⟩ := abs_le.mp hq
  have h1q : 0 ≤ 1 + q := by linarith
  have hdenom_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + q) + (1 + q / 2) := by
    have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  have hprod : (Real.sqrt (1 + q) - (1 + q / 2)) * (Real.sqrt (1 + q) + (1 + q / 2)) =
      -(q ^ 2 / 4) := by
    have hsq : (Real.sqrt (1 + q)) ^ 2 = 1 + q := Real.sq_sqrt h1q
    nlinarith [hsq]
  have habs_prod : |Real.sqrt (1 + q) - (1 + q / 2)| * (Real.sqrt (1 + q) + (1 + q / 2)) =
      q ^ 2 / 4 := by
    have h1 := congrArg abs hprod
    have hdenom_pos : 0 < Real.sqrt (1 + q) + (1 + q / 2) := by linarith
    have hq2_nn : 0 ≤ q ^ 2 / 4 := div_nonneg (sq_nonneg q) (by norm_num)
    rw [abs_mul, abs_of_pos hdenom_pos, abs_neg, abs_of_nonneg hq2_nn] at h1
    exact h1
  nlinarith [abs_nonneg (Real.sqrt (1 + q) - (1 + q / 2)), hdenom_ge1, habs_prod]

/-- Four-factor unit-sphere Lipschitz bound for `longitudinalQuarticPt3D`:
whenever `|T i j k l| ≤ ε_c` across all `81` indices and `‖θ‖ = ‖θ'‖ = 1`,
`|longitudinalQuarticPt3D T θ - longitudinalQuarticPt3D T θ'| ≤ 324 * ε_c * ‖θ - θ'‖`. -/
theorem abs_longitudinalQuarticPt3D_unit_dir_sub_le {T : Tensor4Pt3D} {ε_c : ℝ}
    (hT_bd : ∀ i j k l : Fin 3, |T i j k l| ≤ ε_c)
    {θ θ' : R3} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    |longitudinalQuarticPt3D T θ - longitudinalQuarticPt3D T θ'| ≤
      324 * ε_c * ‖θ - θ'‖ := by
  have hc_le1 : ∀ (v : R3) (hv : ‖v‖ = 1) (m : Fin 3), |v m| ≤ 1 := fun v hv m => by
    have h := abs_apply_le_norm_R3 v m; rwa [hv] at h
  have hdiff_le : ∀ m : Fin 3, |θ m - θ' m| ≤ ‖θ - θ'‖ := fun m => by
    simpa using abs_apply_le_norm_R3 (θ - θ') m
  have hε_nn : 0 ≤ ε_c := (abs_nonneg (T 0 0 0 0)).trans (hT_bd 0 0 0 0)
  have hterm : ∀ i j k l : Fin 3,
      |T i j k l * (θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l)| ≤
        4 * ε_c * ‖θ - θ'‖ := fun i j k l => by
    have htele : θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l =
        (θ i - θ' i) * θ j * θ k * θ l +
        θ' i * (θ j - θ' j) * θ k * θ l +
        θ' i * θ' j * (θ k - θ' k) * θ l +
        θ' i * θ' j * θ' k * (θ l - θ' l) := by ring
    have h1 : |(θ i - θ' i) * θ j * θ k * θ l| ≤ ‖θ - θ'‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |θ i - θ' i| * |θ j| * |θ k| * |θ l|
          ≤ ‖θ - θ'‖ * 1 * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul (hdiff_le i) (hc_le1 θ hθ j)
              (abs_nonneg _) (norm_nonneg _)) (hc_le1 θ hθ k) (abs_nonneg _) (by positivity))
              (hc_le1 θ hθ l) (abs_nonneg _) (by positivity)
        _ = ‖θ - θ'‖ := by ring
    have h2 : |θ' i * (θ j - θ' j) * θ k * θ l| ≤ ‖θ - θ'‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |θ' i| * |θ j - θ' j| * |θ k| * |θ l|
          ≤ 1 * ‖θ - θ'‖ * 1 * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul (hc_le1 θ' hθ' i) (hdiff_le j)
              (abs_nonneg _) zero_le_one) (hc_le1 θ hθ k) (abs_nonneg _) (by positivity))
              (hc_le1 θ hθ l) (abs_nonneg _) (by positivity)
        _ = ‖θ - θ'‖ := by ring
    have h3 : |θ' i * θ' j * (θ k - θ' k) * θ l| ≤ ‖θ - θ'‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |θ' i| * |θ' j| * |θ k - θ' k| * |θ l|
          ≤ 1 * 1 * ‖θ - θ'‖ * 1 :=
            mul_le_mul (mul_le_mul (mul_le_mul (hc_le1 θ' hθ' i) (hc_le1 θ' hθ' j)
              (abs_nonneg _) zero_le_one) (hdiff_le k) (abs_nonneg _) (by positivity))
              (hc_le1 θ hθ l) (abs_nonneg _) (by positivity)
        _ = ‖θ - θ'‖ := by ring
    have h4 : |θ' i * θ' j * θ' k * (θ l - θ' l)| ≤ ‖θ - θ'‖ := by
      rw [abs_mul, abs_mul, abs_mul]
      calc |θ' i| * |θ' j| * |θ' k| * |θ l - θ' l|
          ≤ 1 * 1 * 1 * ‖θ - θ'‖ :=
            mul_le_mul (mul_le_mul (mul_le_mul (hc_le1 θ' hθ' i) (hc_le1 θ' hθ' j)
              (abs_nonneg _) zero_le_one) (hc_le1 θ' hθ' k) (abs_nonneg _) (by positivity))
              (hdiff_le l) (abs_nonneg _) (by positivity)
        _ = ‖θ - θ'‖ := by ring
    have hsum4 : |θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l| ≤ 4 * ‖θ - θ'‖ := by
      rw [htele]
      calc |((θ i - θ' i) * θ j * θ k * θ l + θ' i * (θ j - θ' j) * θ k * θ l) +
              θ' i * θ' j * (θ k - θ' k) * θ l + θ' i * θ' j * θ' k * (θ l - θ' l)|
          ≤ |((θ i - θ' i) * θ j * θ k * θ l + θ' i * (θ j - θ' j) * θ k * θ l) +
              θ' i * θ' j * (θ k - θ' k) * θ l| +
              |θ' i * θ' j * θ' k * (θ l - θ' l)| := abs_add_le _ _
        _ ≤ |(θ i - θ' i) * θ j * θ k * θ l + θ' i * (θ j - θ' j) * θ k * θ l| +
              |θ' i * θ' j * (θ k - θ' k) * θ l| +
              |θ' i * θ' j * θ' k * (θ l - θ' l)| := add_le_add (abs_add_le _ _) le_rfl
        _ ≤ (|(θ i - θ' i) * θ j * θ k * θ l| + |θ' i * (θ j - θ' j) * θ k * θ l|) +
              |θ' i * θ' j * (θ k - θ' k) * θ l| +
              |θ' i * θ' j * θ' k * (θ l - θ' l)| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ 4 * ‖θ - θ'‖ := by linarith
    rw [abs_mul]
    calc |T i j k l| * |θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l|
        ≤ ε_c * (4 * ‖θ - θ'‖) := mul_le_mul (hT_bd i j k l) hsum4 (abs_nonneg _) hε_nn
      _ = 4 * ε_c * ‖θ - θ'‖ := by ring
  have hrew : longitudinalQuarticPt3D T θ - longitudinalQuarticPt3D T θ' =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        T i j k l * (θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l) := by
    unfold longitudinalQuarticPt3D
    simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]
  calc |∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          T i j k l * (θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l)|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          |T i j k l * (θ i * θ j * θ k * θ l - θ' i * θ' j * θ' k * θ' l)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ => (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)))
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _k : Fin 3, ∑ _l : Fin 3, (4 * ε_c * ‖θ - θ'‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => hterm i j k l
    _ = 324 * ε_c * ‖θ - θ'‖ := by simp; ring

/-- **First-Principles Legendre-Free Angular Curvature Damping Sub-Eikonal Inequality for 4th-Order
qP Finsler Lagrangians:**
For any unit reference ray direction `‖θ‖ = 1`, perpendicular transverse gradient `⟪θ, w_perp⟫ = 0`
(`‖w_perp‖ ≤ M_w * ε`), and 4-tensor `T : Tensor4Pt3D` with `|T i j k l| ≤ K_C * ε` and
`|Q_T(u)| ≤ ε ≤ 1 / 4` on `‖u‖ = 1`, **every** unit tangent direction `u ∈ S²` (`‖u‖ = 1`)
satisfies:
`⟪(1 + Q_T(θ) / 2) • θ + w_perp, u⟫ ≤ (1 + (1 / 2 + 2 * (162 * K_C + M_w)²) * ε²) * √(1 + Q_T(u))`
with **zero smallness restriction** on `(162 * K_C + M_w) * ε`! -/
theorem qp_finsler_angular_damping_subEikonal_unit_3D {θ w_perp : R3} (hθ : ‖θ‖ = 1)
    (horth_w : ⟪θ, w_perp⟫ = 0)
    {ε K_C M_w : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (_hKC_nn : 0 ≤ K_C) (hMw_nn : 0 ≤ M_w)
    (hw_norm : ‖w_perp‖ ≤ M_w * ε)
    {T : Tensor4Pt3D}
    (hT_bd : ∀ i j k l : Fin 3, |T i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ v : R3, ‖v‖ = 1 → |longitudinalQuarticPt3D T v| ≤ ε)
    {u : R3} (hu : ‖u‖ = 1) :
    ⟪(1 + longitudinalQuarticPt3D T θ / 2) • θ + w_perp, u⟫ ≤
      (1 + (1 / 2 + 2 * (162 * K_C + M_w) ^ 2) * ε ^ 2) *
        Real.sqrt (1 + longitudinalQuarticPt3D T u) := by
  set q₀ := longitudinalQuarticPt3D T θ
  set q_u := longitudinalQuarticPt3D T u
  set α := ⟪θ, u⟫
  set u_perp : R3 := u - α • θ
  set δ := ‖u - θ‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have hu_sq : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have hδ_sq : δ ^ 2 = 2 * (1 - α) := by
    dsimp only [δ, α]
    rw [norm_sub_sq_real, hu, hθ, real_inner_comm u θ]
    ring
  have hu_perp_sq : ‖u_perp‖ ^ 2 ≤ δ ^ 2 := by
    have h1 : ‖u_perp‖ ^ 2 = 1 - α ^ 2 := by
      dsimp only [u_perp]
      rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm θ u,
        norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
      change 1 ^ 2 - 2 * (α * α) + α ^ 2 = 1 - α ^ 2
      ring
    have hdiff : δ ^ 2 - ‖u_perp‖ ^ 2 = (1 - α) ^ 2 := by rw [hδ_sq, h1]; ring
    linarith [sq_nonneg (1 - α), hdiff]
  have hu_perp_le : ‖u_perp‖ ≤ δ := by
    rw [← Real.sqrt_sq (norm_nonneg u_perp), ← Real.sqrt_sq hδ_nn]
    exact Real.sqrt_le_sqrt hu_perp_sq
  have hwu : ⟪w_perp, u⟫ ≤ M_w * ε * δ := by
    have hu_decomp : u = α • θ + u_perp := by dsimp only [u_perp]; abel
    have hwu_eq : ⟪w_perp, u⟫ = ⟪w_perp, u_perp⟫ := by
      calc ⟪w_perp, u⟫ = ⟪w_perp, α • θ + u_perp⟫ := by rw [hu_decomp]
        _ = α * ⟪θ, w_perp⟫ + ⟪w_perp, u_perp⟫ := by
            rw [inner_add_right, real_inner_smul_right, real_inner_comm θ w_perp]
        _ = ⟪w_perp, u_perp⟫ := by rw [horth_w, mul_zero, zero_add]
    rw [hwu_eq]
    calc ⟪w_perp, u_perp⟫ ≤ |⟪w_perp, u_perp⟫| := le_abs_self _
      _ ≤ ‖w_perp‖ * ‖u_perp‖ := abs_real_inner_le_norm _ _
      _ ≤ (M_w * ε) * δ :=
          mul_le_mul hw_norm hu_perp_le (norm_nonneg _) (mul_nonneg hMw_nn hε_nn)
      _ = M_w * ε * δ := by ring
  have hlhs_eq : ⟪(1 + q₀ / 2) • θ + w_perp, u⟫ =
      1 + q₀ / 2 - (1 + q₀ / 2) * (δ ^ 2 / 2) + ⟪w_perp, u⟫ := by
    have hα_eq : α = 1 - δ ^ 2 / 2 := by linarith [hδ_sq]
    rw [inner_add_left, real_inner_smul_left]
    dsimp only [α] at hα_eq
    rw [hα_eq]
    ring
  have hq_diff : q₀ / 2 ≤ q_u / 2 + 162 * K_C * ε * δ := by
    have hd := (abs_le.mp (abs_longitudinalQuarticPt3D_unit_dir_sub_le hT_bd hθ hu)).2
    rw [norm_sub_rev] at hd
    dsimp only [q₀, q_u, δ] at hd ⊢
    linarith
  have h1q0_ge : (1 / 2 : ℝ) ≤ 1 + q₀ / 2 := by
    have hlo := (abs_le.mp (hQ_bd θ hθ)).1
    dsimp only [q₀]
    linarith
  have hdamp : -(1 + q₀ / 2) * (δ ^ 2 / 2) ≤ -(δ ^ 2 / 4) := by
    have h1 : (1 / 2 : ℝ) * (δ ^ 2 / 2) ≤ (1 + q₀ / 2) * (δ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right h1q0_ge (div_nonneg (sq_nonneg δ) (by norm_num))
    linarith
  have hqu_lin : 1 + q_u / 2 ≤ Real.sqrt (1 + q_u) + ε ^ 2 / 4 := by
    have hqu_bd : |q_u| ≤ ε := hQ_bd u hu
    have h1 := (abs_le.mp (abs_sqrt_one_add_sub_linear_r18
      (hqu_bd.trans (by linarith : ε ≤ 1 / 2)))).1
    have h2 : q_u ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg q_u) hqu_bd 2
    linarith
  have hsq_comp : (162 * K_C + M_w) * ε * δ - δ ^ 2 / 4 ≤ (162 * K_C + M_w) ^ 2 * ε ^ 2 := by
    have h0 : 0 ≤ ((162 * K_C + M_w) * ε - δ / 2) ^ 2 := sq_nonneg _
    have h1 : ((162 * K_C + M_w) * ε - δ / 2) ^ 2 =
        (162 * K_C + M_w) ^ 2 * ε ^ 2 - (162 * K_C + M_w) * ε * δ + δ ^ 2 / 4 := by ring
    linarith
  have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q_u) := by
    have hqu_lo := (abs_le.mp (hQ_bd u hu)).1
    dsimp only [q_u]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hadd_le_mul : (1 / 4 + (162 * K_C + M_w) ^ 2) * ε ^ 2 ≤
      ((1 / 2 + 2 * (162 * K_C + M_w) ^ 2) * ε ^ 2) * Real.sqrt (1 + q_u) := by
    have hA_nn : 0 ≤ (1 / 2 + 2 * (162 * K_C + M_w) ^ 2) * ε ^ 2 := by positivity
    calc (1 / 4 + (162 * K_C + M_w) ^ 2) * ε ^ 2
        = ((1 / 2 + 2 * (162 * K_C + M_w) ^ 2) * ε ^ 2) * (1 / 2 : ℝ) := by ring
      _ ≤ ((1 / 2 + 2 * (162 * K_C + M_w) ^ 2) * ε ^ 2) * Real.sqrt (1 + q_u) :=
          mul_le_mul_of_nonneg_left hrt_ge hA_nn
  have hstep1 : ⟪(1 + q₀ / 2) • θ + w_perp, u⟫ ≤
      Real.sqrt (1 + q_u) + (1 / 4 + (162 * K_C + M_w) ^ 2) * ε ^ 2 := by
    rw [hlhs_eq]; linarith
  linarith

/-- Conformal matrix wrapper `conformalAniso3D (z ↦ Q_C(z, θ))` embedding the longitudinal quartic
trace into `rayPrimitiveCalib3D θ R_Ω`. -/
noncomputable def qpRayCalibPotential3D (θ : R3) (R_Ω : ℝ) (C : HookeField3D) : R3 → ℝ :=
  rayPrimitiveCalib3D θ R_Ω (conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ))

private lemma contDiff_longitudinalQuartic_field {C : HookeField3D} (θ : R3)
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l)) :
    ContDiff ℝ (1 : ℕ∞) (fun z => longitudinalQuarticPt3D (C z) θ) :=
  contDiff_finsetSum3D Finset.univ fun i _ =>
    contDiff_finsetSum3D Finset.univ fun j _ =>
      contDiff_finsetSum3D Finset.univ fun k _ =>
        contDiff_finsetSum3D Finset.univ fun l _ =>
          ((((hC_cd i j k l).mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
            contDiff_const

private lemma rayDirQuad_conformal_quartic_eq {θ : R3} (hθ : ‖θ‖ = 1) (C : HookeField3D) :
    rayDirQuad θ (conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ)) =
      fun z => longitudinalQuarticPt3D (C z) θ := by
  funext z
  unfold rayDirQuad conformalAniso3D
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_eq_norm_sq_3D,
    hθ, one_pow, smul_eq_mul, mul_one]

/-- **Full Sub-Eikonal Calibration Bound for `qpRayCalibPotential3D θ R_Ω C` Against True 4th-Order
qP Finsler Speed `qPFinslerSpeed3D` on `closedBall 0 R_Ω`:**
For every `y ∈ closedBall 0 R_Ω` and **every** tangent vector `v ∈ ℝ³`,
`fderiv ℝ (qpRayCalibPotential3D θ R_Ω C) y v ≤
  (1 + (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q)²) * ε²) * qPFinslerSpeed3D C y v`! -/
theorem qp_finsler_rayPrimitive_subEikonal_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
    {R_Ω ε K_C L_Q : ℝ} (hR_nn : 0 ≤ R_Ω) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q)
    {C : HookeField3D}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    {y : R3} (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) (v : R3) :
    fderiv ℝ (qpRayCalibPotential3D θ R_Ω C) y v ≤
      (1 + (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2) * qPFinslerSpeed3D C y v := by
  by_cases hv : v = 0
  · subst hv; simp [qPFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u_dir : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu_dir : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u_dir := by
      dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    let h_θ : AnisoMatR 3 := conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ)
    have hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_θ z i j) :=
      contDiff_conformalAniso3D (contDiff_longitudinalQuartic_field θ hC_cd)
    have hQ_eq : rayDirQuad θ h_θ = fun z => longitudinalQuarticPt3D (C z) θ :=
      rayDirQuad_conformal_quartic_eq hθ C
    set U := qpRayCalibPotential3D θ R_Ω C
    set g_y : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ U y)
    have hriesz : ∀ w : R3, ⟪g_y, w⟫ = fderiv ℝ U y w := fun _ =>
      InnerProductSpace.toDual_symm_apply
    set q₀ := longitudinalQuarticPt3D (C y) θ
    set w_perp : R3 := g_y - (1 + q₀ / 2) • θ
    have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
    have horth_w : ⟪θ, w_perp⟫ = 0 := by
      dsimp only [w_perp]
      have halong := fderiv_rayPrimitiveCalib3D_along hθ R_Ω hh_cd y
      change fderiv ℝ U y θ = 1 + (1 / 2 : ℝ) * rayDirQuad θ h_θ y at halong
      rw [hQ_eq] at halong
      rw [inner_sub_right, real_inner_smul_right, hθ_sq, mul_one, real_inner_comm g_y θ,
        hriesz θ, halong]
      dsimp only [q₀]; ring
    have hy_abs : |⟪θ, y⟫| ≤ R_Ω := by
      have hnorm : ‖y‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      calc |⟪θ, y⟫| ≤ ‖θ‖ * ‖y‖ := abs_real_inner_le_norm θ y
        _ = ‖y‖ := by rw [hθ, one_mul]
        _ ≤ R_Ω := hnorm
    have hQ_lip' : ∀ z w : R3, |fderiv ℝ (rayDirQuad θ h_θ) z w| ≤ (L_Q * ε) * ‖w‖ := by
      rw [hQ_eq]; exact hQ_lip
    have hw_norm : ‖w_perp‖ ≤ (R_Ω * L_Q) * ε := by
      by_cases hw0 : ‖w_perp‖ = 0
      · rw [hw0]; positivity
      · have hw_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        have hsq : ‖w_perp‖ ^ 2 = fderiv ℝ U y w_perp := by
          rw [← real_inner_self_eq_norm_sq]
          calc ⟪w_perp, w_perp⟫
              = ⟪g_y - (1 + q₀ / 2) • θ, w_perp⟫ := rfl
            _ = ⟪g_y, w_perp⟫ - (1 + q₀ / 2) * ⟪θ, w_perp⟫ := by
                rw [inner_sub_left, real_inner_smul_left]
            _ = fderiv ℝ U y w_perp := by rw [horth_w, mul_zero, sub_zero, hriesz w_perp]
        have habs := abs_fderiv_rayPrimitiveCalib3D_perp_le hR_nn (mul_nonneg hLQ_nn hε_nn)
          hh_cd hQ_lip' hy_abs horth_w
        change |fderiv ℝ U y w_perp| ≤ R_Ω * (L_Q * ε) * ‖w_perp‖ at habs
        have hle : ‖w_perp‖ ^ 2 ≤ (R_Ω * (L_Q * ε)) * ‖w_perp‖ :=
          (le_abs_self _).trans (by rwa [← hsq] at habs)
        have hmul : ‖w_perp‖ * ‖w_perp‖ ≤ ((R_Ω * L_Q) * ε) * ‖w_perp‖ := by
          simpa only [sq, mul_assoc] using hle
        exact le_of_mul_le_mul_right hmul hw_pos
    have hg_decomp : g_y = (1 + q₀ / 2) • θ + w_perp := by dsimp only [w_perp]; abel
    have hunit := qp_finsler_angular_damping_subEikonal_unit_3D hθ horth_w hε_nn hε_le
      hKC_nn (mul_nonneg hR_nn hLQ_nn) hw_norm (hC_bd y) (hQ_bd y) hu_dir
    rw [← hriesz v, hg_decomp]
    calc ⟪(1 + q₀ / 2) • θ + w_perp, v⟫
        = ‖v‖ * ⟪(1 + q₀ / 2) • θ + w_perp, u_dir⟫ := by
          conv_lhs => rhs; rw [hv_eq]
          rw [real_inner_smul_right]
      _ ≤ ‖v‖ * ((1 + (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2) *
            Real.sqrt (1 + longitudinalQuarticPt3D (C y) u_dir)) :=
          mul_le_mul_of_nonneg_left hunit hv_pos.le
      _ = (1 + (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2) * qPFinslerSpeed3D C y v := by
          unfold qPFinslerSpeed3D; dsimp only [u_dir]; ring

/-- **General `C¹` Sub-Eikonal Calibration Lower Bound on True Variational `qPFinslerDist3D`:**
Whenever `u ∈ C¹(ℝ³)` satisfies `fderiv ℝ u y v ≤ K * qPFinslerSpeed3D C y v` on `Ω` (`0 < K`) and
`AdmissibleCurve Ω p q` is nonempty, `u q - u p ≤ K * qPFinslerDist3D Ω C p q`! -/
theorem subEikonal_lower_bound_qPFinslerDist3D {Ω : Set R3}
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {K : ℝ} (hK : 0 < K)
    (hsub : ∀ y ∈ Ω, ∀ v : R3, fderiv ℝ u y v ≤ K * qPFinslerSpeed3D C y v)
    {p q : R3} (hne : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ) :
    u q - u p ≤ K * qPFinslerDist3D Ω C p q := by
  let S : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = qPFinslerCurveAction3D C γ 0 1}
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨qPFinslerCurveAction3D C γ₀ 0 1, γ₀, hγ₀, rfl⟩
  have hcurve : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      u q - u p ≤ K * qPFinslerCurveAction3D C γ 0 1 := fun γ ⟨h0, h1, hmem, hγ⟩ => by
    have hderiv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t := fun t =>
      ((hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt)
    have hcont_lhs : Continuous (fun t : ℝ => fderiv ℝ u (γ t) (deriv γ t)) := by
      have h1' : Continuous (fun t : ℝ => (fderiv ℝ u (γ t), deriv γ t)) :=
        ((hu.continuous_fderiv one_ne_zero).comp hγ.continuous).prodMk
          (contDiff_one_iff_deriv.mp hγ).2
      exact isBoundedBilinearMap_apply.continuous.comp h1'
    have hcont_F := continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hγ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hcont_lhs.intervalIntegrable 0 1)
    simp only [Function.comp_apply, h0, h1] at hftc
    rw [← hftc]
    unfold qPFinslerCurveAction3D
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1) ((continuous_const.mul hcont_F).intervalIntegrable 0 1)
      fun t ht => hsub (γ t) (hmem t ht) (deriv γ t)
  have hdiv_le : (u q - u p) / K ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro L ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hK]
    linarith [hcurve γ hγ, mul_comm K (qPFinslerCurveAction3D C γ 0 1)]
  have hmul := (div_le_iff₀ hK).mp hdiv_le
  unfold qPFinslerDist3D
  linarith [mul_comm K (sInf S)]

/-- **True Nonlinear Variational Curved-Ray `qPFinslerDist3D` (`sInf` over All `C¹` Curves)
Near-Isotropic Quadratic Calibration Theorem:**
For any `C¹` Hooke perturbation `C : HookeField3D` supported in
`closedBall 0 R_0 ⊂ closedBall 0 R_Ω`
with `|Q_C(z, u)| ≤ ε ≤ 1 / 4` (`‖u‖ = 1`), `|C z i j k l| ≤ K_C * ε`, and
`|fderiv ℝ (z ↦ Q_C(z, θ)) z w| ≤ (L_Q * ε) * ‖w‖`, every symmetric boundary chord
`(x - T • θ, x + T • θ)` (`0 < T ≤ R_Ω`, `‖x‖ + R_0 ≤ T`, `⟪θ, x⟫ = 0`, `‖θ‖ = 1`) satisfies:
`|qPFinslerDist3D Ω C (x - T • θ) (x + T • θ) - 2 * T -
    (1 / 2) * ∫_{ℝ} Q_C(x + s • θ, θ) ds|
  ≤ 3 * R_Ω * (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q)²) * ε²`! -/
theorem qPFinslerDist3D_near_isotropic_quadratic_calibration_3D
    {R_0 R_Ω T ε K_C L_Q : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {C : HookeField3D}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hsupp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2
    |qPFinslerDist3D Ω C (x - T • θ) (x + T • θ) - 2 * T -
      (1 / 2 : ℝ) * ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ| ≤
      3 * R_Ω * C_sub * ε ^ 2 := by
  intro Ω C_sub
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hCsub_ge : (1 / 2 : ℝ) ≤ C_sub := by
    dsimp only [C_sub]
    have hnn : 0 ≤ 2 * (162 * K_C + R_Ω * L_Q) ^ 2 := by positivity
    linarith
  have hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l) :=
    fun i j k l => (hC_cd i j k l).continuous
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  set p := x - T • θ
  set q := x + T • θ
  set D := qPFinslerDist3D Ω C p q
  set I_Q := ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ
  -- 1. Upper bound via straightChordCurve3D (`D ≤ qPStraightTravelTime3D C p q`):
  obtain ⟨hD_le_st, hD_le_eucl⟩ := qPFinslerDist3D_le_qPStraightTravelTime3D_of_convex
    hΩ_conv hε_nn hε_le hC_cont hQ_bd hp_mem hq_mem
  have hqp_eq : q - p = (2 * T) • θ := by dsimp only [p, q]; ext m; simp; ring
  have hqp_norm : ‖q - p‖ = 2 * T := by
    rw [hqp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hθ, mul_one]
  have hqp_dir : chordUnitDir3D p q = θ := by
    unfold chordUnitDir3D
    rw [hqp_norm, hqp_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hchord_pt : ∀ u : ℝ, (1 - u) • p + u • q = x + ((2 * u - 1) * T) • θ := fun u => by
    dsimp only [p, q]; ext m; simp; ring
  have hQs_cont : Continuous (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          continuous_finsetSum3D Finset.univ fun l _ =>
            (((((hC_cont i j k l).comp (continuous_const.add
              (continuous_id.smul continuous_const))).mul continuous_const).mul
              continuous_const).mul continuous_const).mul continuous_const
  have hI_trunc : I_Q = ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ := by
    dsimp only [I_Q]
    rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T), ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with h1 | h2
      · have hs_neg : s < 0 := by linarith
        rw [abs_of_neg hs_neg]; linarith
      · have hs_pos : 0 < s := by linarith
        rw [abs_of_pos hs_pos]; linarith
    have hnorm : R_0 < ‖x + s • θ‖ := by
      have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
      rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
      linarith
    unfold longitudinalQuarticPt3D
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        rw [hsupp _ hnorm i j k l]; ring
  have haff : Continuous (fun u : ℝ => (2 * u - 1) * T) :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const
  have hsub_u : (2 * T) *
        (∫ u in (0 : ℝ)..1,
          (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)) =
      2 * T + (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ := by
    have hcomp_i : IntervalIntegrable
        (fun u : ℝ => longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)
        volume 0 1 :=
      ((hQs_cont.comp haff).div_const 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hcomp_i,
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_div]
    have hchg := intervalIntegral.integral_comp_mul_add
      (f := fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ)
      (a := 0) (b := 1) (c := 2 * T) (d := -T) (by positivity : (2 * T : ℝ) ≠ 0)
    have harg : (fun u : ℝ => longitudinalQuarticPt3D (C (x + (2 * T * u + -T) • θ)) θ) =
        fun u : ℝ => longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ :=
      funext fun u => by congr 2; ring_nf
    have hend0 : 2 * T * (0 : ℝ) + -T = -T := by ring
    have hend1 : 2 * T * (1 : ℝ) + -T = T := by ring
    rw [harg, hend0, hend1, smul_eq_mul] at hchg
    rw [hchg]
    field_simp [hT_pos.ne']
  have htau_eq : qPStraightTravelTime3D C p q =
      (2 * T) * ∫ u in (0 : ℝ)..1,
        Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) := by
    unfold qPStraightTravelTime3D
    dsimp only
    rw [hqp_norm, hqp_dir]
    congr 1
    exact intervalIntegral.integral_congr fun u _ => by rw [hchord_pt u]
  have hi_rt : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ))
      volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.add (hQs_cont.comp haff))).intervalIntegrable 0 1
  have hi_lin : IntervalIntegrable
      (fun u : ℝ => 1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)
      volume 0 1 :=
    (continuous_const.add ((hQs_cont.comp haff).div_const 2)).intervalIntegrable 0 1
  have hst_diff : qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q =
      (2 * T) * ∫ u in (0 : ℝ)..1,
        (Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) -
          (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)) := by
    rw [htau_eq, hI_trunc]
    have hlin_eq := hsub_u.symm
    have hsub_assoc : (2 * T) * (∫ u in (0 : ℝ)..1,
          Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ)) -
        2 * T - (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ =
        (2 * T) * (∫ u in (0 : ℝ)..1,
          Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ)) -
        (2 * T + (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ) := by
      ring
    rw [hsub_assoc, hlin_eq, ← mul_sub, ← intervalIntegral.integral_sub hi_rt hi_lin]
  have hst_up : qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q ≤
      (R_Ω / 2) * ε ^ 2 := by
    calc qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q
        ≤ |qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q| := le_abs_self _
      _ ≤ (2 * T) * ∫ _u in (0 : ℝ)..1, (ε ^ 2 / 4) := by
          rw [hst_diff, abs_mul, abs_of_pos (by positivity)]
          refine mul_le_mul_of_nonneg_left
            ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
              (intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
                fun u _ => ?_)) (by positivity)
          · exact ((Real.continuous_sqrt.comp (continuous_const.add (hQs_cont.comp haff))).sub
              (continuous_const.add ((hQs_cont.comp haff).div_const 2))).abs.intervalIntegrable
                0 1
          · set qu := longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ
            have hqu : |qu| ≤ ε := hQ_bd _ θ hθ
            have h1 := abs_sqrt_one_add_sub_linear_r18 (hqu.trans (by linarith : ε ≤ 1 / 2))
            have h2 : qu ^ 2 ≤ ε ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg qu) hqu 2
            linarith
      _ = (T / 2) * ε ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, one_smul]; ring
      _ ≤ (R_Ω / 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith [hT_le]) (sq_nonneg ε)
  have hup : D - 2 * T - (1 / 2 : ℝ) * I_Q ≤ 3 * R_Ω * C_sub * ε ^ 2 := by
    have h1 : D - 2 * T - (1 / 2 : ℝ) * I_Q ≤ (R_Ω / 2) * ε ^ 2 := by linarith [hD_le_st, hst_up]
    have h2 : R_Ω / 2 ≤ 3 * R_Ω * C_sub := by
      calc R_Ω / 2 ≤ 3 * R_Ω * (1 / 2 : ℝ) := by linarith [hR_pos]
        _ ≤ 3 * R_Ω * C_sub :=
            mul_le_mul_of_nonneg_left hCsub_ge (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ε))
  -- 2. Sub-eikonal lower bound over ALL curved C¹ trajectories via qpRayCalibPotential3D:
  let h_θ : AnisoMatR 3 := conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ)
  have hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_θ z i j) :=
    contDiff_conformalAniso3D (contDiff_longitudinalQuartic_field θ hC_cd)
  have hh_supp : ∀ z : R3, R_0 < ‖z‖ → h_θ z = 0 := fun z hz => by
    have hQ0 : longitudinalQuarticPt3D (C z) θ = 0 := by
      unfold longitudinalQuarticPt3D
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          rw [hsupp z hz i j k l]; ring
    dsimp only [h_θ]; unfold conformalAniso3D; dsimp only
    rw [hQ0, zero_smul]
  have hu_cd : ContDiff ℝ 1 (qpRayCalibPotential3D θ R_Ω C) :=
    contDiff_rayPrimitiveCalib3D θ R_Ω hh_cd
  have hK_pos : 0 < 1 + C_sub * ε ^ 2 := by
    have hnn : 0 ≤ C_sub * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
    linarith
  have hne_adm : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ :=
    ⟨straightChordCurve3D p q, admissibleCurve_straightChordCurve3D hΩ_conv hp_mem hq_mem⟩
  have hlow_raw := subEikonal_lower_bound_qPFinslerDist3D hε_nn hε_le hC_cont hQ_bd hu_cd hK_pos
    (fun y hy v => qp_finsler_rayPrimitive_subEikonal_on_ball hθ hR_pos.le hε_nn hε_le
      hKC_nn hLQ_nn hC_cd hC_bd hQ_bd hQ_lip hy v) hne_adm
  have hu_diff := rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth (R_Ω := R_Ω) hT_pos.le hTR
    (fun i j => (hh_cd i j).continuous) hh_supp
  rw [rayDirQuad_conformal_quartic_eq hθ C] at hu_diff
  change qpRayCalibPotential3D θ R_Ω C q - qpRayCalibPotential3D θ R_Ω C p =
    2 * T + (1 / 2 : ℝ) * I_Q at hu_diff
  rw [hu_diff] at hlow_raw
  have hD_le_3R : D ≤ 3 * R_Ω := by
    have hrt_le : Real.sqrt (1 + ε) ≤ 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_le_sqrt (by linarith)
    calc D ≤ Real.sqrt (1 + ε) * ‖q - p‖ := hD_le_eucl
      _ = Real.sqrt (1 + ε) * (2 * T) := by rw [hqp_norm]
      _ ≤ (3 / 2 : ℝ) * (2 * R_Ω) :=
          mul_le_mul hrt_le (by linarith) (by positivity) (by norm_num)
      _ = 3 * R_Ω := by ring
  have hCε_nn : 0 ≤ C_sub * ε ^ 2 := mul_nonneg (by linarith) (sq_nonneg ε)
  have hlow : -(3 * R_Ω * C_sub * ε ^ 2) ≤ D - 2 * T - (1 / 2 : ℝ) * I_Q := by
    have h1 : (2 * T + (1 / 2 : ℝ) * I_Q) - D ≤ (C_sub * ε ^ 2) * D := by linarith [hlow_raw]
    have h2 : (C_sub * ε ^ 2) * D ≤ (C_sub * ε ^ 2) * (3 * R_Ω) :=
      mul_le_mul_of_nonneg_left hD_le_3R hCε_nn
    linarith
  exact abs_le.mpr ⟨hlow, hup⟩

/-- **Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) True Curved-Ray `qPFinslerDist3D` → Open-Cap
Order-4 Longitudinal X-Ray (`rayTransform4`) Calibration Theorem:**
Whenever `0 < R_0`, `3 * R_0 ≤ R_Ω`, `2 * R_0 + R_Ω * η_dir ≤ η_cap ≤ R_Ω`, and `C₁, C₂` vanish
outside `closedBall 0 R_0`, disjoint-patch curved-ray qP Finsler travel-time discrepancy
`|qPFinslerDist3D Ω C₁ p q - qPFinslerDist3D Ω C₂ p q| ≤ δ_qP` on `Γ_- × Γ_+` implies
`‖rayTransform4 (realHookeToSymTensor4 C₁) x θ - rayTransform4 (realHookeToSymTensor4 C₂) x θ‖
  ≤ 2 * δ_qP + 12 * R_Ω * (1 / 2 + 2 * (162 * K_C + R_Ω * L_Q)²) * ε²`
for every unit `θ` in `‖θ - θ₀‖ < η_dir` and `⟪θ, x⟫ = 0`! -/
theorem disjoint_patch_qPFinslerDist3D_to_rayTransform4_cap_3D
    {R_0 R_Ω η_dir η_cap ε K_C L_Q δ_qP : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (_hδ_nn : 0 ≤ δ_qP) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hpatch_qP : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ p q -
        qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ p q| ≤ δ_qP) :
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤
        2 * δ_qP + 12 * R_Ω * C_sub * ε ^ 2 := by
  intro C_sub
  have hR0_lt : R_0 < R_Ω := by linarith
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  have hCsub_nn : 0 ≤ C_sub := by dsimp only [C_sub]; positivity
  refine ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀, fun θ x hθ hdir hx_orth => ?_⟩
  have hray_real : ∀ (C : HookeField3D),
      rayTransform4 (realHookeToSymTensor4 C) x θ =
        ((∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := fun C => by
    unfold rayTransform4 realHookeToSymTensor4
    have hpt : (fun s : ℝ =>
        quarticFormC3D (fun i j k l => ((C (x + s • θ) i j k l : ℝ) : ℂ)) θ θ θ θ) =
        fun s => ((longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := funext fun s => by
      unfold quarticFormC3D longitudinalQuarticPt3D; push_cast; rfl
    have hiof :
        (∫ s : ℝ, ((longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ)) =
          ((∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ : ℝ) : ℂ) := integral_ofReal
    rw [hpt, hiof]
  by_cases hx_le : ‖x‖ ≤ R_0
  · obtain ⟨hT_pos, hT_le, -, hp_cap, hq_cap⟩ :=
      chordEndpoints_mem_disjoint_bdryCaps_3D hR0_pos hR0_lt hcap_ap hθ₀ hθ hx_orth hx_le hdir
    set T := Real.sqrt (R_Ω ^ 2 - ‖x‖ ^ 2)
    have hTR : ‖x‖ + R_0 ≤ T := by
      have hx_sq : ‖x‖ ^ 2 ≤ R_0 ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_le 2
      have hT_sq : T ^ 2 = R_Ω ^ 2 - ‖x‖ ^ 2 := Real.sq_sqrt (by nlinarith)
      have h2R0_sq : (2 * R_0) ^ 2 ≤ T ^ 2 := by rw [hT_sq]; nlinarith
      nlinarith [hT_pos, hR0_pos, h2R0_sq]
    have hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp_cap.1
    have hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω := by
      rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq_cap.1
    have hc1 := qPFinslerDist3D_near_isotropic_quadratic_calibration_3D
      hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hθ hx_orth hTR hp_mem hq_mem
      hC₁_cd hsupp₁ hC₁_bd hQ₁_bd (fun z w => hQ₁_lip θ z w hθ)
    have hc2 := qPFinslerDist3D_near_isotropic_quadratic_calibration_3D
      hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hθ hx_orth hTR hp_mem hq_mem
      hC₂_cd hsupp₂ hC₂_bd hQ₂_bd (fun z w => hQ₂_lip θ z w hθ)
    have hpd := hpatch_qP (x - T • θ) hp_cap (x + T • θ) hq_cap
    dsimp only at hc1 hc2
    rw [hray_real C₁, hray_real C₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [C_sub]
    obtain ⟨l1, u1⟩ := abs_le.mp hc1
    obtain ⟨l2, u2⟩ := abs_le.mp hc2
    obtain ⟨ld, ud⟩ := abs_le.mp hpd
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · replace hx_le := not_le.mp hx_le
    have hzero : ∀ (C : HookeField3D),
        (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0) →
        rayTransform4 (realHookeToSymTensor4 C) x θ = 0 := fun C hCs => by
      rw [hray_real C]
      have hi0 : (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) = 0 :=
        integral_eq_zero_of_ae (Eventually.of_forall fun s => by
          have hnsq : ‖x‖ ^ 2 ≤ ‖x + s • θ‖ ^ 2 := by
            rw [norm_add_smul_orth_sq hθ hx_orth s]; linarith [sq_nonneg s]
          have hnge : ‖x‖ ≤ ‖x + s • θ‖ := by
            nlinarith [norm_nonneg x, norm_nonneg (x + s • θ), hnsq]
          unfold longitudinalQuarticPt3D
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              rw [hCs _ (hx_le.trans_le hnge) i j k l]; ring)
      rw [hi0, Complex.ofReal_zero]
    rw [hzero C₁ hsupp₁, hzero C₂ hsupp₂, sub_self, norm_zero]
    have : 0 ≤ δ_qP := _hδ_nn
    positivity

/-! ## Section 3: True Curved-Ray Variational 21-Moduli 3D Triclinic Hooke Finite Sensor-Array
    Squared-Log Stability, Ungauged Quotient Recovery & Universal Curved-Ray `δ = 0` Aliasing -/

/-- **Headline True Curved-Ray Variational Finite Sensor-Array (`Fin M_- × Fin M_+`) 21-Moduli
(`81`-Entry) 3D Triclinic Hooke Disjoint-Patch Squared-Logarithmic `L²(ℝ³)` Recovery (`κ ≠ 1`):**
Given discrete noisy arrival times of the **true nonlinear variational curved-ray 4th-order qP
Finsler distance `qPFinslerDist3D Ω C_m`** (`≤ δ_clock_qP`) and Riemannian Christoffel-trace
distance `riemDist Ω (I + K(C_m))` (`≤ δ_clock_K`) at `M_minus × M_plus` transceivers on disjoint
patches `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`, mesh radii `h_minus, h_plus`), **all 81 (`21` independent) 3D
triclinic Hooke stiffness moduli** are simultaneously bounded in `L²(ℝ³)` at the squared-logarithmic
rate `O(1 / (log(1 / η_4_curv))² + 1 / (log(1 / η_0_disc))²)` with scale-free `√(1 + ε)` qP sensor
mesh interpolation! -/
theorem curved_ray_finsler_discrete_array_21moduli_hooke_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_C L_Q L_h M_S0 M_S1 M_SV0 M_SV1 κ
      h_minus h_plus δ_clock_qP δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqP_nn : 0 ≤ δ_clock_qP) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLh_nn : 0 ≤ L_h)
    (hMw_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1) (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₁ z) i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |symHooke4Pt3D (C₂ z) i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₁ y) i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => symHooke4Pt3D (C₂ y) i j k l) z| ≤ M_S1)
    (hK₁_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₂_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQK₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₁ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hQK₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₂ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₁ y)) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₂ y)) z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₁ u)) y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₂ u)) y i j) z| ≤ M_SV1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hqP_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ (P_minus i) (Q_plus j) -
        qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_qP)
    (hK_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (P_minus i) (Q_plus j)| ≤ δ_clock_K)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2) < 1)
    (hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2
    let δ_qP := δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qP + 12 * R_Ω * C_sub * ε ^ 2
    let δ_K := δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_0_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α2 ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) +
      157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0_disc)) ^ 2) := by
  intro L C_sub δ_qP δ_ray4 δ_K α4 θ_α4 η_4_curv A_4 C_stab4 α2 θ_α2 η_0_disc A_base C_SV
  have hR_pos : 0 < R_Ω := by linarith
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  have hpatch_qP := discrete_array_to_disjoint_patch_qPFinslerDist3D
    hε_nn hε_le
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    hQ₁_bd hQ₂_bd hP_in hQ_in hP_mesh hQ_mesh hqP_disc
  have hδqP_cont_nn : 0 ≤ δ_qP :=
    add_nonneg hδqP_nn (mul_nonneg (by positivity) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨_, hcap_I4⟩ := disjoint_patch_qPFinslerDist3D_to_rayTransform4_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδqP_cont_nn hε_nn hε_le hKC_nn hLQ_nn hθ₀
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    hsupp₁ hsupp₂ hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hQ₁_lip hQ₂_lip hpatch_qP
  have hK₁_cont : ∀ j l : Fin 3, Continuous (fun z => christoffelTracePt3D (C₁ z) j l) :=
    fun j l => by
      have heq : (fun z : R3 => christoffelTracePt3D (C₁ z) j l) =
          fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
        funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact (((hC₁_cd 0 j 0 l).continuous.add (hC₁_cd 1 j 1 l).continuous).add
        (hC₁_cd 2 j 2 l).continuous)
  have hK₂_cont : ∀ j l : Fin 3, Continuous (fun z => christoffelTracePt3D (C₂ z) j l) :=
    fun j l => by
      have heq : (fun z : R3 => christoffelTracePt3D (C₂ z) j l) =
          fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
        funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]
      exact (((hC₂_cd 0 j 0 l).continuous.add (hC₂_cd 1 j 1 l).continuous).add
        (hC₂_cd 2 j 2 l).continuous)
  have hpatch_K := discrete_array_to_disjoint_patch_riemDist_3D
    hε_nn hε_le hK₁_cont hK₂_cont hK₁_op hK₂_op hP_in hQ_in hP_mesh hQ_mesh hK_disc
  have hCsub_nn : 0 ≤ C_sub := by dsimp only [C_sub]; positivity
  have hδ4_nn : 0 ≤ δ_ray4 :=
    add_nonneg (mul_nonneg (by norm_num) hδqP_cont_nn)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  have hδK_cont_nn : 0 ≤ δ_K :=
    add_nonneg hδK_nn
      (mul_nonneg (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) hε_nn))
        (add_nonneg hhm_nn hhp_nn))
  exact end_to_end_21moduli_hooke_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
    hδ4_nn hδK_cont_nn hε_nn hε_le hLh_nn hMw_le
    hMS0_nn hMS1_nn hMSV0_nn hMSV1_nn hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hsupp₁ hsupp₂ hdiv_S₁ hdiv_S₂ hgauge_K₁ hgauge_K₂
    hS₁_bd hS₂_bd hS₁_d hS₂_d hK₁_op hK₂_op hQK₁_lip hQK₂_lip
    hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hcap_I4 hpatch_K hη4_pos hη4_lt1 hη0_pos hη0_lt1

/-- **Coordinate-Free Ungauged Curved-Ray Variational 21-Moduli Hooke Finite Discrete-Array Quotient
Squared-Logarithmic Stability & Minimum-`L²`-Norm Theorem (`κ ≠ 1`, Zero Gauge Assumption):**
For **arbitrary ungauged** `C⁵` Hooke stiffness fields `C₁, C₂ : HookeField3D` admitting
Sharafutdinov–harmonic decompositions `S⁴(C_m) = S_{sol,m} + d^s T_m` (`IsDivFreeSym4_3D S_{sol,m}`)
and `K(C_m) = K_{harm,m} + symGrad3D v_m` (`IsKappaHarmonicGauge3D κ K_{harm,m}`, `κ ≠ 1`), discrete
noisy arrival times of the **true curved-ray variational Finsler distance `qPFinslerDist3D`** and
`riemDist` at `P_minus × Q_plus ⊂ Γ_- × Γ_+` simultaneously bound `‖S_{sol,1} - S_{sol,2}‖²_{L²}`
(with Pythagorean minimum-norm `≤ ‖S⁴(C₁ - C₂)‖²_{L²}`) and the 5-level `H⁴(ℝ³)` Sobolev jet of
`K_{harm,1} - K_{harm,2}`! -/
theorem curved_ray_finsler_ungauged_21moduli_hooke_quotient_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_C L_Q L_h M_S0 M_S1 M_SV0 M_SV1 κ
      h_minus h_plus δ_clock_qP δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqP_nn : 0 ≤ δ_clock_qP) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLh_nn : 0 ≤ L_h)
    (hMw_le : (R_Ω * L_h + 1) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1) (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ S_sol₁ S_sol₂ : HookeField3D}
    {T₁ T₂ : SymTensor3Field3D}
    {K_harm₁ K_harm₂ : AnisoMatR 3}
    {v₁ v₂ : R3 → R3}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hS₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₁ z))
    (hS₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₂ z))
    (hS₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₁ z i j k l))
    (hS₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₂ z i j k l))
    (hdiv_S₁ : IsDivFreeSym4_3D S_sol₁) (hdiv_S₂ : IsDivFreeSym4_3D S_sol₂)
    (hsupp_S₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₁ z i j k l = 0)
    (hsupp_S₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₂ z i j k l = 0)
    (hT₁_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T₁ z i j k))
    (hT₂_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T₂ z i j k))
    (hsupp_T₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T₁ z i j k = 0)
    (hsupp_T₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T₂ z i j k = 0)
    (hdecomp_S₁ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₁ z) i j k l = S_sol₁ z i j k l + symGrad3To4_3D T₁ z i j k l)
    (hdecomp_S₂ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₂ z) i j k l = S_sol₂ z i j k l + symGrad3To4_3D T₂ z i j k l)
    (hKh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_harm₁ z i j))
    (hKh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_harm₂ z i j))
    (hsupp_Kh₁ : ∀ z : R3, R_0 < ‖z‖ → K_harm₁ z = 0)
    (hsupp_Kh₂ : ∀ z : R3, R_0 < ‖z‖ → K_harm₂ z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hdecomp_K₁ : ∀ z : R3, christoffelTracePt3D (C₁ z) = K_harm₁ z + symGrad3D v₁ z)
    (hdecomp_K₂ : ∀ z : R3, christoffelTracePt3D (C₂ z) = K_harm₂ z + symGrad3D v₂ z)
    (hgauge_Kh₁ : IsKappaHarmonicGauge3D κ K_harm₁)
    (hgauge_Kh₂ : IsKappaHarmonicGauge3D κ K_harm₂)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |S_sol₁ z i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |S_sol₂ z i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_sol₁ y i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_sol₂ y i j k l) z| ≤ M_S1)
    (hK₁_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₂_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQK₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₁ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hQK₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ (fun y => christoffelTracePt3D (C₂ y))) z w| ≤ (L_h * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₁ y)) z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₂ y)) z i j| ≤ M_SV0)
    (hSV₁_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₁ u)) y i j) z| ≤ M_SV1)
    (hSV₂_d1 : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₂ u)) y i j) z| ≤ M_SV1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hqP_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ (P_minus i) (Q_plus j) -
        qPFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_qP)
    (hK_fwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (P_minus i) (Q_plus j)| ≤ δ_clock_K)
    (hK_rev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (Q_plus j) (P_minus i) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (Q_plus j) (P_minus i)| ≤ δ_clock_K)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2) * ε ^ 2) < 1)
    (hηK_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2))
    (hηK_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + R_Ω * L_Q) ^ 2
    let δ_qP := δ_clock_qP + 2 * Real.sqrt (1 + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qP + 12 * R_Ω * C_sub * ε ^ 2
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let δ_K := δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let η_K_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol₁ z i j k l - S_sol₂ z i j k l) ^ 2) ≤
      C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol₁ z i j k l - S_sol₂ z i j k l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (K_harm₁ z i j - K_harm₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_K_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => K_harm₁ y i j - K_harm₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_K_disc)) ^ 2)) := by
  intro L C_sub δ_qP δ_ray4 α4 θ_α4 η_4_curv A_4 C_stab4 α2 θ_α2 δ_K η_K_disc A_SV C_SV K_κ
  have hR_pos : 0 < R_Ω := by linarith
  have hdisj_cap := bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  -- Channel 1: Curved-ray qPFinslerDist3D array → I₄(C₁ - C₂) = I₄(S_sol₁ - S_sol₂):
  have hpatch_qP := discrete_array_to_disjoint_patch_qPFinslerDist3D
    hε_nn hε_le
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    hQ₁_bd hQ₂_bd hP_in hQ_in hP_mesh hQ_mesh hqP_disc
  have hδqP_nn' : 0 ≤ δ_qP :=
    add_nonneg hδqP_nn (mul_nonneg (by positivity) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨_, hcap_I4⟩ := disjoint_patch_qPFinslerDist3D_to_rayTransform4_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδqP_nn' hε_nn hε_le hKC_nn hLQ_nn hθ₀
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    hsupp₁ hsupp₂ hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hQ₁_lip hQ₂_lip hpatch_qP
  have hcap_S : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S_sol₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S_sol₂) x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₁_cd i j k l).continuous) hT₁_cd hsupp_S₁ hsupp_T₁ hdecomp_S₁ x θ hθ,
      ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₂_cd i j k l).continuous) hT₂_cd hsupp_S₂ hsupp_T₂ hdecomp_S₂ x θ hθ]
    exact hcap_I4 θ x hθ hdir hx
  have hCsub_nn : 0 ≤ C_sub := by dsimp only [C_sub]; positivity
  have hδ4_nn : 0 ≤ δ_ray4 := by dsimp only [δ_ray4]; positivity
  have hS_L2 := solenoidal_sym4_open_cap_rayTransform4_log_stability_3D
    hR0_pos hη_dir_pos hMS0_nn hMS1_nn hδ4_nn hθ₀
    hS₁_sym hS₂_sym hS₁_cd hS₂_cd hdiv_S₁ hdiv_S₂ hsupp_S₁ hsupp_S₂
    hS₁_bd hS₂_bd hS₁_d hS₂_d hcap_S hη4_pos hη4_lt1
  let Sd_sol : HookeField3D := fun z i j k l => S_sol₁ z i j k l - S_sol₂ z i j k l
  let Td : SymTensor3Field3D := fun z i j k => T₁ z i j k - T₂ z i j k
  have hSd_sym : ∀ z : R3, IsTotallySym4PtR3D (Sd_sol z) := fun z =>
    ⟨fun i j k l => by dsimp only [Sd_sol]; rw [(hS₁_sym z).1, (hS₂_sym z).1],
     fun i j k l => by dsimp only [Sd_sol]; rw [(hS₁_sym z).2.1, (hS₂_sym z).2.1],
     fun i j k l => by dsimp only [Sd_sol]; rw [(hS₁_sym z).2.2, (hS₂_sym z).2.2]⟩
  have hSd_div0 : IsDivFreeSym4_3D Sd_sol := fun z i j k => by
    have hterm : ∀ l : Fin 3,
        dR3 l (fun y => Sd_sol y i j k l) z =
          dR3 l (fun y => S_sol₁ y i j k l) z - dR3 l (fun y => S_sol₂ y i j k l) z := fun l =>
      dR3_sub_apply ((hS₁_cd i j k l).differentiable one_ne_zero)
        ((hS₂_cd i j k l).differentiable one_ne_zero) l z
    simp_rw [hterm, Finset.sum_sub_distrib, hdiv_S₁ z i j k, hdiv_S₂ z i j k, sub_self]
  have hpyth4 := (sym4_solenoidal_symGrad3To4_L2_pythagoras_3D hR0_pos hSd_sym
    (fun i j k l => (hS₁_cd i j k l).sub (hS₂_cd i j k l))
    (fun i j k => (hT₁_cd i j k).sub (hT₂_cd i j k))
    (fun z hz i j k l => by
      change S_sol₁ z i j k l - S_sol₂ z i j k l = 0
      rw [hsupp_S₁ z hz i j k l, hsupp_S₂ z hz i j k l, sub_self])
    (fun z hz i j k => by
      change T₁ z i j k - T₂ z i j k = 0
      rw [hsupp_T₁ z hz i j k, hsupp_T₂ z hz i j k, sub_self])
    hSd_div0).2
  have hSG_Td : ∀ (z : R3) (i j k l : Fin 3),
      Sd_sol z i j k l + symGrad3To4_3D Td z i j k l =
        symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l :=
    fun z i j k l => by
      rw [hdecomp_S₁ z i j k l, hdecomp_S₂ z i j k l]
      unfold symGrad3To4_3D
      dsimp only [Sd_sol, Td]
      rw [dR3_sub_apply ((hT₁_cd j k l).differentiable one_ne_zero)
          ((hT₂_cd j k l).differentiable one_ne_zero) i z,
        dR3_sub_apply ((hT₁_cd i k l).differentiable one_ne_zero)
          ((hT₂_cd i k l).differentiable one_ne_zero) j z,
        dR3_sub_apply ((hT₁_cd i j l).differentiable one_ne_zero)
          ((hT₂_cd i j l).differentiable one_ne_zero) k z,
        dR3_sub_apply ((hT₁_cd i j k).differentiable one_ne_zero)
          ((hT₂_cd i j k).differentiable one_ne_zero) l z]
      ring
  have hpyth4' : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol₁ z i j k l - S_sol₂ z i j k l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2 := by
    refine hpyth4.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
        integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (Sd_sol z i j k l + symGrad3To4_3D Td z i j k l) ^ 2 = _
    rw [hSG_Td z i j k l]
  -- Channel 2: Ungauged Christoffel trace K_m = K_harm_m + symGrad3D v_m via Rung 14 (A = 0):
  let K₁ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₁ z)
  let K₂ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₂ z)
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₁ z j l) := fun j l => by
    have heq : (fun z : R3 => K₁ z j l) = fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
      funext z; dsimp only [K₁]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₁_cd 0 j 0 l).add (hC₁_cd 1 j 1 l)).add (hC₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₂ z j l) := fun j l => by
    have heq : (fun z : R3 => K₂ z j l) = fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
      funext z; dsimp only [K₂]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₂_cd 0 j 0 l).add (hC₂_cd 1 j 1 l)).add (hC₂_cd 2 j 2 l)
  have hK₁_symm : ∀ z : R3, (K₁ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [K₁, Matrix.transpose_apply]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₁ z).2.2 _ l _ j]
  have hK₂_symm : ∀ z : R3, (K₂ z).IsSymm := fun z => by
    rw [Matrix.IsSymm]; ext j l; dsimp only [K₂, Matrix.transpose_apply]
    unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₂ z).2.2 _ l _ j]
  have hK₁_supp : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0 := fun z hz => by
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D; simp [hsupp₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D; simp [hsupp₂ z hz]
  have h0_cd2 : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z : R3 => (0 : R3 → R3) z k) :=
    fun _ => contDiff_const
  have h0_supp : ∀ z : R3, R_0 < ‖z‖ → (0 : R3 → R3) z = 0 := fun _ _ => rfl
  have h0_decomp : ∀ z : R3, (0 : R3 → R3) z = (0 : R3 → R3) z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  have h0_div : ∀ z : R3, divVec3D (0 : R3 → R3) z = 0 := by
    intro z; unfold divVec3D; simp [dR3]
  have h0_bd : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ ε := fun _ => by simpa using hε_nn
  have h0_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y : R3 => ⟪θ, (0 : R3 → R3) y⟫) z w| ≤ ((0 : ℝ) * ε) * ‖w‖ := by
    intro θ z w _; simp
  have h0_Fbd : ∀ (z : R3) (i j : Fin 3), |curl3D (0 : R3 → R3) z i j| ≤ (0 : ℝ) := by
    intro z i j; unfold curl3D; simp [dR3]
  have h0_Fd : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D (0 : R3 → R3) y i j) z| ≤ (0 : ℝ) := by
    intro z i j k; unfold curl3D; simp [dR3]
  have hfwd_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) 0 (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) 0 (P_minus i) (Q_plus j)| ≤ δ_clock_K :=
    fun i j => by
      simp only [randersBoundaryDist3D_zero_eq_riemDist]
      exact hK_fwd_disc i j
  have hrev_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) 0 (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) 0 (Q_plus j) (P_minus i)| ≤ δ_clock_K :=
    fun i j => by
      simp only [randersBoundaryDist3D_zero_eq_riemDist]
      exact hK_rev_disc i j
  have hMw_le0 : (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) * ε ≤ 1 / 2 := by simpa using hMw_le
  have hηK_pos0 : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) := by
    simpa using hηK_pos
  have hηK_lt1_0 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) < 1 := by
    simpa using hηK_lt1
  obtain ⟨_, hm0, _, _, _, hm4, _, _⟩ :=
    ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D
      (L_grad := L_h) (L_A := 0) (M_F0 := 0) (M_F1 := 0)
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδK_nn hhm_nn hhp_nn hε_nn hε_le
      hLh_nn le_rfl hMw_le0 hMSV0_nn hMSV1_nn le_rfl le_rfl hκ hθ₀
      hK₁_cd hK₂_cd hK₁_symm hK₂_symm hK₁_supp hK₂_supp
      h0_cd2 h0_cd2 h0_supp h0_supp
      hKh₁_cd hKh₂_cd hsupp_Kh₁ hsupp_Kh₂
      h0_cd2 h0_cd2 h0_supp h0_supp
      hv₁_cd hv₂_cd contDiff_const contDiff_const
      hdecomp_K₁ hdecomp_K₂ h0_decomp h0_decomp
      ⟨hgauge_Kh₁, h0_div⟩ ⟨hgauge_Kh₂, h0_div⟩
      hK₁_op hK₂_op hQK₁_lip hQK₂_lip hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1
      h0_bd h0_bd h0_lip h0_lip h0_Fbd h0_Fbd h0_Fd h0_Fd
      hP_in hQ_in hP_mesh hQ_mesh hfwd_rand hrev_rand hηK_pos0 hηK_lt1_0
  have hη_eq : (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) = η_K_disc := by
    dsimp only [η_K_disc]; ring
  rw [hη_eq] at hm0 hm4
  exact ⟨hdisj_cap, hS_L2, hpyth4', hm0, hm4⟩

/-- Isotropic Cauchy Hooke tensor field
`C_iso(c)_{ijkl} = (c(z) / 3) * (δ_{ij} δ_{kl} + δ_{ik} δ_{jl} + δ_{il} δ_{jk})`,
whose longitudinal quartic form equals `c(z) * ‖θ‖⁴` and whose Christoffel trace
equals `conformalAniso3D ((5 / 3) * c) z`. -/
noncomputable def isotropicCauchyHookeField3D (c : R3 → ℝ) : HookeField3D :=
  fun z i j k l =>
    (c z / 3) *
      ((if i = j ∧ k = l then (1 : ℝ) else 0) +
       (if i = k ∧ j = l then (1 : ℝ) else 0) +
       (if i = l ∧ j = k then (1 : ℝ) else 0))

lemma isHooke_and_totallySym_isotropicCauchyHookeField3D (c : R3 → ℝ) (z : R3) :
    IsHookeTensorPt3D (isotropicCauchyHookeField3D c z) ∧
    IsTotallySym4PtR3D (isotropicCauchyHookeField3D c z) := by
  have hs01 : ∀ i j k l : Fin 3,
      isotropicCauchyHookeField3D c z j i k l = isotropicCauchyHookeField3D c z i j k l := by
    intro i j k l; unfold isotropicCauchyHookeField3D
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  have hs12 : ∀ i j k l : Fin 3,
      isotropicCauchyHookeField3D c z i k j l = isotropicCauchyHookeField3D c z i j k l := by
    intro i j k l; unfold isotropicCauchyHookeField3D
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  have hs23 : ∀ i j k l : Fin 3,
      isotropicCauchyHookeField3D c z i j l k = isotropicCauchyHookeField3D c z i j k l := by
    intro i j k l; unfold isotropicCauchyHookeField3D
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp
  have hmaj : ∀ i j k l : Fin 3,
      isotropicCauchyHookeField3D c z k l i j = isotropicCauchyHookeField3D c z i j k l :=
    fun i j k l => by rw [hs12 k i l j, hs01 i k l j, hs23 i k j l, hs12 i j k l]
  exact ⟨⟨hs01, hs23, hmaj⟩, ⟨hs01, hs12, hs23⟩⟩

lemma longitudinalQuarticPt3D_isotropicCauchyHookeField3D (c : R3 → ℝ) (z θ : R3) :
    longitudinalQuarticPt3D (isotropicCauchyHookeField3D c z) θ = c z * ‖θ‖ ^ 4 := by
  have hnsq : θ 0 ^ 2 + θ 1 ^ 2 + θ 2 ^ 2 = ‖θ‖ ^ 2 := by
    rw [norm_sq_R3_eq_sum, Fin.sum_univ_three]
  have h4 : ‖θ‖ ^ 4 = (‖θ‖ ^ 2) ^ 2 := by ring
  rw [h4, ← hnsq]
  unfold longitudinalQuarticPt3D isotropicCauchyHookeField3D
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
    ↓reduceIte]
  ring

lemma christoffelTracePt3D_isotropicCauchyHookeField3D (c : R3 → ℝ) (z : R3) :
    christoffelTracePt3D (isotropicCauchyHookeField3D c z) =
      conformalAniso3D (fun y => (5 / 3 : ℝ) * c y) z := by
  ext j l
  unfold christoffelTracePt3D isotropicCauchyHookeField3D conformalAniso3D
  dsimp only
  fin_cases j <;> fin_cases l <;> simp [Fin.sum_univ_three] <;> ring

/-- **Sharp Universal Curved-Ray qP Finsler & Christoffel-Trace Finite-Sensor Under-Sampling
Non-Uniqueness Theorem (`δ_clock_qP = 0` & `δ_clock_K = 0` on Any Fixed Finite Transceiver Set
`S : Finset (R3 × R3)`):**
For **every** core radius `0 < R_0`, domain radius `3 * R_0 ≤ R_Ω`, near-isotropic threshold
`0 < ε ≤ 1 / 4`, and **arbitrary finite set of boundary/interior transceiver pairs**
`S : Finset (R3 × R3)` (`∀ e ∈ S, e.1 ∈ closedBall 0 R_Ω ∧ e.2 ∈ closedBall 0 R_Ω`), there exists a
smooth `C^∞_c(B(0, R_0))` Cauchy Hooke stiffness perturbation `C_alias : HookeField3D` such that:
1. `C_alias` satisfies all Hooke and total 4-index symmetries everywhere, vanishes outside
   `closedBall 0 R_0`, satisfies `|Q_{C_alias}(z, θ)| ≤ ε` on `‖θ‖ = 1`, is **strictly non-zero**
   (`C_alias z_star 0 0 0 0 = (3 / 10) * ε > 0`), and has **strictly non-zero Saint-Venant
   Christoffel curvature** (`∃ y, saintVenantSol3D (z ↦ K(C_alias z)) y ≠ 0`);
2. Yet for **every** transceiver pair `(p, q) ∈ S`, **BOTH** the exact nonlinear curved-ray
   variational qP Finsler distance `qPFinslerDist3D Ω C_alias p q` AND the exact nonlinear
   Riemannian Christoffel-trace distance `riemDist Ω (1 + K(C_alias)) p q` equal flat Euclidean
   distance `‖q - p‖` **with zero error (`δ = 0`)**! -/
theorem curved_ray_qPFinsler_finite_sensor_exact_invisibility_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (_hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    ∃ (C_alias : HookeField3D) (z_star : R3),
      (∀ z : R3, IsHookeTensorPt3D (C_alias z) ∧ IsTotallySym4PtR3D (C_alias z)) ∧
      (∀ (m : ℕ) (i j k l : Fin 3), ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => C_alias z i j k l)) ∧
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_alias z i j k l = 0) ∧
      (∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C_alias z) θ| ≤ ε) ∧
      C_alias z_star 0 0 0 0 = (3 / 10 : ℝ) * ε ∧
      (∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_alias z)) y ≠ 0) ∧
      (∀ e ∈ S,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        qPFinslerDist3D Ω C_alias e.1 e.2 = ‖e.2 - e.1‖ ∧
        qPFinslerDist3D Ω (fun _ _ _ _ _ => 0) e.1 e.2 = ‖e.2 - e.1‖ ∧
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C_alias z))
          e.1 e.2 = ‖e.2 - e.1‖ ∧
        riemDist Ω (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) e.1 e.2 = ‖e.2 - e.1‖) := by
  classical
  obtain ⟨z_star, r_star, hr_pos, hout_R0, hout_S⟩ :=
    exists_interior_ball_disjoint_finite_chords_3D hR0_pos S
  let c_raw : R3 → ℝ := fun z => (ε / 2) * airyCutoff3D r_star (z - z_star)
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D r_star) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hc_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) c_raw := fun m =>
    contDiff_const.mul ((hcut_cd m).comp (contDiff_id.sub contDiff_const))
  have hcut_zero : ∀ w : R3, r_star < ‖w‖ → airyCutoff3D r_star w = 0 := fun w hw => by
    unfold airyCutoff3D
    apply Real.smoothTransition.zero_of_nonpos
    rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
    right; refine ⟨?_, by positivity⟩
    have hsq := pow_lt_pow_left₀ hw hr_pos.le two_ne_zero
    nlinarith [hr_pos, hsq]
  have hc_supp : ∀ z : R3, R_0 < ‖z‖ → c_raw z = 0 := fun z hz => by
    dsimp only [c_raw]
    rw [hcut_zero (z - z_star) (hout_R0 z hz), mul_zero]
  have hc_bds : ∀ z : R3, 0 ≤ c_raw z ∧ c_raw z ≤ ε := fun z => by
    dsimp only [c_raw]
    have h0 : 0 ≤ airyCutoff3D r_star (z - z_star) := by
      unfold airyCutoff3D; exact Real.smoothTransition.nonneg _
    have h1 : airyCutoff3D r_star (z - z_star) ≤ 1 := by
      unfold airyCutoff3D; exact Real.smoothTransition.le_one _
    refine ⟨mul_nonneg (by positivity) h0, ?_⟩
    nlinarith
  have hc_zs : c_raw z_star = ε / 2 := by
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
      have htr := trace_saintVenantSol3D_conformalAniso3D (hc_cd 4) y
      simp_rw [hSV0 y, Matrix.zero_apply, Finset.sum_const_zero] at htr
      linarith
    have hcoerc := biharmonic_coercivity_L2_3D hR0_pos (hc_cd 4) hc_supp
    simp_rw [hbih0, zero_pow two_ne_zero, integral_zero, mul_zero] at hcoerc
    have hint_eq0 : ∫ z : R3, (c_raw z) ^ 2 = 0 :=
      le_antisymm hcoerc (integral_nonneg fun _ => sq_nonneg _)
    have hcs : HasCompactSupport (fun z : R3 => (c_raw z) ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (by
            change (c_raw z) ^ 2 = 0
            rw [hc_supp z (not_le.mp hgt), zero_pow two_ne_zero])
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ => sq_nonneg _)
      (((hc_cd 0).continuous.pow 2).integrable_of_hasCompactSupport hcs)).mp hint_eq0
    have hpt := ((hc_cd 0).continuous.pow 2).ae_eq_iff_eq volume continuous_const |>.mp hae
    have hz0 : c_raw z_star = 0 := sq_eq_zero_iff.mp (congrFun hpt z_star)
    linarith [hc_zs, hε_pos]
  let c₀ : R3 → ℝ := fun z => (3 / 5 : ℝ) * c_raw z
  let C_alias : HookeField3D := isotropicCauchyHookeField3D c₀
  have hK_eq : (fun z => christoffelTracePt3D (C_alias z)) = conformalAniso3D c_raw := by
    funext z
    dsimp only [C_alias, c₀]
    rw [christoffelTracePt3D_isotropicCauchyHookeField3D]
    have hsc : (fun y : R3 => (5 / 3 : ℝ) * ((3 / 5 : ℝ) * c_raw y)) = c_raw :=
      funext fun y => by ring
    rw [hsc]
  have hc₀_bds : ∀ z : R3, 0 ≤ c₀ z ∧ c₀ z ≤ ε := fun z => by
    dsimp only [c₀]
    obtain ⟨h0, h1⟩ := hc_bds z
    exact ⟨by positivity, by linarith⟩
  have hC_cd : ∀ (m : ℕ) (i j k l : Fin 3),
      ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z => C_alias z i j k l) := fun m i j k l => by
    dsimp only [C_alias]; unfold isotropicCauchyHookeField3D
    exact ((contDiff_const.mul (hc_cd m)).div_const 3).mul contDiff_const
  have hC_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C_alias z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [C_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
      rw [hc_supp z hz]; ring
  have hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C_alias z) θ| ≤ ε :=
    fun z θ hθ => by
      dsimp only [C_alias]
      rw [longitudinalQuarticPt3D_isotropicCauchyHookeField3D, hθ, one_pow, mul_one,
        abs_of_nonneg (hc₀_bds z).1]
      exact (hc₀_bds z).2
  have hC_zs : C_alias z_star 0 0 0 0 = (3 / 10 : ℝ) * ε := by
    dsimp only [C_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
    rw [hc_zs]; simp; ring
  have hSV_ne : ∃ y : R3, saintVenantSol3D (fun z => christoffelTracePt3D (C_alias z)) y ≠ 0 := by
    rw [hK_eq]; exact hSV_raw
  let Ω := Metric.closedBall (0 : R3) R_Ω
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hexact_qp : ∀ (C : HookeField3D) (p q : R3),
      p ∈ Ω → q ∈ Ω →
      (∀ i j k l : Fin 3, Continuous (fun z => C z i j k l)) →
      (∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε) →
      (∀ z v : R3, ‖v‖ ≤ qPFinslerSpeed3D C z v) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j k l : Fin 3, C (straightChordCurve3D p q t) i j k l = 0) →
      qPFinslerDist3D Ω C p q = ‖q - p‖ := by
    intro C p q hp hq hCc hQb hge hchord0
    have hact_ge : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
        ‖q - p‖ ≤ qPFinslerCurveAction3D C γ 0 1 := fun γ hγ => by
      by_cases hpq : q = p
      · subst hpq; rw [sub_self, norm_zero]
        exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
          qPFinslerSpeed3D_nonneg C (γ t) (deriv γ t)
      · have hnqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
        let u_dir : R3 := (‖q - p‖⁻¹ : ℝ) • (q - p)
        have hu_norm : ‖u_dir‖ = 1 := by
          dsimp only [u_dir]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnqp),
            inv_mul_cancel₀ hnqp.ne']
        have hu_qp : ⟪u_dir, q - p⟫ = ‖q - p‖ := by
          dsimp only [u_dir]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [hnqp.ne']
        have hftc : (∫ t in (0 : ℝ)..1, ⟪u_dir, deriv γ t⟫) = ⟪u_dir, q - p⟫ := by
          have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪u_dir, γ s⟫) ⟪u_dir, deriv γ t⟫ t :=
            fun t => by
              have hd0 := (hasDerivAt_const t u_dir).inner ℝ
                (((contDiff_one_iff_deriv.mp hγ.2.2.2).1 t).hasDerivAt)
              rwa [inner_zero_left, add_zero] at hd0
          have hcont_in : Continuous (fun t : ℝ => ⟪u_dir, deriv γ t⟫) :=
            continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hcont_in.intervalIntegrable 0 1), hγ.2.1, hγ.1, ← inner_sub_right]
        have hcont_spd :=
          continuous_qPFinslerSpeed3D_along_curve hε_pos.le hε_le hCc hQb hγ.2.2.2
        rw [← hu_qp, ← hftc]
        unfold qPFinslerCurveAction3D
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2).intervalIntegrable 0 1)
          (hcont_spd.intervalIntegrable 0 1) fun t _ => ?_
        calc ⟪u_dir, deriv γ t⟫
            ≤ |⟪u_dir, deriv γ t⟫| := le_abs_self _
          _ ≤ ‖u_dir‖ * ‖deriv γ t‖ := abs_real_inner_le_norm _ _
          _ = ‖deriv γ t‖ := by rw [hu_norm, one_mul]
          _ ≤ qPFinslerSpeed3D C (γ t) (deriv γ t) := hge (γ t) (deriv γ t)
    have hadm_ch := admissibleCurve_straightChordCurve3D hΩ_conv hp hq
    have hact_ch : qPFinslerCurveAction3D C (straightChordCurve3D p q) 0 1 = ‖q - p‖ := by
      unfold qPFinslerCurveAction3D
      have hcongr : Set.EqOn
          (fun t : ℝ => qPFinslerSpeed3D C (straightChordCurve3D p q t)
            (deriv (straightChordCurve3D p q) t))
          (fun _ : ℝ => ‖q - p‖) (Set.uIcc (0 : ℝ) 1) := fun t ht => by
        dsimp only
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [(hasDerivAt_straightChordCurve3D p q t).deriv]
        unfold qPFinslerSpeed3D
        have hQ0 : longitudinalQuarticPt3D (C (straightChordCurve3D p q t))
            ((‖q - p‖⁻¹ : ℝ) • (q - p)) = 0 := by
          unfold longitudinalQuarticPt3D
          refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
            Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
              rw [hchord0 t ht i j k l]; ring
        rw [hQ0, add_zero, Real.sqrt_one, mul_one]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        sub_zero, one_smul]
    apply le_antisymm
    · calc qPFinslerDist3D Ω C p q
          ≤ qPFinslerCurveAction3D C (straightChordCurve3D p q) 0 1 :=
            csInf_le ⟨0, fun _ hL => by
              rcases hL with ⟨γ, hγ, rfl⟩
              exact (norm_nonneg _).trans (hact_ge γ hγ)⟩
              ⟨straightChordCurve3D p q, hadm_ch, rfl⟩
        _ = ‖q - p‖ := hact_ch
    · exact le_csInf ⟨_, straightChordCurve3D p q, hadm_ch, rfl⟩ fun _ hL => by
        rcases hL with ⟨γ, hγ, rfl⟩; exact hact_ge γ hγ
  have hexact_riem : ∀ (g : AnisoMatR 3) (p q : R3),
      p ∈ Ω → q ∈ Ω →
      (∀ i j : Fin 3, Continuous (fun z => g z i j)) →
      (∀ z v : R3, ‖v‖ ≤ riemSpeed g z v) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, g (straightChordCurve3D p q t) = 1) →
      riemDist Ω g p q = ‖q - p‖ := by
    intro g p q hp hq hg_cont hge hchord_one
    have hlen_ge : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ → ‖q - p‖ ≤ riemCurveLen g γ 0 1 := by
      intro γ hγ
      by_cases hpq : q = p
      · subst hpq; rw [sub_self, norm_zero]
        exact intervalIntegral.integral_nonneg zero_le_one fun t _ =>
          (norm_nonneg _).trans (hge (γ t) (deriv γ t))
      · have hnqp : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
        let u_dir : R3 := (‖q - p‖⁻¹ : ℝ) • (q - p)
        have hu_norm : ‖u_dir‖ = 1 := by
          dsimp only [u_dir]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnqp),
            inv_mul_cancel₀ hnqp.ne']
        have hu_qp : ⟪u_dir, q - p⟫ = ‖q - p‖ := by
          dsimp only [u_dir]
          rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
          field_simp [hnqp.ne']
        have hftc : (∫ t in (0 : ℝ)..1, ⟪u_dir, deriv γ t⟫) = ⟪u_dir, q - p⟫ := by
          have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => ⟪u_dir, γ s⟫) ⟪u_dir, deriv γ t⟫ t :=
            fun t => by
              have hd0 := (hasDerivAt_const t u_dir).inner ℝ
                (((contDiff_one_iff_deriv.mp hγ.2.2.2).1 t).hasDerivAt)
              rwa [inner_zero_left, add_zero] at hd0
          have hcont_in : Continuous (fun t : ℝ => ⟪u_dir, deriv γ t⟫) :=
            continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
            (hcont_in.intervalIntegrable 0 1), hγ.2.1, hγ.1, ← inner_sub_right]
        have hcont_spd : Continuous (fun t : ℝ => riemSpeed g (γ t) (deriv γ t)) := by
          have hc0 := continuous_randersSpeed3D_along_curve (A := 0) hg_cont
            (fun _ => continuous_const) hγ.2.2.2
          have heq : (fun t : ℝ => randersSpeed3D g 0 (γ t) (deriv γ t)) =
              fun t => riemSpeed g (γ t) (deriv γ t) := by
            funext t; unfold randersSpeed3D; simp
          rwa [heq] at hc0
        rw [← hu_qp, ← hftc]
        refine intervalIntegral.integral_mono_on zero_le_one
          ((continuous_const.inner (contDiff_one_iff_deriv.mp hγ.2.2.2).2).intervalIntegrable 0 1)
          (hcont_spd.intervalIntegrable 0 1) fun t _ => ?_
        calc ⟪u_dir, deriv γ t⟫
            ≤ |⟪u_dir, deriv γ t⟫| := le_abs_self _
          _ ≤ ‖u_dir‖ * ‖deriv γ t‖ := abs_real_inner_le_norm _ _
          _ = ‖deriv γ t‖ := by rw [hu_norm, one_mul]
          _ ≤ riemSpeed g (γ t) (deriv γ t) := hge (γ t) (deriv γ t)
    have hadm_ch := admissibleCurve_straightChordCurve3D hΩ_conv hp hq
    have hlen_ch : riemCurveLen g (straightChordCurve3D p q) 0 1 = ‖q - p‖ := by
      unfold riemCurveLen
      have hcongr : Set.EqOn
          (fun t : ℝ =>
            riemSpeed g (straightChordCurve3D p q t) (deriv (straightChordCurve3D p q) t))
          (fun _ : ℝ => ‖q - p‖) (Set.uIcc (0 : ℝ) 1) := fun t ht => by
        dsimp only
        rw [Set.uIcc_of_le zero_le_one] at ht
        rw [(hasDerivAt_straightChordCurve3D p q t).deriv]
        unfold riemSpeed
        rw [hchord_one t ht, Matrix.one_mulVec, dotProduct_self_eq_norm_sq_3D,
          Real.sqrt_sq (norm_nonneg _)]
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const,
        sub_zero, one_smul]
    apply le_antisymm
    · calc riemDist Ω g p q
          ≤ riemCurveLen g (straightChordCurve3D p q) 0 1 :=
            csInf_le ⟨0, fun _ hL => by
              rcases hL with ⟨γ, hγ, rfl⟩
              exact (norm_nonneg _).trans (hlen_ge γ hγ)⟩
              ⟨straightChordCurve3D p q, hadm_ch, rfl⟩
        _ = ‖q - p‖ := hlen_ch
    · exact le_csInf ⟨_, straightChordCurve3D p q, hadm_ch, rfl⟩ fun _ hL => by
        rcases hL with ⟨γ, hγ, rfl⟩; exact hlen_ge γ hγ
  refine ⟨C_alias, z_star, isHooke_and_totallySym_isotropicCauchyHookeField3D c₀,
    hC_cd, hC_supp, hQ_bd, hC_zs, hSV_ne, fun e heS => ?_⟩
  obtain ⟨he1, he2⟩ := hS_in e heS
  have hc_ch0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, c_raw (straightChordCurve3D e.1 e.2 t) = 0 :=
    fun t ht => by
      dsimp only [c_raw]
      rw [hcut_zero _ (hout_S e heS t ht), mul_zero]
  have hge_alias : ∀ z v : R3, ‖v‖ ≤ qPFinslerSpeed3D C_alias z v := fun z v => by
    unfold qPFinslerSpeed3D
    have hQ_nn : 0 ≤ longitudinalQuarticPt3D (C_alias z) ((‖v‖⁻¹ : ℝ) • v) := by
      dsimp only [C_alias]
      rw [longitudinalQuarticPt3D_isotropicCauchyHookeField3D]
      exact mul_nonneg (hc₀_bds z).1 (by positivity)
    have hrt1 :
        (1 : ℝ) ≤ Real.sqrt (1 + longitudinalQuarticPt3D (C_alias z) ((‖v‖⁻¹ : ℝ) • v)) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith)
    calc ‖v‖ = ‖v‖ * 1 := (mul_one _).symm
      _ ≤ ‖v‖ * Real.sqrt (1 + longitudinalQuarticPt3D (C_alias z) ((‖v‖⁻¹ : ℝ) • v)) :=
          mul_le_mul_of_nonneg_left hrt1 (norm_nonneg v)
  have hchord0_alias : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ i j k l : Fin 3,
      C_alias (straightChordCurve3D e.1 e.2 t) i j k l = 0 := fun t ht i j k l => by
    dsimp only [C_alias]; unfold isotropicCauchyHookeField3D; dsimp only [c₀]
    rw [hc_ch0 t ht]; ring
  have h0_Qbd : ∀ (z θ : R3), ‖θ‖ = 1 →
      |longitudinalQuarticPt3D ((fun _ _ _ _ _ => 0 : HookeField3D) z) θ| ≤ ε := fun _ _ _ => by
    have h0' : longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) = fun _ => 0 := by
      funext u; unfold longitudinalQuarticPt3D; simp
    change |longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) _| ≤ ε
    rw [h0', abs_zero]; exact hε_pos.le
  have hge_0 : ∀ z v : R3, ‖v‖ ≤ qPFinslerSpeed3D (fun _ _ _ _ _ => 0) z v := fun z v => by
    unfold qPFinslerSpeed3D
    have h0' : longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) ((‖v‖⁻¹ : ℝ) • v) = 0 := by
      unfold longitudinalQuarticPt3D; simp
    change ‖v‖ ≤ ‖v‖ * Real.sqrt (1 + longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) _)
    rw [h0', add_zero, Real.sqrt_one, mul_one]
  have hqp_a := hexact_qp C_alias e.1 e.2 he1 he2 (fun i j k l => (hC_cd 0 i j k l).continuous)
    hQ_bd hge_alias hchord0_alias
  have hqp_0 := hexact_qp (fun _ _ _ _ _ => 0) e.1 e.2 he1 he2 (fun _ _ _ _ => continuous_const)
    h0_Qbd hge_0 (fun _ _ _ _ _ _ => rfl)
  let g_alias : AnisoMatR 3 :=
    fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C_alias z)
  have hga_eq : g_alias = fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_raw z := by
    funext z; dsimp only [g_alias]; rw [congrFun hK_eq z]
  have hga_cont : ∀ i j : Fin 3, Continuous (fun z => g_alias z i j) := fun i j => by
    rw [hga_eq]
    exact continuous_const.add ((contDiff_conformalAniso3D (hc_cd 0) i j).continuous)
  have hga_ge : ∀ z v : R3, ‖v‖ ≤ riemSpeed g_alias z v := fun z v => by
    rw [hga_eq]; unfold riemSpeed
    have hdot : ‖v‖ ^ 2 ≤
        dotProduct v.ofLp (((1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_raw z).mulVec
          v.ofLp) := by
      unfold conformalAniso3D
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_self_eq_norm_sq_3D, smul_eq_mul]
      nlinarith [(hc_bds z).1, sq_nonneg ‖v‖]
    calc ‖v‖ = Real.sqrt (‖v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg v)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hdot
  have hga_ch : ∀ t ∈ Set.Icc (0 : ℝ) 1, g_alias (straightChordCurve3D e.1 e.2 t) = 1 :=
    fun t ht => by
      rw [hga_eq]; dsimp only
      unfold conformalAniso3D
      rw [hc_ch0 t ht, zero_smul, add_zero]
  have hgf_ge : ∀ z v : R3,
      ‖v‖ ≤ riemSpeed (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) z v := fun _ v => by
    unfold riemSpeed
    rw [Matrix.one_mulVec, dotProduct_self_eq_norm_sq_3D, Real.sqrt_sq (norm_nonneg v)]
  have hr_a := hexact_riem g_alias e.1 e.2 he1 he2 hga_cont hga_ge hga_ch
  have hr_0 := hexact_riem (fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ)) e.1 e.2 he1 he2
    (fun _ _ => continuous_const) hgf_ge (fun _ _ => rfl)
  exact ⟨hqp_a, hqp_0, hr_a, hr_0⟩

end MathlibExt.Analysis.Scattering.VariationalQuasiPFinslerBoundaryRigidity3D
