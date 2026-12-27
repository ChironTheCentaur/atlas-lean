/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ConvectiveQuasiPRandersFinslerRigidity3D

/-!
# Ultimate 30-Parameter (`21` Triclinic Hooke Elastic + `6` Background Metric + `3` Convective/EM
  Drift) Coupled Curved-Ray Finsler Boundary Rigidity, `L² × H⁴ × H¹` Finite-Array Recovery &
  6-Fold Sharpness Grand Master Closure (Rung 20)

This module establishes **Rung 20** — the **Ultimate 30-Parameter Grand Master Closure** of the
20-module `BDRY-RIGIDITY-3D-PARTIAL` flagship stack (`#1452`–`#1471`), unifying 3D Riemannian,
Randers / magnetic-Riemannian, 21-moduli triclinic Hooke qP Finsler, and convective qP–Randers
travel-time tomography inside **one universal nonlinear curved-ray Finsler distance**:

1. **Universal 30-Parameter Coupled Seismo-Gravito-EM Finsler Speed `seismoEMCurvedFinslerSpeed3D`,
   Directed Distance `seismoEMCurvedFinslerDist3D` & 4-Way Exact Unification (`Section 1`):**
   - `seismoEMCurvedFinslerSpeed3D C h A y v =
       ‖v‖ * √(1 + (‖v‖⁻¹ v)ᵀ h(y) (‖v‖⁻¹ v) + Q_C(y, ‖v‖⁻¹ v)) + ⟪A y, v⟫`,
     `seismoEMCurvedFinslerCurveAction3D`, and `seismoEMCurvedFinslerDist3D Ω C h A p q`
     (`sInf` over all globally `C¹` curved trajectories `AdmissibleCurve Ω p q γ` inside `Ω`).
   - `seismoEMCurvedFinslerDist3D_fourfold_unification_bridges`: exact reduction to
     (i) `qPRandersFinslerDist3D` (`h = 0`),
     (ii) `qPFinslerDist3D` (`h = 0, A = 0`),
     (iii) `randersBoundaryDist3D Ω (1 + h) A` (`C = 0`, arbitrary symmetric `3 × 3` `h`!), and
     (iv) `riemDist Ω (1 + h)` (`C = 0, A = 0`)!
   - `seismoEMCurvedFinslerDist3D_skewHooke4_invariance`, `seismoEMCurvedFinslerDist3D_triangle`,
     & `abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints`: exact 6-parameter skew-Hooke invariance,
     directed asymmetric `C¹` Hermite-cubic triangle inequality, and scale-free
     `(√(1 + 2 ε) + ε)` two-endpoint Lipschitz continuity (`ε ≤ 1 / 8`).

2. **Joint 4th+2nd+1st-Order Legendre-Free Angular Curvature Damping Sub-Eikonal Calibration &
   Background-Subtracted 3-Channel X-Ray Decoupling (`Section 2`):**
   - `abs_rayDirQuad_unit_dir_sub_le`, `seismoEM_angular_damping_subEikonal_unit_3D`,
     `seismoEM_rayPrimitive_subEikonal_on_ball`, &
     `seismoEMCurvedFinslerDist3D_quadratic_calibration_3D`: two-sided `O(R_Ω ε²)` curved-ray
     calibration of `seismoEMCurvedFinslerDist3D Ω C h A (x - T • θ) (x + T • θ)` to
     `2 T + (1 / 2) ∫ (θᵀ h θ + Q_C(θ)) + ∫ ⟪A, θ⟫`!
   - `coupled_seismoEM_disjoint_patch_xray_decoupling_3D`: across strictly disjoint caps
     `Γ_- ↔ Γ_+` (`Γ_- ∩ Γ_+ = ∅`), background reference wave `d_SEM(0, h, 0)`, shear-trace mode
     `d_SEM(0, h + K(C), 0)`, and bidirectional coupled mode `d_SEM(C, h, A)` decouple all four
     open-cap X-ray transforms `I₂(h)`, `I₂(K(C))`, `I₄(C)`, and `I₁(A)`!

3. **Ultimate 30-Parameter (`L² × H⁴ × H¹`) Finite Sensor-Array Squared-Log Recovery, Coordinate-
   Free Ungauged Quotient Closure & 6-Fold Sharpness Grand Master Suite (`Section 3`):**
   - `ultimate_30param_curved_finsler_discrete_array_L2_H4_H1_log_stability_3D`: recovers all
     **81 (`21` independent) Hooke moduli in `L²(ℝ³)`**, all **9 (`6` independent) background
     metric components across the full 5-level `H⁴(ℝ³)` Sobolev jet**, and all **3 convective/EM
     drift & vorticity components in `H¹(ℝ³)`** simultaneously from finite transceiver arrays!
   - `ultimate_30param_ungauged_quotient_minimum_norm_closure_3D`: coordinate-free ungauged
     30-parameter quotient recovery with **triple Pythagorean minimum-`L²`-norm guarantees**.
   - `ultimate_30param_curved_finsler_sixfold_sharpness_suite_3D`: packages all 6 sharp
     obstructions / phase transitions of 3D boundary rigidity in one grand master theorem.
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

namespace MathlibExt.Analysis.Scattering.UltimateCurvedFinsler30ParamSeismoEMGrandClosure3D

/-! ## Section 1: Universal 30-Parameter Coupled Seismo-Gravito-EM Finsler Speed, Geodesic Distance
    `seismoEMCurvedFinslerDist3D` & 4-Way Exact Unification -/

/-- Universal 30-parameter coupled 1-homogeneous 4th+2nd+1st-order Seismo-Gravito-EM Finsler speed
on `ℝ³ × ℝ³`:
`F_SEM(C, h, A; y, v) = ‖v‖ * √(1 + (‖v‖⁻¹ v)ᵀ h(y) (‖v‖⁻¹ v) + Q_C(y, ‖v‖⁻¹ v)) + ⟪A y, v⟫`. -/
noncomputable def seismoEMCurvedFinslerSpeed3D
    (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (y v : R3) : ℝ :=
  ‖v‖ * Real.sqrt (1 + rayDirQuad ((‖v‖⁻¹ : ℝ) • v) h y +
    longitudinalQuarticPt3D (C y) ((‖v‖⁻¹ : ℝ) • v)) + ⟪A y, v⟫

/-- Directed curved-ray 30-parameter Seismo-Gravito-EM travel-time action along `γ : ℝ → R3`. -/
noncomputable def seismoEMCurvedFinslerCurveAction3D
    (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (γ : ℝ → R3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, seismoEMCurvedFinslerSpeed3D C h A (γ t) (deriv γ t)

/-- **Universal 30-Parameter Nonlinear Directed Variational Curved-Ray Geodesic Distance:**
Infimum of `seismoEMCurvedFinslerCurveAction3D C h A γ 0 1` over **all** globally `C¹` curved
trajectories `AdmissibleCurve Ω p q γ` inside `Ω` joining source `p` to receiver `q`. -/
noncomputable def seismoEMCurvedFinslerDist3D
    (Ω : Set R3) (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (p q : R3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → R3,
    AdmissibleCurve Ω p q γ ∧ L = seismoEMCurvedFinslerCurveAction3D C h A γ 0 1}

lemma seismoEMCurvedFinslerSpeed3D_zero
    (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (y : R3) :
    seismoEMCurvedFinslerSpeed3D C h A y 0 = 0 := by
  unfold seismoEMCurvedFinslerSpeed3D; simp

lemma seismoEMCurvedFinslerSpeed3D_smul_nonneg
    (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (y v : R3) {c : ℝ} (hc : 0 ≤ c) :
    seismoEMCurvedFinslerSpeed3D C h A y (c • v) =
      c * seismoEMCurvedFinslerSpeed3D C h A y v := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp [seismoEMCurvedFinslerSpeed3D_zero]
  · by_cases hv : v = 0
    · subst hv; simp [seismoEMCurvedFinslerSpeed3D_zero]
    · unfold seismoEMCurvedFinslerSpeed3D
      have hdir : (‖c • v‖⁻¹ : ℝ) • (c • v) = (‖v‖⁻¹ : ℝ) • v := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, mul_inv, smul_smul]
        congr 1; field_simp [hc_pos.ne']
      rw [hdir, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos, real_inner_smul_right]
      ring

/-- **Exact 4-Way Unification Bridge Theorem:**
`seismoEMCurvedFinslerDist3D Ω C h A p q` unifies all four curved-ray variational distances:
1. `h = 0`: equals `qPRandersFinslerDist3D Ω C A p q` (Rung 19);
2. `h = 0, A = 0`: equals `qPFinslerDist3D Ω C p q` (Rung 18);
3. `C = 0`: equals `randersBoundaryDist3D Ω (1 + h) A p q` (Rungs 5–14, any `h : AnisoMatR 3`!);
4. `C = 0, A = 0`: equals `riemDist Ω (1 + h) p q` (Rungs 1–4, 8–11)! -/
theorem seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
    (Ω : Set R3) (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (p q : R3) :
    seismoEMCurvedFinslerDist3D Ω C 0 A p q = qPRandersFinslerDist3D Ω C A p q ∧
    seismoEMCurvedFinslerDist3D Ω C 0 0 p q = qPFinslerDist3D Ω C p q ∧
    seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) h A p q =
      randersBoundaryDist3D Ω
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) A p q ∧
    seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) h 0 p q =
      riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) p q := by
  have h1 : ∀ B : R3 → R3,
      seismoEMCurvedFinslerDist3D Ω C 0 B p q = qPRandersFinslerDist3D Ω C B p q := fun B => by
    have hspd : ∀ y v : R3,
        seismoEMCurvedFinslerSpeed3D C 0 B y v = qPRandersFinslerSpeed3D C B y v := fun y v => by
      unfold seismoEMCurvedFinslerSpeed3D qPRandersFinslerSpeed3D qPFinslerSpeed3D rayDirQuad
      simp
    have hact : ∀ γ : ℝ → R3,
        seismoEMCurvedFinslerCurveAction3D C 0 B γ 0 1 =
          qPRandersFinslerCurveAction3D C B γ 0 1 := fun γ =>
      intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
    unfold seismoEMCurvedFinslerDist3D qPRandersFinslerDist3D
    congr 1; ext L
    exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ)⟩,
      fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ).symm⟩⟩
  have h2 : seismoEMCurvedFinslerDist3D Ω C 0 0 p q = qPFinslerDist3D Ω C p q := by
    rw [h1 0, (qPRandersFinslerDist3D_unification_bridges Ω C (fun _ => 0)
      (fun _ => by norm_num) 0 p q).1]
  have h3 : ∀ B : R3 → R3,
      seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) h B p q =
        randersBoundaryDist3D Ω
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) B p q := fun B => by
    have hspd : ∀ y v : R3,
        seismoEMCurvedFinslerSpeed3D (fun _ _ _ _ _ => 0) h B y v =
          randersSpeed3D (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) B y v := fun y v => by
      by_cases hv : v = 0
      · subst hv; simp [seismoEMCurvedFinslerSpeed3D_zero, randersSpeed3D, riemSpeed]
      · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
        unfold seismoEMCurvedFinslerSpeed3D randersSpeed3D riemSpeed rayDirQuad
        congr 1
        have hQ0 : longitudinalQuarticPt3D ((fun _ _ _ _ _ => (0 : ℝ)) y)
            ((‖v‖⁻¹ : ℝ) • v) = 0 := by
          unfold longitudinalQuarticPt3D; simp
        rw [hQ0, add_zero]
        have hdot : dotProduct v.ofLp
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) + h y).mulVec v.ofLp) =
            ‖v‖ ^ 2 * (1 + dotProduct (((‖v‖⁻¹ : ℝ) • v).ofLp)
              ((h y).mulVec (((‖v‖⁻¹ : ℝ) • v).ofLp))) := by
          have hof : (((‖v‖⁻¹ : ℝ) • v).ofLp) = (‖v‖⁻¹ : ℝ) • v.ofLp := rfl
          rw [hof, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
            dotProduct_self_eq_norm_sq_3D, Matrix.mulVec_smul, dotProduct_smul,
            smul_dotProduct, smul_eq_mul, smul_eq_mul]
          field_simp [hv_pos.ne']
        rw [hdot, Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg v)]
    have hact : ∀ γ : ℝ → R3,
        seismoEMCurvedFinslerCurveAction3D (fun _ _ _ _ _ => 0) h B γ 0 1 =
          randersCurveAction3D
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) B γ 0 1 := fun γ =>
      intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
    unfold seismoEMCurvedFinslerDist3D randersBoundaryDist3D
    congr 1; ext L
    exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ)⟩,
      fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ).symm⟩⟩
  have h4 : seismoEMCurvedFinslerDist3D Ω (fun _ _ _ _ _ => 0) h 0 p q =
      riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) p q := by
    rw [h3 0, randersBoundaryDist3D_zero_eq_riemDist]
  exact ⟨h1 A, h2, h3 A, h4⟩

/-- Near-flat / near-isotropic comparability of `seismoEMCurvedFinslerSpeed3D` (`ε ≤ 1 / 8`):
whenever `|uᵀ h(y) u| ≤ ε`, `|Q_C(y, u)| ≤ ε` (`‖u‖ = 1`), and `‖A y‖ ≤ ε` (`ε ≤ 1 / 8`),
`(1 / 2) * ‖v‖ ≤ seismoEMCurvedFinslerSpeed3D C h A y v ≤ (√(1 + 2 * ε) + ε) * ‖v‖`! -/
lemma seismoEMCurvedFinslerSpeed3D_comparability {ε : ℝ} (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (y v : R3) :
    (1 / 2 : ℝ) * ‖v‖ ≤ seismoEMCurvedFinslerSpeed3D C h A y v ∧
    seismoEMCurvedFinslerSpeed3D C h A y v ≤ (Real.sqrt (1 + 2 * ε) + ε) * ‖v‖ := by
  by_cases hv : v = 0
  · subst hv; simp [seismoEMCurvedFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u := (‖v‖⁻¹ : ℝ) • v
    have hu : ‖u‖ = 1 := by
      dsimp only [u]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hh_u : |rayDirQuad u h y| ≤ ε := by
      unfold rayDirQuad
      have hb := hh_op y u u
      rwa [hu, mul_one, mul_one] at hb
    obtain ⟨hhl, hhh⟩ := abs_le.mp hh_u
    obtain ⟨hQl, hQh⟩ := abs_le.mp (hQ_bd y u hu)
    have hAv : |⟪A y, v⟫| ≤ ε * ‖v‖ :=
      (abs_real_inner_le_norm (A y) v).trans
        (mul_le_mul_of_nonneg_right (hA_bd y) hv_pos.le)
    obtain ⟨hAl, hAh⟩ := abs_le.mp hAv
    have hrt_lo : (3 / 4 : ℝ) ≤
        Real.sqrt (1 + rayDirQuad u h y + longitudinalQuarticPt3D (C y) u) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hrt_hi : Real.sqrt (1 + rayDirQuad u h y + longitudinalQuarticPt3D (C y) u) ≤
        Real.sqrt (1 + 2 * ε) :=
      Real.sqrt_le_sqrt (by linarith)
    have hεv : ε * ‖v‖ ≤ (1 / 8 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hε_le hv_pos.le
    have hlo_m : (3 / 4 : ℝ) * ‖v‖ ≤
        ‖v‖ * Real.sqrt (1 + rayDirQuad u h y + longitudinalQuarticPt3D (C y) u) := by
      rw [mul_comm (3 / 4 : ℝ) ‖v‖]
      exact mul_le_mul_of_nonneg_left hrt_lo hv_pos.le
    have hhi_m : ‖v‖ * Real.sqrt (1 + rayDirQuad u h y + longitudinalQuarticPt3D (C y) u) ≤
        Real.sqrt (1 + 2 * ε) * ‖v‖ := by
      rw [mul_comm (Real.sqrt (1 + 2 * ε)) ‖v‖]
      exact mul_le_mul_of_nonneg_left hrt_hi hv_pos.le
    unfold seismoEMCurvedFinslerSpeed3D
    exact ⟨by linarith, by linarith⟩

lemma continuous_seismoEMCurvedFinslerSpeed3D_along_curve
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => seismoEMCurvedFinslerSpeed3D C h A (γ t) (deriv γ t)) := by
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have hγ_cont : Continuous γ := hγ.continuous
  have hA_term : Continuous (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) := by
    have heq : (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) =
        fun t => ∑ k : Fin 3, A (γ t) k * deriv γ t k :=
      funext fun t => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp hγ_cont).mul
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
  have hmain_cont : Continuous (fun t : ℝ =>
      ‖deriv γ t‖ * Real.sqrt (1 + rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) h (γ t) +
        longitudinalQuarticPt3D (C (γ t)) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t))) := by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hd0 : deriv γ t₀ = 0
    · rw [Metric.continuousAt_iff]
      intro δ hδ
      have hpos_K : 0 < Real.sqrt (1 + 2 * ε) + 1 := by positivity
      have hnd_at : ContinuousAt (fun t : ℝ => ‖deriv γ t‖) t₀ := hd_cont.norm.continuousAt
      rw [Metric.continuousAt_iff] at hnd_at
      obtain ⟨η, hη_pos, hη⟩ := hnd_at (δ / (Real.sqrt (1 + 2 * ε) + 1)) (div_pos hδ hpos_K)
      refine ⟨η, hη_pos, fun t ht => ?_⟩
      have hnt := hη ht
      rw [Real.dist_eq, hd0, norm_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at hnt
      have hcomp0 := seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd
        (A := 0) (fun _ => by simpa using hε_nn) (γ t) (deriv γ t)
      unfold seismoEMCurvedFinslerSpeed3D at hcomp0
      simp only [Pi.zero_apply, inner_zero_left, add_zero] at hcomp0
      have h0_at : ‖deriv γ t₀‖ * Real.sqrt
          (1 + rayDirQuad ((‖deriv γ t₀‖⁻¹ : ℝ) • deriv γ t₀) h (γ t₀) +
            longitudinalQuarticPt3D (C (γ t₀)) ((‖deriv γ t₀‖⁻¹ : ℝ) • deriv γ t₀)) = 0 := by
        rw [hd0, norm_zero, zero_mul]
      have hnn_t : 0 ≤ ‖deriv γ t‖ * Real.sqrt
          (1 + rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) h (γ t) +
            longitudinalQuarticPt3D (C (γ t)) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t)) :=
        mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)
      rw [Real.dist_eq, h0_at, sub_zero, abs_of_nonneg hnn_t]
      calc ‖deriv γ t‖ * Real.sqrt
              (1 + rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) h (γ t) +
                longitudinalQuarticPt3D (C (γ t)) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t))
          ≤ (Real.sqrt (1 + 2 * ε) + ε) * ‖deriv γ t‖ := hcomp0.2
        _ ≤ (Real.sqrt (1 + 2 * ε) + 1) * ‖deriv γ t‖ :=
            mul_le_mul_of_nonneg_right (by linarith only [hε_le]) (norm_nonneg _)
        _ < (Real.sqrt (1 + 2 * ε) + 1) * (δ / (Real.sqrt (1 + 2 * ε) + 1)) :=
            mul_lt_mul_of_pos_left hnt hpos_K
        _ = δ := mul_div_cancel₀ δ hpos_K.ne'
    · have hnorm_ne : ‖deriv γ t₀‖ ≠ 0 := norm_ne_zero_iff.mpr hd0
      have hu_at : ContinuousAt (fun t : ℝ => (‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) t₀ :=
        (hd_cont.norm.continuousAt.inv₀ hnorm_ne).smul hd_cont.continuousAt
      have hcoord : ∀ m : Fin 3,
          ContinuousAt (fun t : ℝ => ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) m) t₀ :=
        fun m => (EuclideanSpace.proj m : R3 →L[ℝ] ℝ).continuous.continuousAt.comp hu_at
      have hsum3 : ∀ (g : Fin 3 → ℝ → ℝ),
          (∀ m : Fin 3, ContinuousAt (g m) t₀) →
          ContinuousAt (fun t : ℝ => ∑ m : Fin 3, g m t) t₀ := fun g hg => by
        have h3 : (fun t : ℝ => ∑ m : Fin 3, g m t) = fun t => (g 0 t + g 1 t) + g 2 t :=
          funext fun t => Fin.sum_univ_three (fun m => g m t)
        rw [h3]; exact ((hg 0).add (hg 1)).add (hg 2)
      have hh_at : ContinuousAt
          (fun t : ℝ => rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) h (γ t)) t₀ := by
        have heq : (fun t : ℝ => rayDirQuad ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) h (γ t)) =
            fun t => ∑ i : Fin 3, ∑ j : Fin 3,
              (((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) i * h (γ t) i j) *
                ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t) j :=
          funext fun t => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
        rw [heq]
        refine hsum3 _ fun i => hsum3 _ fun j => ?_
        exact ((hcoord i).mul ((hh_cont i j).continuousAt.comp hγ_cont.continuousAt)).mul (hcoord j)
      have hQ_at : ContinuousAt
          (fun t : ℝ => longitudinalQuarticPt3D (C (γ t)) ((‖deriv γ t‖⁻¹ : ℝ) • deriv γ t))
          t₀ := by
        unfold longitudinalQuarticPt3D
        refine hsum3 _ fun i => hsum3 _ fun j => hsum3 _ fun k => hsum3 _ fun l => ?_
        exact (((((hC_cont i j k l).continuousAt.comp hγ_cont.continuousAt).mul
          (hcoord i)).mul (hcoord j)).mul (hcoord k)).mul (hcoord l)
      exact hd_cont.norm.continuousAt.mul
        (Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.add hh_at).add hQ_at))
  unfold seismoEMCurvedFinslerSpeed3D
  exact hmain_cont.add hA_term

/-- **Exact Variational Curved-Ray Invariance of `seismoEMCurvedFinslerDist3D` Under Arbitrary
6-Parameter Non-Cauchy Skew-Hooke Perturbations:** -/
theorem seismoEMCurvedFinslerDist3D_skewHooke4_invariance
    (Ω : Set R3) (C H : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (p q : R3) :
    (∀ (γ : ℝ → R3) (a b : ℝ),
      seismoEMCurvedFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) h A γ a b =
        seismoEMCurvedFinslerCurveAction3D C h A γ a b) ∧
    seismoEMCurvedFinslerDist3D Ω
        (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) h A p q =
      seismoEMCurvedFinslerDist3D Ω C h A p q := by
  have hspd : ∀ y v : R3,
      seismoEMCurvedFinslerSpeed3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) h A y v =
        seismoEMCurvedFinslerSpeed3D C h A y v := fun y v => by
    unfold seismoEMCurvedFinslerSpeed3D
    congr 1; congr 2
    have hlin : longitudinalQuarticPt3D
        (fun i j k l => C y i j k l + skewHooke4Pt3D (H y) i j k l) ((‖v‖⁻¹ : ℝ) • v) =
        longitudinalQuarticPt3D (C y) ((‖v‖⁻¹ : ℝ) • v) +
          longitudinalQuarticPt3D (skewHooke4Pt3D (H y)) ((‖v‖⁻¹ : ℝ) • v) := by
      unfold longitudinalQuarticPt3D; simp only [Fin.sum_univ_three]; ring
    rw [hlin, (longitudinalQuarticPt3D_skewHooke4_eq_zero _ _).1, add_zero]
  have hact : ∀ (γ : ℝ → R3) (a b : ℝ),
      seismoEMCurvedFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) h A γ a b =
        seismoEMCurvedFinslerCurveAction3D C h A γ a b := fun γ a b =>
    intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
  refine ⟨hact, ?_⟩
  unfold seismoEMCurvedFinslerDist3D
  congr 1; ext L
  exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1)⟩,
    fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1).symm⟩⟩

/-- **Exact 30-Parameter Seismo-EM Curved-Ray Action Additivity Under `C¹` Hermite-Cubic
Gluing:** -/
theorem seismoEMCurvedFinslerCurveAction3D_smoothCubicConcat3D
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ₁ γ₂ : ℝ → R3} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    seismoEMCurvedFinslerCurveAction3D C h A (smoothCubicConcat3D γ₁ γ₂) 0 1 =
      seismoEMCurvedFinslerCurveAction3D C h A γ₁ 0 1 +
        seismoEMCurvedFinslerCurveAction3D C h A γ₂ 0 1 := by
  let Γ := smoothCubicConcat3D γ₁ γ₂
  have hΓ_cd : ContDiff ℝ 1 Γ := contDiff_smoothCubicConcat3D hγ₁ hγ₂ hjoin
  have hΓ_deriv : ∀ t : ℝ, deriv Γ t = smoothCubicConcatDeriv3D γ₁ γ₂ t :=
    fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  have hcont_Γ := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
    hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hΓ_cd
  let F₁ : ℝ → ℝ := fun u => seismoEMCurvedFinslerSpeed3D C h A (γ₁ u) (deriv γ₁ u)
  let F₂ : ℝ → ℝ := fun u => seismoEMCurvedFinslerSpeed3D C h A (γ₂ u) (deriv γ₂ u)
  have hF₁_cont : Continuous F₁ := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
    hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hγ₁
  have hF₂_cont : Continuous F₂ := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
    hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hγ₂
  unfold seismoEMCurvedFinslerCurveAction3D
  change ∫ t in (0 : ℝ)..1, seismoEMCurvedFinslerSpeed3D C h A (Γ t) (deriv Γ t) =
    (∫ u in (0 : ℝ)..1, F₁ u) + ∫ u in (0 : ℝ)..1, F₂ u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_Γ.intervalIntegrable 0 (1 / 2)) (hcont_Γ.intervalIntegrable (1 / 2) 1)]
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  have hhalf1 : (∫ t in (0 : ℝ)..(1 / 2), seismoEMCurvedFinslerSpeed3D C h A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₁ u := by
    have hcongr : Set.EqOn (fun t : ℝ => seismoEMCurvedFinslerSpeed3D C h A (Γ t) (deriv Γ t))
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
        have h1 := hermiteCubicDeriv_nonneg (u := 2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        linarith
      rw [hG, hD, seismoEMCurvedFinslerSpeed3D_smul_nonneg C h A _ _ hnn, mul_comm]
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
  have hhalf2 : (∫ t in (1 / 2 : ℝ)..1, seismoEMCurvedFinslerSpeed3D C h A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₂ u := by
    have hcongr : Set.EqOn (fun t : ℝ => seismoEMCurvedFinslerSpeed3D C h A (Γ t) (deriv Γ t))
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
          seismoEMCurvedFinslerSpeed3D_zero]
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
            ⟨by linarith [ht.1], by linarith [ht.2]⟩
          linarith
        rw [hG, hD, seismoEMCurvedFinslerSpeed3D_smul_nonneg C h A _ _ hnn, mul_comm]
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

/-- **Directed Asymmetric 30-Parameter Seismo-EM Curved-Ray Triangle Inequality (`ε ≤ 1 / 8`):** -/
theorem seismoEMCurvedFinslerDist3D_triangle
    {Ω : Set R3} {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q r : R3}
    (hpq : ∃ γ₁ : ℝ → R3, AdmissibleCurve Ω p q γ₁)
    (hqr : ∃ γ₂ : ℝ → R3, AdmissibleCurve Ω q r γ₂) :
    seismoEMCurvedFinslerDist3D Ω C h A p r ≤
      seismoEMCurvedFinslerDist3D Ω C h A p q + seismoEMCurvedFinslerDist3D Ω C h A q r := by
  let S_act : R3 → R3 → Set ℝ := fun a b =>
    {L : ℝ | ∃ γ : ℝ → R3,
      AdmissibleCurve Ω a b γ ∧ L = seismoEMCurvedFinslerCurveAction3D C h A γ 0 1}
  have hbdd : ∀ a b : R3, BddBelow (S_act a b) := fun a b =>
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      have h1 := (seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd hA_bd
        (γ t) (deriv γ t)).1
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖deriv γ t‖ := by positivity
      linarith⟩
  rcases hpq with ⟨γ₁₀, hγ₁₀⟩
  rcases hqr with ⟨γ₂₀, hγ₂₀⟩
  have hne_pq : (S_act p q).Nonempty := ⟨_, γ₁₀, hγ₁₀, rfl⟩
  have hne_qr : (S_act q r).Nonempty := ⟨_, γ₂₀, hγ₂₀, rfl⟩
  have hpair : ∀ L₁ ∈ S_act p q, ∀ L₂ ∈ S_act q r,
      seismoEMCurvedFinslerDist3D Ω C h A p r ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, h₁, rfl⟩ L₂ ⟨γ₂, h₂, rfl⟩
    apply csInf_le (hbdd p r)
    refine ⟨smoothCubicConcat3D γ₁ γ₂, admissibleCurve_smoothCubicConcat3D h₁ h₂, ?_⟩
    exact (seismoEMCurvedFinslerCurveAction3D_smoothCubicConcat3D hε_nn hε_le
      hC_cont hh_cont hA_cont hh_op hQ_bd
      h₁.2.2.2 h₂.2.2.2 (h₁.2.1.trans h₂.1.symm)).symm
  have hstep1 : ∀ L₂ ∈ S_act q r,
      seismoEMCurvedFinslerDist3D Ω C h A p r - L₂ ≤
        seismoEMCurvedFinslerDist3D Ω C h A p q := fun L₂ hL₂ =>
    le_csInf hne_pq fun L₁ hL₁ => sub_le_iff_le_add.mpr (hpair L₁ hL₁ L₂ hL₂)
  have hstep2 : seismoEMCurvedFinslerDist3D Ω C h A p r -
      seismoEMCurvedFinslerDist3D Ω C h A p q ≤
      seismoEMCurvedFinslerDist3D Ω C h A q r :=
    le_csInf hne_qr fun L₂ hL₂ => sub_le_comm.mp (hstep1 L₂ hL₂)
  linarith

/-- Straight-chord upper bounds on `seismoEMCurvedFinslerDist3D` over any convex domain `Ω`: -/
theorem seismoEMCurvedFinslerDist3D_le_chord_of_convex {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    seismoEMCurvedFinslerDist3D Ω C h A p q ≤
      seismoEMCurvedFinslerCurveAction3D C h A (straightChordCurve3D p q) 0 1 ∧
    seismoEMCurvedFinslerDist3D Ω C h A p q ≤ (Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖ := by
  let σ := straightChordCurve3D p q
  have hadm : AdmissibleCurve Ω p q σ := admissibleCurve_straightChordCurve3D hΩ hp hq
  have hbdd : BddBelow
      {L : ℝ | ∃ γ : ℝ → R3,
        AdmissibleCurve Ω p q γ ∧ L = seismoEMCurvedFinslerCurveAction3D C h A γ 0 1} :=
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      have h1 := (seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd hA_bd
        (γ t) (deriv γ t)).1
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖deriv γ t‖ := by positivity
      linarith⟩
  have hle_act : seismoEMCurvedFinslerDist3D Ω C h A p q ≤
      seismoEMCurvedFinslerCurveAction3D C h A σ 0 1 :=
    csInf_le hbdd ⟨σ, hadm, rfl⟩
  have hcont_tot := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
    hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hadm.2.2.2
  have hact_le : seismoEMCurvedFinslerCurveAction3D C h A σ 0 1 ≤
      (Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖ := by
    unfold seismoEMCurvedFinslerCurveAction3D
    calc (∫ t in (0 : ℝ)..1, seismoEMCurvedFinslerSpeed3D C h A (σ t) (deriv σ t))
        ≤ ∫ _t in (0 : ℝ)..1, ((Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_tot.intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
          have hc := (seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd hA_bd
            (σ t) (deriv σ t)).2
          have hd : deriv σ t = q - p := (hasDerivAt_straightChordCurve3D p q t).deriv
          exact hc.trans_eq (by rw [hd])
      _ = (Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖ := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
  exact ⟨hle_act, hle_act.trans hact_le⟩

/-- **Scale-Free `(√(1 + 2 * ε) + ε)` Two-Endpoint Lipschitz Continuity of
`seismoEMCurvedFinslerDist3D` (`ε ≤ 1 / 8`):** -/
theorem abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p p' q q' : R3} (hp : p ∈ Ω) (hp' : p' ∈ Ω) (hq : q ∈ Ω) (hq' : q' ∈ Ω) :
    |seismoEMCurvedFinslerDist3D Ω C h A p q - seismoEMCurvedFinslerDist3D Ω C h A p' q'| ≤
      (Real.sqrt (1 + 2 * ε) + ε) * (‖p - p'‖ + ‖q - q'‖) := by
  have hadm : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ :=
    fun a ha b hb => ⟨straightChordCurve3D a b, admissibleCurve_straightChordCurve3D hΩ ha hb⟩
  have ht1 := seismoEMCurvedFinslerDist3D_triangle hε_nn hε_le hC_cont hh_cont hA_cont
    hh_op hQ_bd hA_bd (hadm p hp p' hp') (hadm p' hp' q hq)
  have ht2 := seismoEMCurvedFinslerDist3D_triangle hε_nn hε_le hC_cont hh_cont hA_cont
    hh_op hQ_bd hA_bd (hadm p' hp' q' hq') (hadm q' hq' q hq)
  have ht3 := seismoEMCurvedFinslerDist3D_triangle hε_nn hε_le hC_cont hh_cont hA_cont
    hh_op hQ_bd hA_bd (hadm p' hp' p hp) (hadm p hp q' hq')
  have ht4 := seismoEMCurvedFinslerDist3D_triangle hε_nn hε_le hC_cont hh_cont hA_cont
    hh_op hQ_bd hA_bd (hadm p hp q hq) (hadm q hq q' hq')
  have h_pp' := (seismoEMCurvedFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hh_cont hA_cont hh_op hQ_bd hA_bd hp hp').2
  have h_p'p := (seismoEMCurvedFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hh_cont hA_cont hh_op hQ_bd hA_bd hp' hp).2
  have h_q'q := (seismoEMCurvedFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hh_cont hA_cont hh_op hQ_bd hA_bd hq' hq).2
  have h_qq' := (seismoEMCurvedFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hh_cont hA_cont hh_op hQ_bd hA_bd hq hq').2
  rw [norm_sub_rev] at h_pp' h_qq'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Bidirectional Finite Sensor-Array (`Fin M_- × Fin M_+`) to Continuous Disjoint-Patch Transfer
for 30-Parameter `seismoEMCurvedFinslerDist3D`:** -/
theorem discrete_array_to_disjoint_patch_seismoEMCurvedFinslerDist3D
    {M_minus M_plus : ℕ} {R_Ω η_cap ε h_minus h_plus δ_clock : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {θ₀ : R3}
    {C₁ C₂ : HookeField3D} {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hh₁_cont : ∀ i j : Fin 3, Continuous (fun z => h₁ z i j))
    (hh₂_cont : ∀ i j : Fin 3, Continuous (fun z => h₂ z i j))
    (hA₁_cont : ∀ k : Fin 3, Continuous (fun z => A₁ z k))
    (hA₂_cont : ∀ k : Fin 3, Continuous (fun z => A₂ z k))
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε)
    (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hfwd_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
          (P_minus i) (Q_plus j) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
          (P_minus i) (Q_plus j)| ≤ δ_clock)
    (hrev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁
          (Q_plus j) (P_minus i) -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂
          (Q_plus j) (P_minus i)| ≤ δ_clock) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let δ_cont := δ_clock + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ p q -
        seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ p q| ≤ δ_cont ∧
      |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ q p -
        seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ q p| ≤ δ_cont := by
  intro Ω δ_cont p hp q hq
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hpΩ : p ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp.1
  have hqΩ : q ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq.1
  obtain ⟨i, hi⟩ := hP_mesh p hp
  obtain ⟨j, hj⟩ := hQ_mesh q hq
  have hL_nn : 0 ≤ Real.sqrt (1 + 2 * ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hmesh : (Real.sqrt (1 + 2 * ε) + ε) * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤
      (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus) :=
    mul_le_mul_of_nonneg_left (add_le_add hi hj) hL_nn
  have hmesh_rev : (Real.sqrt (1 + 2 * ε) + ε) * (‖q - Q_plus j‖ + ‖p - P_minus i‖) ≤
      (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus) := by linarith
  refine ⟨?_, ?_⟩
  · have hlip1 := abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₁_cont hh₁_cont hA₁_cont hh₁_op hQ₁_bd hA₁_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hlip2 := abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₂_cont hh₂_cont hA₂_cont hh₂_op hQ₂_bd hA₂_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hmid := hfwd_disc i j
    set d1 := seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ p q
    set d1_ij := seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (P_minus i) (Q_plus j)
    set d2 := seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ p q
    set d2_ij := seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (P_minus i) (Q_plus j)
    have htri : |d1 - d2| ≤ |d1 - d1_ij| + |d1_ij - d2_ij| + |d2 - d2_ij| := by
      have hdecomp : d1 - d2 = (d1 - d1_ij) + (d1_ij - d2_ij) - (d2 - d2_ij) := by ring
      rw [hdecomp]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [δ_cont]; linarith
  · have hlip1 := abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₁_cont hh₁_cont hA₁_cont hh₁_op hQ₁_bd hA₁_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hlip2 := abs_seismoEMCurvedFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₂_cont hh₂_cont hA₂_cont hh₂_op hQ₂_bd hA₂_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hmid := hrev_disc i j
    set d1 := seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ q p
    set d1_ji := seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (Q_plus j) (P_minus i)
    set d2 := seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ q p
    set d2_ji := seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (Q_plus j) (P_minus i)
    have htri : |d1 - d2| ≤ |d1 - d1_ji| + |d1_ji - d2_ji| + |d2 - d2_ji| := by
      have hdecomp : d1 - d2 = (d1 - d1_ji) + (d1_ji - d2_ji) - (d2 - d2_ji) := by ring
      rw [hdecomp]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [δ_cont]; linarith
/-! ## Section 2: Joint 4th+2nd+1st-Order Legendre-Free Angular Curvature Damping Sub-Eikonal
    Calibration & Background-Subtracted 3-Channel X-Ray Decoupling -/

/-- Two-factor unit-sphere Lipschitz bound for `3 × 3` quadratic forms `θᵀ H θ`:
whenever `|H i j| ≤ ε_h` across all `9` entries and `‖θ‖ = ‖θ'‖ = 1`,
`|dotProduct θ.ofLp (H.mulVec θ.ofLp) - dotProduct θ'.ofLp (H.mulVec θ'.ofLp)|
  ≤ 18 * ε_h * ‖θ - θ'‖`. -/
theorem abs_rayDirQuad_unit_dir_sub_le {H : Matrix (Fin 3) (Fin 3) ℝ} {ε_h : ℝ}
    (hH_bd : ∀ i j : Fin 3, |H i j| ≤ ε_h)
    {θ θ' : R3} (hθ : ‖θ‖ = 1) (hθ' : ‖θ'‖ = 1) :
    |dotProduct θ.ofLp (H.mulVec θ.ofLp) - dotProduct θ'.ofLp (H.mulVec θ'.ofLp)| ≤
      18 * ε_h * ‖θ - θ'‖ := by
  have hc_le1 : ∀ (v : R3) (hv : ‖v‖ = 1) (m : Fin 3), |v m| ≤ 1 := fun v hv m => by
    have h := abs_apply_le_norm_R3 v m; rwa [hv] at h
  have hdiff_le : ∀ m : Fin 3, |θ m - θ' m| ≤ ‖θ - θ'‖ := fun m => by
    simpa using abs_apply_le_norm_R3 (θ - θ') m
  have hε_nn : 0 ≤ ε_h := (abs_nonneg (H 0 0)).trans (hH_bd 0 0)
  have hterm : ∀ i j : Fin 3,
      |H i j * (θ i * θ j - θ' i * θ' j)| ≤ 2 * ε_h * ‖θ - θ'‖ := fun i j => by
    have htele : θ i * θ j - θ' i * θ' j =
        (θ i - θ' i) * θ j + θ' i * (θ j - θ' j) := by ring
    have h1 : |(θ i - θ' i) * θ j| ≤ ‖θ - θ'‖ := by
      rw [abs_mul]
      calc |θ i - θ' i| * |θ j|
          ≤ ‖θ - θ'‖ * 1 :=
            mul_le_mul (hdiff_le i) (hc_le1 θ hθ j) (abs_nonneg _) (norm_nonneg _)
        _ = ‖θ - θ'‖ := mul_one _
    have h2 : |θ' i * (θ j - θ' j)| ≤ ‖θ - θ'‖ := by
      rw [abs_mul]
      calc |θ' i| * |θ j - θ' j|
          ≤ 1 * ‖θ - θ'‖ :=
            mul_le_mul (hc_le1 θ' hθ' i) (hdiff_le j) (abs_nonneg _) zero_le_one
        _ = ‖θ - θ'‖ := one_mul _
    have hsum2 : |θ i * θ j - θ' i * θ' j| ≤ 2 * ‖θ - θ'‖ := by
      rw [htele]
      calc |(θ i - θ' i) * θ j + θ' i * (θ j - θ' j)|
          ≤ |(θ i - θ' i) * θ j| + |θ' i * (θ j - θ' j)| := abs_add_le _ _
        _ ≤ ‖θ - θ'‖ + ‖θ - θ'‖ := add_le_add h1 h2
        _ = 2 * ‖θ - θ'‖ := by ring
    rw [abs_mul]
    calc |H i j| * |θ i * θ j - θ' i * θ' j|
        ≤ ε_h * (2 * ‖θ - θ'‖) := mul_le_mul (hH_bd i j) hsum2 (abs_nonneg _) hε_nn
      _ = 2 * ε_h * ‖θ - θ'‖ := by ring
  have hrew : dotProduct θ.ofLp (H.mulVec θ.ofLp) - dotProduct θ'.ofLp (H.mulVec θ'.ofLp) =
      ∑ i : Fin 3, ∑ j : Fin 3, H i j * (θ i * θ j - θ' i * θ' j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  calc |∑ i : Fin 3, ∑ j : Fin 3, H i j * (θ i * θ j - θ' i * θ' j)|
      ≤ ∑ i : Fin 3, ∑ j : Fin 3, |H i j * (θ i * θ j - θ' i * θ' j)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (2 * ε_h * ‖θ - θ'‖) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = 18 * ε_h * ‖θ - θ'‖ := by simp; ring

/-- **Joint 4th+2nd-Order Legendre-Free Angular Curvature Damping Sub-Eikonal Inequality on `S²`:**
For any unit reference ray direction `‖θ‖ = 1`, perpendicular transverse gradient `⟪θ, w_perp⟫ = 0`
(`‖w_perp‖ ≤ M_w * ε`), `3 × 3` matrix `H` (`|H i j| ≤ K_h * ε`, `|vᵀ H v| ≤ ε` on `S²`), and
`4`-tensor `T` (`|T i j k l| ≤ K_C * ε`, `|Q_T(v)| ≤ ε` on `S²`) with `0 ≤ ε ≤ 1 / 8`, **every**
unit tangent vector `u ∈ S²` (`‖u‖ = 1`) satisfies:
`⟪(1 + (θᵀ H θ + Q_T(θ)) / 2) • θ + w_perp, u⟫
  ≤ (1 + (2 + 2 * (9 * K_h + 162 * K_C + M_w)²) * ε²) * √(1 + uᵀ H u + Q_T(u))`
with **zero smallness restriction** on `(9 * K_h + 162 * K_C + M_w) * ε`! -/
theorem seismoEM_angular_damping_subEikonal_unit_3D {θ w_perp : R3} (hθ : ‖θ‖ = 1)
    (horth_w : ⟪θ, w_perp⟫ = 0)
    {ε K_h K_C M_w : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (_hKh_nn : 0 ≤ K_h) (_hKC_nn : 0 ≤ K_C) (hMw_nn : 0 ≤ M_w)
    (hw_norm : ‖w_perp‖ ≤ M_w * ε)
    {H : Matrix (Fin 3) (Fin 3) ℝ} {T : Tensor4Pt3D}
    (hH_bd : ∀ i j : Fin 3, |H i j| ≤ K_h * ε)
    (hH_op : ∀ v : R3, ‖v‖ = 1 → |dotProduct v.ofLp (H.mulVec v.ofLp)| ≤ ε)
    (hT_bd : ∀ i j k l : Fin 3, |T i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ v : R3, ‖v‖ = 1 → |longitudinalQuarticPt3D T v| ≤ ε)
    {u : R3} (hu : ‖u‖ = 1) :
    ⟪(1 + (dotProduct θ.ofLp (H.mulVec θ.ofLp) +
        longitudinalQuarticPt3D T θ) / 2) • θ + w_perp, u⟫ ≤
      (1 + (2 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2) *
        Real.sqrt (1 + dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u) := by
  set q₀ := dotProduct θ.ofLp (H.mulVec θ.ofLp) + longitudinalQuarticPt3D T θ
  set q_u := dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u
  set α := ⟪θ, u⟫
  set u_perp : R3 := u - α • θ
  set δ := ‖u - θ‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hδ_sq : δ ^ 2 = 2 * (1 - α) := by
    dsimp only [δ, α]
    rw [norm_sub_sq_real, hu, hθ, real_inner_comm u θ]
    ring
  have hu_perp_le : ‖u_perp‖ ≤ δ := by
    have h1 : ‖u_perp‖ ^ 2 = 1 - α ^ 2 := by
      dsimp only [u_perp]
      rw [norm_sub_sq_real, hu, real_inner_smul_right, real_inner_comm θ u,
        norm_smul, Real.norm_eq_abs, hθ, mul_one, sq_abs]
      change 1 ^ 2 - 2 * (α * α) + α ^ 2 = 1 - α ^ 2
      ring
    have hdiff : δ ^ 2 - ‖u_perp‖ ^ 2 = (1 - α) ^ 2 := by rw [hδ_sq, h1]; ring
    have hsq_le : ‖u_perp‖ ^ 2 ≤ δ ^ 2 := by linarith only [sq_nonneg (1 - α), hdiff]
    rw [← Real.sqrt_sq (norm_nonneg u_perp), ← Real.sqrt_sq hδ_nn]
    exact Real.sqrt_le_sqrt hsq_le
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
    have hα_eq : α = 1 - δ ^ 2 / 2 := by linarith only [hδ_sq]
    rw [inner_add_left, real_inner_smul_left]
    dsimp only [α] at hα_eq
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
    have hlo := (abs_le.mp hq0_abs).1
    linarith only [hlo, hε_le]
  have hdamp : -(1 + q₀ / 2) * (δ ^ 2 / 2) ≤ -(δ ^ 2 / 4) := by
    have h1 : (1 / 2 : ℝ) * (δ ^ 2 / 2) ≤ (1 + q₀ / 2) * (δ ^ 2 / 2) :=
      mul_le_mul_of_nonneg_right h1q0_ge (div_nonneg (sq_nonneg δ) (by norm_num))
    linarith only [h1]
  have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q_u) := by
    have hqu_lo := (abs_le.mp hqu_abs).1
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact Real.sqrt_le_sqrt (by linarith only [hqu_lo, hε_le])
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
      abs_of_nonneg (by positivity : 0 ≤ q_u ^ 2 / 4)] at habs_p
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
  have hsq_comp : (9 * K_h + 162 * K_C + M_w) * ε * δ - δ ^ 2 / 4 ≤
      (9 * K_h + 162 * K_C + M_w) ^ 2 * ε ^ 2 := by
    have h0 : 0 ≤ ((9 * K_h + 162 * K_C + M_w) * ε - δ / 2) ^ 2 := sq_nonneg _
    have h1 : ((9 * K_h + 162 * K_C + M_w) * ε - δ / 2) ^ 2 =
        (9 * K_h + 162 * K_C + M_w) ^ 2 * ε ^ 2 -
          (9 * K_h + 162 * K_C + M_w) * ε * δ + δ ^ 2 / 4 := by ring
    linarith only [h0, h1]
  have hadd_le_mul : (1 + (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2 ≤
      ((2 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2) * Real.sqrt (1 + q_u) := by
    have hA_nn : 0 ≤ (2 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2 := by positivity
    calc (1 + (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2
        = ((2 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2) * (1 / 2 : ℝ) := by ring
      _ ≤ ((2 + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2) * Real.sqrt (1 + q_u) :=
          mul_le_mul_of_nonneg_left hrt_ge hA_nn
  have hstep1 : ⟪(1 + q₀ / 2) • θ + w_perp, u⟫ ≤
      Real.sqrt (1 + q_u) + (1 + (9 * K_h + 162 * K_C + M_w) ^ 2) * ε ^ 2 := by
    rw [hlhs_eq]
    linarith only [hq_diff, hdamp, hwu, hqu_lin, hsq_comp]
  have hrew_rt : 1 + dotProduct u.ofLp (H.mulVec u.ofLp) + longitudinalQuarticPt3D T u =
      1 + q_u := by dsimp only [q_u]; ring
  rw [hrew_rt]
  linarith only [hstep1, hadd_le_mul]

/-- Universal 30-parameter ray-primitive calibration potential
`u_{θ}(y) = rayPrimitiveCalib3D θ R_Ω (conformalAniso3D (z ↦ θᵀ h(z) θ + Q_C(z, θ) + 2 ⟪θ, A z⟫))`,
whose directional derivative along unit `θ` equals `1 + (θᵀ h(y) θ + Q_C(y, θ)) / 2 + ⟪θ, A y⟫`. -/
noncomputable def seismoEMCalibPotential3D
    (θ : R3) (R_Ω : ℝ) (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) : R3 → ℝ :=
  rayPrimitiveCalib3D θ R_Ω
    (conformalAniso3D (fun z =>
      rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫))

private lemma contDiff_seismoEM_trace_field {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (θ : R3)
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h z i j))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k)) :
    ContDiff ℝ (1 : ℕ∞)
      (fun z => rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫) := by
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
  exact (hh.add hQ).add hA

private lemma rayDirQuad_conformal_seismoEM_eq {θ : R3} (hθ : ‖θ‖ = 1)
    (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) :
    rayDirQuad θ (conformalAniso3D (fun z =>
      rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫)) =
      fun z => rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫ := by
  funext z
  unfold rayDirQuad conformalAniso3D
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_eq_norm_sq_3D,
    hθ, one_pow, smul_eq_mul, mul_one]

/-- **Full 30-Parameter Legendre-Free Sub-Eikonal Calibration Bound on `closedBall 0 R_Ω`:**
For every `y ∈ closedBall 0 R_Ω` and **every** tangent vector `v ∈ ℝ³` (`0 ≤ ε ≤ 1 / 8`),
`fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v ≤
  (1 + (3 / 2) * (2 + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1))²) * ε²) *
    seismoEMCurvedFinslerSpeed3D C h A y v`! -/
theorem seismoEM_rayPrimitive_subEikonal_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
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
    let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
    fderiv ℝ (seismoEMCalibPotential3D θ R_Ω C h A) y v ≤
      (1 + (3 / 2 : ℝ) * C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by
  intro M_w C_sub
  by_cases hv : v = 0
  · subst hv; simp [seismoEMCurvedFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u_dir : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu_dir : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u_dir := by
      dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    let f_tr : R3 → ℝ := fun z =>
      rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
    have hf_cd : ContDiff ℝ (1 : ℕ∞) f_tr := contDiff_seismoEM_trace_field θ hC_cd hh_cd hA_cd
    let h_eff : AnisoMatR 3 := conformalAniso3D f_tr
    have hheff_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_eff z i j) :=
      contDiff_conformalAniso3D hf_cd
    have hQ_eq : rayDirQuad θ h_eff = f_tr := rayDirQuad_conformal_seismoEM_eq hθ C h A
    set U := seismoEMCalibPotential3D θ R_Ω C h A
    set grad_u : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ U y)
    have hriesz : ∀ w : R3, ⟪grad_u, w⟫ = fderiv ℝ U y w := fun _ =>
      InnerProductSpace.toDual_symm_apply
    set g_y : R3 := grad_u - A y
    set q₀ := rayDirQuad θ h y + longitudinalQuarticPt3D (C y) θ
    set w_perp : R3 := g_y - (1 + q₀ / 2) • θ
    have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
    have horth_w : ⟪θ, w_perp⟫ = 0 := by
      dsimp only [w_perp, g_y]
      have halong := fderiv_rayPrimitiveCalib3D_along hθ R_Ω hheff_cd y
      change fderiv ℝ U y θ = 1 + (1 / 2 : ℝ) * rayDirQuad θ h_eff y at halong
      rw [hQ_eq] at halong
      dsimp only [f_tr] at halong
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, hθ_sq, mul_one,
        real_inner_comm grad_u θ, hriesz θ, halong]
      dsimp only [q₀]; ring
    have hy_abs : |⟪θ, y⟫| ≤ R_Ω := by
      have hnorm : ‖y‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
      calc |⟪θ, y⟫| ≤ ‖θ‖ * ‖y‖ := abs_real_inner_le_norm θ y
        _ = ‖y‖ := by rw [hθ, one_mul]
        _ ≤ R_Ω := hnorm
    have hQ_eff_lip : ∀ z w : R3,
        |fderiv ℝ (rayDirQuad θ h_eff) z w| ≤ ((L_h + L_Q + 2 * L_A) * ε) * ‖w‖ := fun z w => by
      rw [hQ_eq]
      have hd_h : DifferentiableAt ℝ (rayDirQuad θ h) z := by
        have hcd : ContDiff ℝ (1 : ℕ∞) (rayDirQuad θ h) := by
          have heq : rayDirQuad θ h = fun y' => ∑ i : Fin 3, ∑ j : Fin 3,
              (θ i * h y' i j) * θ j :=
            funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec,
              Finset.mul_sum, mul_assoc]
          rw [heq]
          exact contDiff_finsetSum3D Finset.univ fun i _ =>
            contDiff_finsetSum3D Finset.univ fun j _ =>
              (contDiff_const.mul (hh_cd i j)).mul contDiff_const
        exact hcd.differentiable one_ne_zero z
      have hd_Q : DifferentiableAt ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z := by
        have hcd : ContDiff ℝ (1 : ℕ∞) (fun y' => longitudinalQuarticPt3D (C y') θ) :=
          contDiff_finsetSum3D Finset.univ fun i _ =>
            contDiff_finsetSum3D Finset.univ fun j _ =>
              contDiff_finsetSum3D Finset.univ fun k _ =>
                contDiff_finsetSum3D Finset.univ fun l _ =>
                  ((((hC_cd i j k l).mul contDiff_const).mul contDiff_const).mul
                    contDiff_const).mul contDiff_const
        exact hcd.differentiable one_ne_zero z
      have hd_A : DifferentiableAt ℝ (fun y' => ⟪θ, A y'⟫) z := by
        have hcd : ContDiff ℝ (1 : ℕ∞) (fun y' => ⟪θ, A y'⟫) := by
          have heq : (fun y' : R3 => ⟪θ, A y'⟫) = fun y' => ∑ k : Fin 3, θ k * A y' k :=
            funext fun _ => inner_R3_eq_sum _ _
          rw [heq]
          exact contDiff_finsetSum3D Finset.univ fun k _ => contDiff_const.mul (hA_cd k)
        exact hcd.differentiable one_ne_zero z
      have hd_2A : DifferentiableAt ℝ (fun y' => 2 * ⟪θ, A y'⟫) z := hd_A.const_mul 2
      have hd_hQ : DifferentiableAt ℝ
          ((rayDirQuad θ h) + (fun y' => longitudinalQuarticPt3D (C y') θ)) z := hd_h.add hd_Q
      change |fderiv ℝ (((rayDirQuad θ h) + (fun y' => longitudinalQuarticPt3D (C y') θ)) +
        (fun y' => 2 * ⟪θ, A y'⟫)) z w| ≤ _
      rw [fderiv_add hd_hQ hd_2A, add_apply, fderiv_add hd_h hd_Q, add_apply,
        fderiv_const_mul hd_A, smul_apply, smul_eq_mul]
      calc |(fderiv ℝ (rayDirQuad θ h) z w +
              fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w) +
              2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w|
          ≤ |fderiv ℝ (rayDirQuad θ h) z w +
              fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w| +
              |2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := abs_add_le _ _
        _ ≤ (|fderiv ℝ (rayDirQuad θ h) z w| +
              |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w|) +
              |2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := add_le_add (abs_add_le _ _) le_rfl
        _ = |fderiv ℝ (rayDirQuad θ h) z w| +
              |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w| +
              2 * |fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (L_h * ε) * ‖w‖ + (L_Q * ε) * ‖w‖ + 2 * ((L_A * ε) * ‖w‖) :=
            add_le_add (add_le_add (hh_lip z w) (hQ_lip z w))
              (mul_le_mul_of_nonneg_left (hA_lip z w) (by norm_num))
        _ = ((L_h + L_Q + 2 * L_A) * ε) * ‖w‖ := by ring
    have hMw_nn : 0 ≤ M_w := by
      dsimp only [M_w]
      exact add_nonneg
        (mul_nonneg hR_nn (add_nonneg (add_nonneg hLh_nn hLQ_nn)
          (mul_nonneg (by norm_num) hLA_nn))) zero_le_one
    have hw_norm : ‖w_perp‖ ≤ M_w * ε := by
      by_cases hw0 : ‖w_perp‖ = 0
      · rw [hw0]; exact mul_nonneg hMw_nn hε_nn
      · have hw_pos : 0 < ‖w_perp‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hw0)
        have hsq : ‖w_perp‖ ^ 2 = fderiv ℝ U y w_perp - ⟪A y, w_perp⟫ := by
          rw [← real_inner_self_eq_norm_sq]
          calc ⟪w_perp, w_perp⟫
              = ⟪(grad_u - A y) - (1 + q₀ / 2) • θ, w_perp⟫ := rfl
            _ = ⟪grad_u, w_perp⟫ - ⟪A y, w_perp⟫ - (1 + q₀ / 2) * ⟪θ, w_perp⟫ := by
                rw [inner_sub_left, inner_sub_left, real_inner_smul_left]
            _ = fderiv ℝ U y w_perp - ⟪A y, w_perp⟫ := by
                rw [horth_w, mul_zero, sub_zero, hriesz w_perp]
        have habs_u := abs_fderiv_rayPrimitiveCalib3D_perp_le hR_nn
          (mul_nonneg (add_nonneg (add_nonneg hLh_nn hLQ_nn)
            (mul_nonneg (by norm_num) hLA_nn)) hε_nn) hheff_cd hQ_eff_lip hy_abs horth_w
        change |fderiv ℝ U y w_perp| ≤ R_Ω * ((L_h + L_Q + 2 * L_A) * ε) * ‖w_perp‖ at habs_u
        have habs_A : |⟪A y, w_perp⟫| ≤ ε * ‖w_perp‖ :=
          (abs_real_inner_le_norm (A y) w_perp).trans
            (mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg _))
        have hle : ‖w_perp‖ ^ 2 ≤ (M_w * ε) * ‖w_perp‖ := by
          rw [hsq]
          calc fderiv ℝ U y w_perp - ⟪A y, w_perp⟫
              ≤ |fderiv ℝ U y w_perp| + |⟪A y, w_perp⟫| := by
                linarith only [le_abs_self (fderiv ℝ U y w_perp), neg_abs_le ⟪A y, w_perp⟫]
            _ ≤ (R_Ω * ((L_h + L_Q + 2 * L_A) * ε)) * ‖w_perp‖ + ε * ‖w_perp‖ :=
                add_le_add habs_u habs_A
            _ = (M_w * ε) * ‖w_perp‖ := by dsimp only [M_w]; ring
        have hmul : ‖w_perp‖ * ‖w_perp‖ ≤ (M_w * ε) * ‖w_perp‖ := by
          simpa only [sq] using hle
        exact le_of_mul_le_mul_right hmul hw_pos
    have hg_decomp : g_y = (1 + q₀ / 2) • θ + w_perp := by dsimp only [w_perp]; abel
    have hH_unit : ∀ u : R3, ‖u‖ = 1 → |dotProduct u.ofLp ((h y).mulVec u.ofLp)| ≤ ε :=
      fun u hu => by have hb := hh_op y u u; rwa [hu, mul_one, mul_one] at hb
    have hunit := seismoEM_angular_damping_subEikonal_unit_3D hθ horth_w hε_nn hε_le
      hKh_nn hKC_nn hMw_nn hw_norm (hh_bd y) hH_unit (hC_bd y) (hQ_bd y) hu_dir
    have hgy_le : fderiv ℝ U y v - ⟪A y, v⟫ ≤
        (1 + C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v := by
      have h1 : fderiv ℝ U y v - ⟪A y, v⟫ = ⟪g_y, v⟫ := by
        dsimp only [g_y]; rw [inner_sub_left, hriesz v]
      rw [h1, hg_decomp]
      calc ⟪(1 + q₀ / 2) • θ + w_perp, v⟫
          = ‖v‖ * ⟪(1 + q₀ / 2) • θ + w_perp, u_dir⟫ := by
            conv_lhs => rhs; rw [hv_eq]
            rw [real_inner_smul_right]
        _ ≤ ‖v‖ * ((1 + C_sub * ε ^ 2) *
              Real.sqrt (1 + dotProduct u_dir.ofLp ((h y).mulVec u_dir.ofLp) +
                longitudinalQuarticPt3D (C y) u_dir)) :=
            mul_le_mul_of_nonneg_left hunit hv_pos.le
        _ = (1 + C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v := by
            unfold seismoEMCurvedFinslerSpeed3D rayDirQuad; dsimp only [u_dir]
            simp only [Pi.zero_apply, inner_zero_left, add_zero]; ring
    have h0_lo := (seismoEMCurvedFinslerSpeed3D_comparability hε_nn hε_le hh_op hQ_bd
      (A := 0) (fun _ => by simpa using hε_nn) y v).1
    have hAv_abs : |⟪A y, v⟫| ≤ (1 / 8 : ℝ) * ‖v‖ :=
      (abs_real_inner_le_norm (A y) v).trans
        ((mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg v)).trans
          (mul_le_mul_of_nonneg_right hε_le (norm_nonneg v)))
    have h0_le_F : seismoEMCurvedFinslerSpeed3D C h 0 y v ≤
        (3 / 2 : ℝ) * seismoEMCurvedFinslerSpeed3D C h A y v := by
      have hsplit : seismoEMCurvedFinslerSpeed3D C h A y v =
          seismoEMCurvedFinslerSpeed3D C h 0 y v + ⟪A y, v⟫ := by
        unfold seismoEMCurvedFinslerSpeed3D; simp
      rw [hsplit]
      linarith only [(abs_le.mp hAv_abs).1, h0_lo, norm_nonneg v]
    have hCε_nn : 0 ≤ C_sub * ε ^ 2 :=
      mul_nonneg (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))) (sq_nonneg ε)
    have herr : (C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v ≤
        ((3 / 2 : ℝ) * C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by
      calc (C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h 0 y v
          ≤ (C_sub * ε ^ 2) * ((3 / 2 : ℝ) * seismoEMCurvedFinslerSpeed3D C h A y v) :=
            mul_le_mul_of_nonneg_left h0_le_F hCε_nn
        _ = ((3 / 2 : ℝ) * C_sub * ε ^ 2) * seismoEMCurvedFinslerSpeed3D C h A y v := by ring
    have hsplit : seismoEMCurvedFinslerSpeed3D C h A y v =
        seismoEMCurvedFinslerSpeed3D C h 0 y v + ⟪A y, v⟫ := by
      unfold seismoEMCurvedFinslerSpeed3D; simp
    rw [hsplit] at herr ⊢
    linarith only [hgy_le, herr]

/-- **General `C¹` Sub-Eikonal Calibration Lower Bound on `seismoEMCurvedFinslerDist3D`:** -/
theorem subEikonal_lower_bound_seismoEMCurvedFinslerDist3D {Ω : Set R3}
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {K : ℝ} (hK : 0 < K)
    (hsub : ∀ y ∈ Ω, ∀ v : R3, fderiv ℝ u y v ≤ K * seismoEMCurvedFinslerSpeed3D C h A y v)
    {p q : R3} (hne : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ) :
    u q - u p ≤ K * seismoEMCurvedFinslerDist3D Ω C h A p q := by
  let S : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3,
      AdmissibleCurve Ω p q γ ∧ L = seismoEMCurvedFinslerCurveAction3D C h A γ 0 1}
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨seismoEMCurvedFinslerCurveAction3D C h A γ₀ 0 1, γ₀, hγ₀, rfl⟩
  have hcurve : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      u q - u p ≤ K * seismoEMCurvedFinslerCurveAction3D C h A γ 0 1 :=
    fun γ ⟨h0, h1, hmem, hγ⟩ => by
      have hderiv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t := fun t =>
        ((hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
          (hγ.differentiable one_ne_zero t).hasDerivAt)
      have hcont_lhs : Continuous (fun t : ℝ => fderiv ℝ u (γ t) (deriv γ t)) := by
        have h1' : Continuous (fun t : ℝ => (fderiv ℝ u (γ t), deriv γ t)) :=
          ((hu.continuous_fderiv one_ne_zero).comp hγ.continuous).prodMk
            (contDiff_one_iff_deriv.mp hγ).2
        exact isBoundedBilinearMap_apply.continuous.comp h1'
      have hcont_F := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
        hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hγ
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hcont_lhs.intervalIntegrable 0 1)
      simp only [Function.comp_apply, h0, h1] at hftc
      rw [← hftc]
      unfold seismoEMCurvedFinslerCurveAction3D
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on zero_le_one
        (hcont_lhs.intervalIntegrable 0 1) ((continuous_const.mul hcont_F).intervalIntegrable 0 1)
        fun t ht => hsub (γ t) (hmem t ht) (deriv γ t)
  have hdiv_le : (u q - u p) / K ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro L ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hK]
    linarith [hcurve γ hγ, mul_comm K (seismoEMCurvedFinslerCurveAction3D C h A γ 0 1)]
  have hmul := (div_le_iff₀ hK).mp hdiv_le
  unfold seismoEMCurvedFinslerDist3D
  linarith [mul_comm K (sInf S)]

/-- **Universal 30-Parameter Nonlinear Directed Curved-Ray `seismoEMCurvedFinslerDist3D` Quadratic
Calibration Theorem (`O(R_Ω ε²)`):**
For any `C¹` 30-parameter perturbation `(C, h, A)` supported in `closedBall 0 R_0 ⊂
closedBall 0 R_Ω` (`0 ≤ ε ≤ 1 / 8`), every symmetric boundary chord `(x - T • θ, x + T • θ)`
(`0 < T ≤ R_Ω`, `‖x‖ + R_0 ≤ T`, `⟪θ, x⟫ = 0`, `‖θ‖ = 1`) satisfies:
`|seismoEMCurvedFinslerDist3D Ω C h A (x - T • θ) (x + T • θ) - 2 * T -
    (1 / 2) * ∫_{ℝ} θᵀ h(x + s • θ) θ ds -
    (1 / 2) * ∫_{ℝ} Q_C(x + s • θ, θ) ds -
    ∫_{ℝ} ⟪A(x + s • θ), θ⟫ ds| ≤ 6 * R_Ω * C_sub * ε²`! -/
theorem seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
    {R_0 R_Ω T ε K_h K_C L_h L_Q L_A : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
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
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
    |seismoEMCurvedFinslerDist3D Ω C h A (x - T • θ) (x + T • θ) - 2 * T -
      (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) -
      (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) -
      (∫ s : ℝ, ⟪A (x + s • θ), θ⟫)| ≤
      6 * R_Ω * C_sub * ε ^ 2 := by
  intro Ω M_w C_sub
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hCsub_ge2 : (2 : ℝ) ≤ C_sub := by
    dsimp only [C_sub]
    have hnn : 0 ≤ 2 * (9 * K_h + 162 * K_C + M_w) ^ 2 := by positivity
    linarith only [hnn]
  have hCsub_nn : 0 ≤ C_sub := le_trans (by norm_num) hCsub_ge2
  have hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l) :=
    fun i j k l => (hC_cd i j k l).continuous
  have hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j) :=
    fun i j => (hh_cd i j).continuous
  have hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k) := fun k => (hA_cd k).continuous
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  set p := x - T • θ
  set q := x + T • θ
  set D := seismoEMCurvedFinslerDist3D Ω C h A p q
  set I_h := ∫ s : ℝ, rayDirQuad θ h (x + s • θ)
  set I_Q := ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ
  set I_A := ∫ s : ℝ, ⟪A (x + s • θ), θ⟫
  have hout_T : ∀ {s : ℝ}, s ∉ Set.Icc (-T) T → R_0 < ‖x + s • θ‖ := fun {s} hs => by
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with h1 | h2
      · have hneg : s < 0 := by linarith only [h1, hT_pos]
        rw [abs_of_neg hneg]; linarith only [h1]
      · have hpos : 0 < s := by linarith only [h2, hT_pos]
        rw [abs_of_pos hpos]; linarith only [h2]
    have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
    linarith only [hgt, h1, hTR]
  -- 1. Upper bound via straightChordCurve3D:
  obtain ⟨hD_le_ch, hD_le_eucl⟩ := seismoEMCurvedFinslerDist3D_le_chord_of_convex
    hΩ_conv hε_nn hε_le hC_cont hh_cont hA_cont hh_op hQ_bd hA_bd hp_mem hq_mem
  have hqp_eq : q - p = (2 * T) • θ := by dsimp only [p, q]; ext m; simp; ring
  have hqp_norm : ‖q - p‖ = 2 * T := by
    have h2T_pos : 0 < 2 * T := by positivity
    rw [hqp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2T_pos, hθ, mul_one]
  have hqp_dir : (‖q - p‖⁻¹ : ℝ) • (q - p) = θ := by
    rw [hqp_norm, hqp_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
  have hchord_pt : ∀ u : ℝ, (1 - u) • p + u • q = x + ((2 * u - 1) * T) • θ := fun u => by
    dsimp only [p, q]; ext m; simp; ring
  have hhs_cont : Continuous (fun s : ℝ => rayDirQuad θ h (x + s • θ)) := by
    have heq : (fun s : ℝ => rayDirQuad θ h (x + s • θ)) =
        fun s => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * h (x + s • θ) i j) * θ j :=
      funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        (continuous_const.mul ((hh_cont i j).comp
          (continuous_const.add (continuous_id.smul continuous_const)))).mul continuous_const
  have hQs_cont : Continuous (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) :=
    continuous_finsetSum3D Finset.univ fun i _ =>
      continuous_finsetSum3D Finset.univ fun j _ =>
        continuous_finsetSum3D Finset.univ fun k _ =>
          continuous_finsetSum3D Finset.univ fun l _ =>
            (((((hC_cont i j k l).comp (continuous_const.add
              (continuous_id.smul continuous_const))).mul continuous_const).mul
              continuous_const).mul continuous_const).mul continuous_const
  have hAs_cont : Continuous (fun s : ℝ => ⟪A (x + s • θ), θ⟫) := by
    have heq : (fun s : ℝ => ⟪A (x + s • θ), θ⟫) =
        fun s => ∑ k : Fin 3, A (x + s • θ) k * θ k :=
      funext fun s => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const
  have hIh_trunc : I_h = ∫ s in (-T)..T, rayDirQuad θ h (x + s • θ) := by
    dsimp only [I_h]
    rw [intervalIntegral.integral_of_le (by linarith only [hT_pos] : -T ≤ T),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    unfold rayDirQuad; rw [hsupp_h _ (hout_T hs)]; simp
  have hIQ_trunc : I_Q = ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ := by
    dsimp only [I_Q]
    rw [intervalIntegral.integral_of_le (by linarith only [hT_pos] : -T ≤ T),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    unfold longitudinalQuarticPt3D
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
        rw [hsupp_C _ (hout_T hs) i j k l]; ring
  have hIA_trunc : I_A = ∫ s in (-T)..T, ⟪A (x + s • θ), θ⟫ := by
    dsimp only [I_A]
    rw [intervalIntegral.integral_of_le (by linarith only [hT_pos] : -T ≤ T),
      ← integral_Icc_eq_integral_Ioc]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
      fun s hs => ?_).symm
    rw [hsupp_A _ (hout_T hs), inner_zero_left]
  have haff : Continuous (fun u : ℝ => (2 * u - 1) * T) :=
    ((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const
  let q_tot : ℝ → ℝ := fun s =>
    rayDirQuad θ h (x + s • θ) + longitudinalQuarticPt3D (C (x + s • θ)) θ
  have hqt_cont : Continuous q_tot := hhs_cont.add hQs_cont
  have hact_split : seismoEMCurvedFinslerCurveAction3D C h A (straightChordCurve3D p q) 0 1 =
      (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) + I_A := by
    unfold seismoEMCurvedFinslerCurveAction3D
    have hi1 : IntervalIntegrable
        (fun u : ℝ => (2 * T) * Real.sqrt (1 + q_tot ((2 * u - 1) * T))) volume 0 1 :=
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.add (hqt_cont.comp haff)))).intervalIntegrable
        0 1
    have hi2 : IntervalIntegrable
        (fun u : ℝ => (2 * T) * ⟪A (x + ((2 * u - 1) * T) • θ), θ⟫) volume 0 1 :=
      (continuous_const.mul (hAs_cont.comp haff)).intervalIntegrable 0 1
    have hcongr : Set.EqOn
        (fun u : ℝ => seismoEMCurvedFinslerSpeed3D C h A
          (straightChordCurve3D p q u) (deriv (straightChordCurve3D p q) u))
        (fun u : ℝ => (2 * T) * Real.sqrt (1 + q_tot ((2 * u - 1) * T)) +
          (2 * T) * ⟪A (x + ((2 * u - 1) * T) • θ), θ⟫)
        (Set.uIcc (0 : ℝ) 1) := fun u _ => by
      dsimp only [q_tot]
      rw [(hasDerivAt_straightChordCurve3D p q u).deriv]
      unfold seismoEMCurvedFinslerSpeed3D straightChordCurve3D
      rw [hqp_dir, hqp_norm, hchord_pt u, hqp_eq, real_inner_smul_right, add_assoc]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    congr 1
    rw [hIA_trunc]
    have hchg := intervalIntegral.integral_comp_mul_add
      (f := fun s : ℝ => ⟪A (x + s • θ), θ⟫)
      (a := 0) (b := 1) (c := 2 * T) (d := -T) (by positivity : (2 * T : ℝ) ≠ 0)
    have harg : (fun u : ℝ => ⟪A (x + (2 * T * u + -T) • θ), θ⟫) =
        fun u => ⟪A (x + ((2 * u - 1) * T) • θ), θ⟫ :=
      funext fun u => by congr 2; ring_nf
    have hend0 : 2 * T * (0 : ℝ) + -T = -T := by ring
    have hend1 : 2 * T * (1 : ℝ) + -T = T := by ring
    rw [harg, hend0, hend1, smul_eq_mul] at hchg
    rw [hchg]; field_simp [hT_pos.ne']
  have hsub_u : (2 * T) * (∫ u in (0 : ℝ)..1, (1 + q_tot ((2 * u - 1) * T) / 2)) =
      2 * T + (1 / 2 : ℝ) * I_h + (1 / 2 : ℝ) * I_Q := by
    have hcomp_i : IntervalIntegrable (fun u : ℝ => q_tot ((2 * u - 1) * T) / 2) volume 0 1 :=
      ((hqt_cont.comp haff).div_const 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add intervalIntegrable_const hcomp_i,
      intervalIntegral.integral_const, sub_zero, one_smul, intervalIntegral.integral_div]
    have hchg := intervalIntegral.integral_comp_mul_add
      (f := q_tot) (a := 0) (b := 1) (c := 2 * T) (d := -T) (by positivity : (2 * T : ℝ) ≠ 0)
    have harg : (fun u : ℝ => q_tot (2 * T * u + -T)) = fun u => q_tot ((2 * u - 1) * T) :=
      funext fun u => by congr 1; ring
    have hend0 : 2 * T * (0 : ℝ) + -T = -T := by ring
    have hend1 : 2 * T * (1 : ℝ) + -T = T := by ring
    rw [harg, hend0, hend1, smul_eq_mul] at hchg
    rw [hchg]
    have hsum_int : (∫ s in (-T)..T, q_tot s) = I_h + I_Q := by
      rw [hIh_trunc, hIQ_trunc]
      exact intervalIntegral.integral_add (hhs_cont.intervalIntegrable (-T) T)
        (hQs_cont.intervalIntegrable (-T) T)
    rw [hsum_int]
    field_simp [hT_pos.ne']; ring
  have hi_rt : IntervalIntegrable
      (fun u : ℝ => Real.sqrt (1 + q_tot ((2 * u - 1) * T))) volume 0 1 :=
    (Real.continuous_sqrt.comp (continuous_const.add (hqt_cont.comp haff))).intervalIntegrable 0 1
  have hi_lin : IntervalIntegrable
      (fun u : ℝ => 1 + q_tot ((2 * u - 1) * T) / 2) volume 0 1 :=
    (continuous_const.add ((hqt_cont.comp haff).div_const 2)).intervalIntegrable 0 1
  have hst_up : (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
      2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q ≤ 2 * R_Ω * ε ^ 2 := by
    have h2T_pos : 0 < 2 * T := by positivity
    have hdiff_eq : (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
        2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q =
        (2 * T) * ∫ u in (0 : ℝ)..1,
          (Real.sqrt (1 + q_tot ((2 * u - 1) * T)) - (1 + q_tot ((2 * u - 1) * T) / 2)) := by
      have hassoc : (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
          2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q =
          (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
          (2 * T + (1 / 2 : ℝ) * I_h + (1 / 2 : ℝ) * I_Q) := by ring
      rw [hassoc, ← hsub_u, ← mul_sub, ← intervalIntegral.integral_sub hi_rt hi_lin]
    calc (2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
            2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q
        ≤ |(2 * T) * (∫ u in (0 : ℝ)..1, Real.sqrt (1 + q_tot ((2 * u - 1) * T))) -
            2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q| := le_abs_self _
      _ ≤ (2 * T) * ∫ _u in (0 : ℝ)..1, (ε ^ 2) := by
          rw [hdiff_eq, abs_mul, abs_of_pos h2T_pos]
          refine mul_le_mul_of_nonneg_left
            ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
              (intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
                fun u _ => ?_)) h2T_pos.le
          · exact ((Real.continuous_sqrt.comp (continuous_const.add (hqt_cont.comp haff))).sub
              (continuous_const.add ((hqt_cont.comp haff).div_const 2))).abs.intervalIntegrable
                0 1
          · set qu := q_tot ((2 * u - 1) * T)
            have hqu : |qu| ≤ 2 * ε := by
              dsimp only [qu, q_tot]
              have h1 : |rayDirQuad θ h (x + ((2 * u - 1) * T) • θ)| ≤ ε := by
                unfold rayDirQuad
                have hb := hh_op (x + ((2 * u - 1) * T) • θ) θ θ
                rwa [hθ, mul_one, mul_one] at hb
              calc |rayDirQuad θ h (x + ((2 * u - 1) * T) • θ) +
                      longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ|
                  ≤ |rayDirQuad θ h (x + ((2 * u - 1) * T) • θ)| +
                      |longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ| :=
                    abs_add_le _ _
                _ ≤ ε + ε := add_le_add h1 (hQ_bd _ θ hθ)
                _ = 2 * ε := by ring
            have hlo : -(1 / 4 : ℝ) ≤ qu := by linarith only [(abs_le.mp hqu).1, hε_le]
            have hrt_ge : (1 / 2 : ℝ) ≤ Real.sqrt (1 + qu) := by
              rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              exact Real.sqrt_le_sqrt (by linarith only [hlo])
            have hge1 : (1 : ℝ) ≤ Real.sqrt (1 + qu) + (1 + qu / 2) := by
              linarith only [hrt_ge, hlo]
            have hsum_pos : 0 < Real.sqrt (1 + qu) + (1 + qu / 2) := by
              linarith only [hge1]
            have hprod : (Real.sqrt (1 + qu) - (1 + qu / 2)) *
                (Real.sqrt (1 + qu) + (1 + qu / 2)) = -(qu ^ 2 / 4) := by
              have hsq : Real.sqrt (1 + qu) ^ 2 = 1 + qu :=
                Real.sq_sqrt (by linarith only [hlo])
              nlinarith only [hsq]
            have habs_p := congrArg abs hprod
            rw [abs_mul, abs_of_pos hsum_pos, abs_neg,
              abs_of_nonneg (by positivity : 0 ≤ qu ^ 2 / 4)] at habs_p
            have h1 : |Real.sqrt (1 + qu) - (1 + qu / 2)| ≤ qu ^ 2 / 4 := by
              calc |Real.sqrt (1 + qu) - (1 + qu / 2)|
                  = |Real.sqrt (1 + qu) - (1 + qu / 2)| * 1 := (mul_one _).symm
                _ ≤ |Real.sqrt (1 + qu) - (1 + qu / 2)| *
                      (Real.sqrt (1 + qu) + (1 + qu / 2)) :=
                    mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
                _ = qu ^ 2 / 4 := habs_p
            have h2 : qu ^ 2 ≤ 4 * ε ^ 2 := by
              have hsq := pow_le_pow_left₀ (abs_nonneg qu) hqu 2
              rw [sq_abs] at hsq
              linarith only [hsq, show (2 * ε) ^ 2 = 4 * ε ^ 2 by ring]
            linarith only [h1, h2]
      _ = 2 * T * ε ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, one_smul]
      _ ≤ 2 * R_Ω * ε ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hT_le]) (sq_nonneg ε)
  rw [hact_split] at hD_le_ch
  have hup : D - 2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q - I_A ≤
      6 * R_Ω * C_sub * ε ^ 2 := by
    have h1 : D - 2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q - I_A ≤ 2 * R_Ω * ε ^ 2 := by
      linarith only [hD_le_ch, hst_up]
    have h2 : 2 * R_Ω ≤ 6 * R_Ω * C_sub := by
      calc 2 * R_Ω ≤ 6 * R_Ω * (2 : ℝ) := by linarith only [hR_pos]
        _ ≤ 6 * R_Ω * C_sub := mul_le_mul_of_nonneg_left hCsub_ge2 (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ε))
  -- 2. Sub-eikonal lower bound over ALL curved C¹ trajectories via seismoEMCalibPotential3D:
  let f_tr : R3 → ℝ := fun z =>
    rayDirQuad θ h z + longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
  let h_eff : AnisoMatR 3 := conformalAniso3D f_tr
  have hheff_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_eff z i j) :=
    contDiff_conformalAniso3D (contDiff_seismoEM_trace_field θ hC_cd hh_cd hA_cd)
  have hheff_supp : ∀ z : R3, R_0 < ‖z‖ → h_eff z = 0 := fun z hz => by
    have hh0 : rayDirQuad θ h z = 0 := by unfold rayDirQuad; rw [hsupp_h z hz]; simp
    have hQ0 : longitudinalQuarticPt3D (C z) θ = 0 := by
      unfold longitudinalQuarticPt3D
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          rw [hsupp_C z hz i j k l]; ring
    have hf0 : f_tr z = 0 := by
      dsimp only [f_tr]; rw [hh0, hQ0, hsupp_A z hz, inner_zero_right, mul_zero, add_zero, add_zero]
    dsimp only [h_eff]; unfold conformalAniso3D
    rw [hf0, zero_smul]
  have hu_cd : ContDiff ℝ 1 (seismoEMCalibPotential3D θ R_Ω C h A) :=
    contDiff_rayPrimitiveCalib3D θ R_Ω hheff_cd
  have h32Cε_nn : 0 ≤ (3 / 2 : ℝ) * C_sub * ε ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hCsub_nn) (sq_nonneg ε)
  have hK_pos : 0 < 1 + (3 / 2 : ℝ) * C_sub * ε ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos h32Cε_nn
  have hne_adm : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ :=
    ⟨straightChordCurve3D p q, admissibleCurve_straightChordCurve3D hΩ_conv hp_mem hq_mem⟩
  have hlow_raw := subEikonal_lower_bound_seismoEMCurvedFinslerDist3D hε_nn hε_le
    hC_cont hh_cont hA_cont hh_op hQ_bd hu_cd hK_pos
    (fun y hy v => seismoEM_rayPrimitive_subEikonal_on_ball hθ hR_pos.le hε_nn hε_le
      hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hC_cd hh_cd hA_cd
      hh_bd hh_op hC_bd hQ_bd hA_bd hh_lip hQ_lip hA_lip hy v) hne_adm
  have hu_diff := rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth (R_Ω := R_Ω) hT_pos.le hTR
    (fun i j => (hheff_cd i j).continuous) hheff_supp
  rw [rayDirQuad_conformal_seismoEM_eq hθ C h A] at hu_diff
  have hint_h : Integrable (fun s : ℝ => rayDirQuad θ h (x + s • θ)) volume :=
    hhs_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; unfold rayDirQuad; rw [hsupp_h _ (hout_T hout)]; simp))
  have hint_Q : Integrable (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) volume :=
    hQs_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by
            unfold longitudinalQuarticPt3D
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
                rw [hsupp_C _ (hout_T hout) i j k l]; ring))
  have hint_2A : Integrable (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) volume := by
    have hpt : (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) = fun s => 2 * ⟪A (x + s • θ), θ⟫ :=
      funext fun s => by rw [real_inner_comm (A (x + s • θ)) θ]
    rw [hpt]
    exact (hAs_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -T) (b := T))
        fun s hs => by
          by_contra hout
          exact hs (by dsimp only; rw [hsupp_A _ (hout_T hout), inner_zero_left]))).const_mul 2
  have hsplit_int : (∫ s : ℝ, (rayDirQuad θ h (x + s • θ) +
        longitudinalQuarticPt3D (C (x + s • θ)) θ + 2 * ⟪θ, A (x + s • θ)⟫)) =
      I_h + I_Q + 2 * I_A := by
    have ha1 := integral_add (hint_h.add hint_Q) hint_2A
    dsimp only [Pi.add_apply] at ha1
    rw [ha1, integral_add hint_h hint_Q]
    congr 1
    have hpt : (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) = fun s => 2 * ⟪A (x + s • θ), θ⟫ :=
      funext fun s => by rw [real_inner_comm (A (x + s • θ)) θ]
    rw [hpt, integral_const_mul]
  rw [hsplit_int] at hu_diff
  change seismoEMCalibPotential3D θ R_Ω C h A q - seismoEMCalibPotential3D θ R_Ω C h A p =
    2 * T + (1 / 2 : ℝ) * (I_h + I_Q + 2 * I_A) at hu_diff
  rw [hu_diff] at hlow_raw
  have hD_le_4R : D ≤ 4 * R_Ω := by
    have hrt_le : Real.sqrt (1 + 2 * ε) + ε ≤ 2 := by
      have h1 : Real.sqrt (1 + 2 * ε) ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hε_le])
      linarith only [h1, hε_le]
    calc D ≤ (Real.sqrt (1 + 2 * ε) + ε) * ‖q - p‖ := hD_le_eucl
      _ = (Real.sqrt (1 + 2 * ε) + ε) * (2 * T) := by rw [hqp_norm]
      _ ≤ 2 * (2 * R_Ω) :=
          mul_le_mul hrt_le (by linarith only [hT_le]) (by positivity) (by norm_num)
      _ = 4 * R_Ω := by ring
  have hlow : -(6 * R_Ω * C_sub * ε ^ 2) ≤
      D - 2 * T - (1 / 2 : ℝ) * I_h - (1 / 2 : ℝ) * I_Q - I_A := by
    have h1 : (2 * T + (1 / 2 : ℝ) * I_h + (1 / 2 : ℝ) * I_Q + I_A) - D ≤
        ((3 / 2 : ℝ) * C_sub * ε ^ 2) * D := by
      linarith only [hlow_raw]
    have h2 : ((3 / 2 : ℝ) * C_sub * ε ^ 2) * D ≤ ((3 / 2 : ℝ) * C_sub * ε ^ 2) * (4 * R_Ω) :=
      mul_le_mul_of_nonneg_left hD_le_4R h32Cε_nn
    linarith only [h1, h2]
  exact abs_le.mpr ⟨hlow, hup⟩

/-- **Curved-Ray Background-Subtracted Multi-Mode X-Ray Decoupling Theorem Across Strictly Disjoint
Caps (`Γ_- ↔ Γ_+`, `Γ_- ∩ Γ_+ = ∅`):**
Given two coupled 30-parameter media `(C₁, h₁, A₁)` and `(C₂, h₂, A₂)` (`0 ≤ ε ≤ 1 / 8`),
background reference travel times `|d_SEM(0, h₁, 0; p, q) - d_SEM(0, h₂, 0; p, q)| ≤ δ_bg` and
bidirectional coupled travel times `|d_SEM(C₁, h₁, A₁; p, q) - d_SEM(C₂, h₂, A₂; p, q)| ≤ δ_sem`,
`|d_SEM(C₁, h₁, A₁; q, p) - d_SEM(C₂, h₂, A₂; q, p)| ≤ δ_sem` on `Γ_- × Γ_+` simultaneously
decouple all three coupled open-cap tensor X-ray transforms on `‖θ - θ₀‖ < η_dir`:
1. Order-2 background metric X-ray transform:
   `‖rayTransform2 (realAnisoToSymTensor2 h₁) x θ - rayTransform2 (realAnisoToSymTensor2 h₂) x θ‖
     ≤ 2 * δ_bg + 24 * R_Ω * C_sub * ε²`;
2. Order-4 elastic longitudinal X-ray transform (with unknown curved background `h_m` subtracted!):
   `‖rayTransform4 (realHookeToSymTensor4 C₁) x θ - rayTransform4 (realHookeToSymTensor4 C₂) x θ‖
     ≤ 2 * δ_sem + 2 * δ_bg + 48 * R_Ω * C_sub * ε²`;
3. Order-1 convective/magnetic Doppler X-ray transform:
   `‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤ δ_sem + 12 * R_Ω * C_sub * ε²`! -/
theorem coupled_seismoEM_disjoint_patch_xray_decoupling_3D
    {R_0 R_Ω η_dir η_cap ε K_h K_C L_h L_Q L_A δ_bg δ_sem : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδbg_nn : 0 ≤ δ_bg) (hδsem_nn : 0 ≤ δ_sem)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D} {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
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
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε)
    (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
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
    (hbg_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₁ 0 p q -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun _ _ _ _ _ => 0) h₂ 0 p q| ≤ δ_bg)
    (hfwd_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ p q -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ p q| ≤ δ_sem)
    (hrev_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ h₁ A₁ q p -
        seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ h₂ A₂ q p| ≤ δ_sem) :
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 h₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ‖ ≤
        2 * δ_bg + 24 * R_Ω * C_sub * ε ^ 2) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤
        2 * δ_sem + 2 * δ_bg + 48 * R_Ω * C_sub * ε ^ 2) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ_sem + 12 * R_Ω * C_sub * ε ^ 2) := by
  intro M_w C_sub
  have hR0_lt : R_0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  have hCsub_nn : 0 ≤ C_sub :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hray2_real : ∀ (h : AnisoMatR 3) (x θ : R3),
      rayTransform2 (realAnisoToSymTensor2 h) x θ =
        ((∫ s : ℝ, rayDirQuad θ h (x + s • θ) : ℝ) : ℂ) := fun h x θ => by
    unfold rayTransform2 realAnisoToSymTensor2
    have hpt : (fun s : ℝ =>
        ∑ i : Fin 3, ∑ j : Fin 3,
          ((h (x + s • θ) i j : ℝ) : ℂ) * ((θ i : ℝ) : ℂ) * ((θ j : ℝ) : ℂ)) =
        fun s => ((rayDirQuad θ h (x + s • θ) : ℝ) : ℂ) := funext fun s => by
      unfold rayDirQuad
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hiof : (∫ s : ℝ, ((rayDirQuad θ h (x + s • θ) : ℝ) : ℂ)) =
        ((∫ s : ℝ, rayDirQuad θ h (x + s • θ) : ℝ) : ℂ) := integral_ofReal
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
  have hC0_bd : ∀ (z : R3) (i j k l : Fin 3), |C0 z i j k l| ≤ K_C * ε :=
    fun _ _ _ _ _ => by dsimp only [C0]; rw [abs_zero]; exact mul_nonneg hKC_nn hε_nn
  have hQ0_zero : ∀ (z u : R3), longitudinalQuarticPt3D (C0 z) u = 0 := fun _ _ => by
    dsimp only [C0]; unfold longitudinalQuarticPt3D; simp
  have hQ0_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C0 z) u| ≤ ε :=
    fun z u _ => by rw [hQ0_zero z u, abs_zero]; exact hε_nn
  have hQ0_lip : ∀ (θ z w : R3),
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C0 y) θ) z w| ≤ (L_Q * ε) * ‖w‖ :=
    fun θ z w => by
      have hfn : (fun y : R3 => longitudinalQuarticPt3D (C0 y) θ) = fun _ => 0 :=
        funext fun y => hQ0_zero y θ
      rw [hfn, fderiv_const_apply, zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg hLQ_nn hε_nn) (norm_nonneg w)
  have hA0_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z : R3 => (0 : R3 → R3) z k) :=
    fun _ => contDiff_const
  have hA0_supp : ∀ z : R3, R_0 < ‖z‖ → (0 : R3 → R3) z = 0 := fun _ _ => rfl
  have hA0_bd : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ ε := fun _ => by simpa using hε_nn
  have hA0_lip : ∀ (θ z w : R3),
      |fderiv ℝ (fun y : R3 => ⟪θ, (0 : R3 → R3) y⟫) z w| ≤ (L_A * ε) * ‖w‖ :=
    fun _ _ w => by
      simp only [Pi.zero_apply, inner_zero_right, fderiv_const_apply, zero_apply, abs_zero]
      exact mul_nonneg (mul_nonneg hLA_nn hε_nn) (norm_nonneg w)
  have hall : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform2 (realAnisoToSymTensor2 h₁) x θ -
        rayTransform2 (realAnisoToSymTensor2 h₂) x θ‖ ≤
        2 * δ_bg + 24 * R_Ω * C_sub * ε ^ 2 ∧
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤
        2 * δ_sem + 2 * δ_bg + 48 * R_Ω * C_sub * ε ^ 2 ∧
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ_sem + 12 * R_Ω * C_sub * ε ^ 2 := fun θ x hθ hdir hx_orth => by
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
      have hh_even : ∀ (h : AnisoMatR 3) (z : R3),
          rayDirQuad (-θ) h z = rayDirQuad θ h z := fun h z => by
        unfold rayDirQuad
        have hof : (-θ).ofLp = -θ.ofLp := rfl
        rw [hof, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]
      have hQ_even : ∀ (C : HookeField3D) (z : R3),
          longitudinalQuarticPt3D (C z) (-θ) = longitudinalQuarticPt3D (C z) θ := fun C z => by
        unfold longitudinalQuarticPt3D
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [PiLp.neg_apply]; ring
      let Ω := Metric.closedBall (0 : R3) R_Ω
      let E := 6 * R_Ω * C_sub * ε ^ 2
      have hbg1 := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC0_cd hh₁_cd hA0_cd hC0_supp hsupp_h₁ hA0_supp
        hh₁_bd hh₁_op hC0_bd hQ0_bd hA0_bd
        (fun z w => hh₁_lip θ z w hθ) (hQ0_lip θ) (hA0_lip θ)
      have hbg2 := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC0_cd hh₂_cd hA0_cd hC0_supp hsupp_h₂ hA0_supp
        hh₂_bd hh₂_op hC0_bd hQ0_bd hA0_bd
        (fun z w => hh₂_lip θ z w hθ) (hQ0_lip θ) (hA0_lip θ)
      have hc1_fwd := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip θ z w hθ) (fun z w => hQ₁_lip θ z w hθ) (fun z w => hA₁_lip θ z w hθ)
      have hc2_fwd := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip θ z w hθ) (fun z w => hQ₂_lip θ z w hθ) (fun z w => hA₂_lip θ z w hθ)
      have hc1_rev := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₁_cd hh₁_cd hA₁_cd hsupp_C₁ hsupp_h₁ hsupp_A₁
        hh₁_bd hh₁_op hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hh₁_lip (-θ) z w h_negθ) (fun z w => hQ₁_lip (-θ) z w h_negθ)
        (fun z w => hA₁_lip (-θ) z w h_negθ)
      have hc2_rev := seismoEMCurvedFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₂_cd hh₂_cd hA₂_cd hsupp_C₂ hsupp_h₂ hsupp_A₂
        hh₂_bd hh₂_op hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hh₂_lip (-θ) z w h_negθ) (fun z w => hQ₂_lip (-θ) z w h_negθ)
        (fun z w => hA₂_lip (-θ) z w h_negθ)
      change |seismoEMCurvedFinslerDist3D Ω C0 h₁ 0 (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h₁ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤ E at hbg1
      change |seismoEMCurvedFinslerDist3D Ω C0 h₂ 0 (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h₂ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫)| ≤ E at hbg2
      have hIQ0_int : (∫ s : ℝ, longitudinalQuarticPt3D (C0 (x + s • θ)) θ) = 0 := by
        simp_rw [hQ0_zero]; exact integral_zero ℝ ℝ
      have hIA0_int : (∫ s : ℝ, ⟪(0 : R3 → R3) (x + s • θ), θ⟫) = 0 := by
        simp only [Pi.zero_apply, inner_zero_left, integral_zero]
      rw [hIQ0_int, hIA0_int, mul_zero, sub_zero, sub_zero] at hbg1 hbg2
      change |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h₁ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₁ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪A₁ (x + s • θ), θ⟫)| ≤ E at hc1_fwd
      change |seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad θ h₂ (x + s • θ)) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₂ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪A₂ (x + s • θ), θ⟫)| ≤ E at hc2_fwd
      change |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (x - T • (-θ)) (x + T • (-θ)) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad (-θ) h₁ (x + s • (-θ))) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₁ (x + s • (-θ))) (-θ)) -
        (∫ s : ℝ, ⟪A₁ (x + s • (-θ)), -θ⟫)| ≤ E at hc1_rev
      change |seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (x - T • (-θ)) (x + T • (-θ)) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, rayDirQuad (-θ) h₂ (x + s • (-θ))) -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₂ (x + s • (-θ))) (-θ)) -
        (∫ s : ℝ, ⟪A₂ (x + s • (-θ)), -θ⟫)| ≤ E at hc2_rev
      rw [hq_eq_rev, hp_eq_rev] at hc1_rev hc2_rev
      have hcomp_neg : ∀ (f : ℝ → ℝ), (∀ s : ℝ, R_0 < |s| → f s = 0) →
          (∫ s : ℝ, f (-s)) = ∫ s : ℝ, f s := fun f hfs => by
        have habs_gt : ∀ {s : ℝ}, s ∉ Set.Icc (-R_0) R_0 → R_0 < |s| := fun {s} hs => by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with h1 | h2
          · have hneg : s < 0 := by linarith only [h1, hR0_pos]
            rw [abs_of_neg hneg]; linarith only [h1]
          · have hpos : 0 < s := by linarith only [h2, hR0_pos]
            rw [abs_of_pos hpos]; linarith only [h2]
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
      have hIh_rev : ∀ {h : AnisoMatR 3}, (∀ z : R3, R_0 < ‖z‖ → h z = 0) →
          (∫ s : ℝ, rayDirQuad (-θ) h (x + s • (-θ))) =
            ∫ s : ℝ, rayDirQuad θ h (x + s • θ) := fun {h} hhs => by
        have hpt : (fun s : ℝ => rayDirQuad (-θ) h (x + s • (-θ))) =
            fun s => rayDirQuad θ h (x + (-s) • θ) := funext fun s => by
          rw [hh_even h, smul_neg, ← neg_smul]
        rw [hpt]
        exact hcomp_neg (fun s => rayDirQuad θ h (x + s • θ)) fun u hu => by
          unfold rayDirQuad; rw [hhs _ (hout_R0 hu)]; simp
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
      have hIA_rev : ∀ {B : R3 → R3}, (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          (∫ s : ℝ, ⟪B (x + s • (-θ)), -θ⟫) = -∫ s : ℝ, ⟪B (x + s • θ), θ⟫ := fun {B} hBs => by
        have hpt : (fun s : ℝ => ⟪B (x + s • (-θ)), -θ⟫) =
            fun s => -(⟪B (x + (-s) • θ), θ⟫) :=
          funext fun s => by rw [smul_neg, ← neg_smul, inner_neg_right]
        rw [hpt, integral_neg]
        refine congrArg Neg.neg ?_
        exact hcomp_neg (fun s => ⟪B (x + s • θ), θ⟫) fun u hu => by
          rw [hBs _ (hout_R0 hu), inner_zero_left]
      rw [hIh_rev hsupp_h₁, hIQ_rev hsupp_C₁, hIA_rev hsupp_A₁] at hc1_rev
      rw [hIh_rev hsupp_h₂, hIQ_rev hsupp_C₂, hIA_rev hsupp_A₂] at hc2_rev
      have hint_B : ∀ {B : R3 → R3},
          (∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z k)) →
          (∀ z : R3, R_0 < ‖z‖ → B z = 0) →
          Integrable (fun s : ℝ => ⟪B (x + s • θ), θ⟫) volume := fun {B} hB_cd hB_s => by
        have huc : Continuous (fun s : ℝ => ⟪B (x + s • θ), θ⟫) := by
          have heq : (fun s : ℝ => ⟪B (x + s • θ), θ⟫) =
              fun s => ∑ k : Fin 3, B (x + s • θ) k * θ k :=
            funext fun s => inner_R3_eq_sum _ _
          rw [heq]
          exact continuous_finsetSum3D Finset.univ fun k _ =>
            ((hB_cd k).continuous.comp
              (continuous_const.add (continuous_id.smul continuous_const))).mul continuous_const
        exact huc.integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R_0) (b := R_0))
            fun s hs => by
              rw [Set.mem_Icc]; by_contra hout
              have hgt : R_0 < |s| := by
                simp only [not_and_or, not_le] at hout
                rcases hout with h1 | h2
                · have hn : s < 0 := by linarith only [h1, hR0_pos]
                  rw [abs_of_neg hn]; linarith only [h1]
                · have hp : 0 < s := by linarith only [h2, hR0_pos]
                  rw [abs_of_pos hp]; linarith only [h2]
              exact hs (by dsimp only; rw [hB_s _ (hout_R0 hgt), inner_zero_left]))
      have hI1_sub : rayTransform1 (fun z => A₁ z - A₂ z) x θ =
          (((∫ s : ℝ, ⟪A₁ (x + s • θ), θ⟫) - ∫ s : ℝ, ⟪A₂ (x + s • θ), θ⟫ : ℝ) : ℂ) := by
        unfold rayTransform1
        have hpt : (fun s : ℝ => ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) =
            fun s => ⟪A₁ (x + s • θ), θ⟫ - ⟪A₂ (x + s • θ), θ⟫ :=
          funext fun s => inner_sub_left _ _ _
        rw [hpt, integral_sub (hint_B hA₁_cd hsupp_A₁) (hint_B hA₂_cd hsupp_A₂)]
      have hp_bg := hbg_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      have hpf := hfwd_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      have hpr := hrev_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      change |seismoEMCurvedFinslerDist3D Ω C0 h₁ 0 (x - T • θ) (x + T • θ) -
        seismoEMCurvedFinslerDist3D Ω C0 h₂ 0 (x - T • θ) (x + T • θ)| ≤ δ_bg at hp_bg
      change |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (x - T • θ) (x + T • θ) -
        seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (x - T • θ) (x + T • θ)| ≤ δ_sem at hpf
      change |seismoEMCurvedFinslerDist3D Ω C₁ h₁ A₁ (x + T • θ) (x - T • θ) -
        seismoEMCurvedFinslerDist3D Ω C₂ h₂ A₂ (x + T • θ) (x - T • θ)| ≤ δ_sem at hpr
      obtain ⟨lbg1, ubg1⟩ := abs_le.mp hbg1
      obtain ⟨lbg2, ubg2⟩ := abs_le.mp hbg2
      obtain ⟨l1f, u1f⟩ := abs_le.mp hc1_fwd
      obtain ⟨l2f, u2f⟩ := abs_le.mp hc2_fwd
      obtain ⟨l1r, u1r⟩ := abs_le.mp hc1_rev
      obtain ⟨l2r, u2r⟩ := abs_le.mp hc2_rev
      obtain ⟨ldbg, udbg⟩ := abs_le.mp hp_bg
      obtain ⟨ldf, udf⟩ := abs_le.mp hpf
      obtain ⟨ldr, udr⟩ := abs_le.mp hpr
      have h4E : 24 * R_Ω * C_sub * ε ^ 2 = 4 * E := by dsimp only [E]; ring
      have h8E : 48 * R_Ω * C_sub * ε ^ 2 = 8 * E := by dsimp only [E]; ring
      have h2E : 12 * R_Ω * C_sub * ε ^ 2 = 2 * E := by dsimp only [E]; ring
      refine ⟨?_, ?_, ?_⟩
      · rw [hray2_real h₁ x θ, hray2_real h₂ x θ, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, h4E]
        exact abs_le.mpr
          ⟨by linarith only [lbg1, ubg1, lbg2, ubg2, ldbg, udbg],
            by linarith only [lbg1, ubg1, lbg2, ubg2, ldbg, udbg]⟩
      · rw [hray4_real C₁ x θ, hray4_real C₂ x θ, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, h8E]
        exact abs_le.mpr
          ⟨by linarith only [lbg1, ubg1, lbg2, ubg2, l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r,
              ldbg, udbg, ldf, udf, ldr, udr],
            by linarith only [lbg1, ubg1, lbg2, ubg2, l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r,
              ldbg, udbg, ldf, udf, ldr, udr]⟩
      · rw [hI1_sub, Complex.norm_real, Real.norm_eq_abs, h2E]
        exact abs_le.mpr
          ⟨by linarith only [l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r, ldf, udf, ldr, udr],
            by linarith only [l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r, ldf, udf, ldr, udr]⟩
    · replace hx_le := not_le.mp hx_le
      have hout_ray : ∀ s : ℝ, R_0 < ‖x + s • θ‖ := fun s => by
        have hnsq : ‖x‖ ^ 2 ≤ ‖x + s • θ‖ ^ 2 := by
          rw [norm_add_smul_orth_sq hθ hx_orth s]; linarith only [sq_nonneg s]
        have hnge : ‖x‖ ≤ ‖x + s • θ‖ := by
          nlinarith only [norm_nonneg x, norm_nonneg (x + s • θ), hnsq]
        exact hx_le.trans_le hnge
      have hz2 : ∀ (h : AnisoMatR 3), (∀ z : R3, R_0 < ‖z‖ → h z = 0) →
          rayTransform2 (realAnisoToSymTensor2 h) x θ = 0 := fun h hhs => by
        rw [hray2_real h x θ]
        have hi0 : (∫ s : ℝ, rayDirQuad θ h (x + s • θ)) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun s => by
            dsimp only; unfold rayDirQuad; rw [hhs _ (hout_ray s)]; simp)
        rw [hi0, Complex.ofReal_zero]
      have hz4 : ∀ (C : HookeField3D),
          (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0) →
          rayTransform4 (realHookeToSymTensor4 C) x θ = 0 := fun C hCs => by
        rw [hray4_real C x θ]
        have hi0 : (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun s => by
            unfold longitudinalQuarticPt3D
            exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
              Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
                rw [hCs _ (hout_ray s) i j k l]; ring)
        rw [hi0, Complex.ofReal_zero]
      have hz1 : rayTransform1 (fun z => A₁ z - A₂ z) x θ = 0 := by
        unfold rayTransform1
        have hi0 : (∫ s : ℝ, ⟪A₁ (x + s • θ) - A₂ (x + s • θ), θ⟫) = 0 :=
          integral_eq_zero_of_ae (Eventually.of_forall fun s => by
            dsimp only
            rw [hsupp_A₁ _ (hout_ray s), hsupp_A₂ _ (hout_ray s), sub_self, inner_zero_left]
            rfl)
        rw [hi0, Complex.ofReal_zero]
      refine ⟨?_, ?_, ?_⟩
      · rw [hz2 h₁ hsupp_h₁, hz2 h₂ hsupp_h₂, sub_self, norm_zero]
        exact add_nonneg (mul_nonneg (by norm_num) hδbg_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
      · rw [hz4 C₁ hsupp_C₁, hz4 C₂ hsupp_C₂, sub_self, norm_zero]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by norm_num) hδsem_nn) (mul_nonneg (by norm_num) hδbg_nn))
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
      · rw [hz1, norm_zero]
        exact add_nonneg hδsem_nn
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  exact ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).1,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).2.1,
    fun θ x hθ hdir hx => (hall θ x hθ hdir hx).2.2⟩

/-! ## Section 3: Ultimate 30-Parameter (`L² × H⁴ × H¹`) Finite Sensor-Array Squared-Log Recovery,
    Coordinate-Free Ungauged Quotient Minimum-Norm Closure & 6-Fold Sharpness Grand Master Suite -/

lemma symGrad3D_add_of_contDiff {u w : R3 → R3}
    (hu : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => u z k))
    (hw : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => w z k)) (z : R3) :
    symGrad3D (fun y => u y + w y) z = symGrad3D u z + symGrad3D w z := by
  ext i j; simp only [Matrix.add_apply]; unfold symGrad3D
  have h1 : (fun y : R3 => (u y + w y) j) = fun y => u y j + w y j :=
    funext fun _ => by simp only [PiLp.add_apply]
  have h2 : (fun y : R3 => (u y + w y) i) = fun y => u y i + w y i :=
    funext fun _ => by simp only [PiLp.add_apply]
  have hd1 : dR3 i (fun y => u y j + w y j) z =
      dR3 i (fun y => u y j) z + dR3 i (fun y => w y j) z := by
    unfold dR3
    change fderiv ℝ ((fun y => u y j) + (fun y => w y j)) z (e3 i) = _
    rw [fderiv_add ((hu j).differentiable one_ne_zero z)
      ((hw j).differentiable one_ne_zero z), add_apply]
  have hd2 : dR3 j (fun y => u y i + w y i) z =
      dR3 j (fun y => u y i) z + dR3 j (fun y => w y i) z := by
    unfold dR3
    change fderiv ℝ ((fun y => u y i) + (fun y => w y i)) z (e3 j) = _
    rw [fderiv_add ((hu i).differentiable one_ne_zero z)
      ((hw i).differentiable one_ne_zero z), add_apply]
  rw [h1, h2, hd1, hd2]; ring

lemma isKappaHarmonicGauge3D_add_of_contDiff {κ : ℝ} {A B : AnisoMatR 3}
    (hAc : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z i j))
    (hBc : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z i j))
    (hAg : IsKappaHarmonicGauge3D κ A) (hBg : IsKappaHarmonicGauge3D κ B) :
    IsKappaHarmonicGauge3D κ (fun z => A z + B z) := fun z j => by
  have hnegB_cd : ∀ r s : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun y => (-B y) r s) :=
    fun r s => (hBc r s).neg
  have hnegB_g : IsKappaHarmonicGauge3D κ (fun y => -B y) := by
    let Z : AnisoMatR 3 := fun _ => (0 : Matrix (Fin 3) (Fin 3) ℝ)
    have h0g : IsKappaHarmonicGauge3D κ Z := fun y l => by
      dsimp only [Z]; unfold divAniso3D traceAniso3D; simp [dR3]
    have hsub0 := isKappaHarmonicGauge3D_sub (h₁ := Z) (fun _ _ => contDiff_const) hBc h0g hBg
    have hfn0 : (fun y : R3 => Z y - B y) = fun y => -B y :=
      funext fun y => zero_sub (B y)
    rwa [hfn0] at hsub0
  have hsum := isKappaHarmonicGauge3D_sub hAc hnegB_cd hAg hnegB_g z j
  have hfn : (fun y : R3 => A y - -B y) = fun y => A y + B y :=
    funext fun _ => sub_neg_eq_add _ _
  rwa [hfn] at hsum

lemma rayDirQuad_sum_fderiv_le_of_contDiff {L_h L_K ε : ℝ} {A B : AnisoMatR 3}
    (hAc : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z i j))
    (hBc : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => B z i j))
    (hAlip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ A) z w| ≤ (L_h * ε) * ‖w‖)
    (hBlip : ∀ (θ z w : R3), ‖θ‖ = 1 → |fderiv ℝ (rayDirQuad θ B) z w| ≤ (L_K * ε) * ‖w‖)
    (θ z w : R3) (hθ : ‖θ‖ = 1) :
    |fderiv ℝ (rayDirQuad θ (fun y => A y + B y)) z w| ≤
      (((L_h + L_K) / 2) * (2 * ε)) * ‖w‖ := by
  have hd1 : DifferentiableAt ℝ (rayDirQuad θ A) z := by
    have hcd : ContDiff ℝ (1 : ℕ∞) (rayDirQuad θ A) := by
      have heq : rayDirQuad θ A = fun y => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * A y i j) * θ j :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact contDiff_finsetSum3D Finset.univ fun i _ =>
        contDiff_finsetSum3D Finset.univ fun j _ =>
          (contDiff_const.mul (hAc i j)).mul contDiff_const
    exact hcd.differentiable one_ne_zero z
  have hd2 : DifferentiableAt ℝ (rayDirQuad θ B) z := by
    have hcd : ContDiff ℝ (1 : ℕ∞) (rayDirQuad θ B) := by
      have heq : rayDirQuad θ B = fun y => ∑ i : Fin 3, ∑ j : Fin 3, (θ i * B y i j) * θ j :=
        funext fun _ => by simp [rayDirQuad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      rw [heq]
      exact contDiff_finsetSum3D Finset.univ fun i _ =>
        contDiff_finsetSum3D Finset.univ fun j _ =>
          (contDiff_const.mul (hBc i j)).mul contDiff_const
    exact hcd.differentiable one_ne_zero z
  have hadd_q : rayDirQuad θ (fun y => A y + B y) = (rayDirQuad θ A) + (rayDirQuad θ B) :=
    funext fun y => by
      dsimp only [Pi.add_apply]; unfold rayDirQuad; rw [Matrix.add_mulVec, dotProduct_add]
  rw [hadd_q, fderiv_add hd1 hd2, add_apply]
  calc |fderiv ℝ (rayDirQuad θ A) z w + fderiv ℝ (rayDirQuad θ B) z w|
      ≤ |fderiv ℝ (rayDirQuad θ A) z w| + |fderiv ℝ (rayDirQuad θ B) z w| := abs_add_le _ _
    _ ≤ (L_h * ε) * ‖w‖ + (L_K * ε) * ‖w‖ := add_le_add (hAlip θ z w hθ) (hBlip θ z w hθ)
    _ = (((L_h + L_K) / 2) * (2 * ε)) * ‖w‖ := by ring

lemma aniso_sub_L2_le_two_sum_L2_3D {R_0 B_sh B_bg : ℝ}
    {h₁ h₂ K₁ K₂ : AnisoMatR 3}
    (hh₁_c : ∀ j l : Fin 3, Continuous (fun z => h₁ z j l))
    (hh₂_c : ∀ j l : Fin 3, Continuous (fun z => h₂ z j l))
    (hK₁_c : ∀ j l : Fin 3, Continuous (fun z => K₁ z j l))
    (hK₂_c : ∀ j l : Fin 3, Continuous (fun z => K₂ z j l))
    (hh₁_s : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hh₂_s : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hK₁_s : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0)
    (hK₂_s : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0)
    (hsh_le : (∑ j : Fin 3, ∑ l : Fin 3,
      ∫ z : R3, ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2) ≤ B_sh)
    (hbg_le : (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (h₁ z j l - h₂ z j l) ^ 2) ≤ B_bg) :
    (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K₁ z j l - K₂ z j l) ^ 2) ≤
      2 * B_sh + 2 * B_bg := by
  have hcs_mk : ∀ {f : R3 → ℝ}, Continuous f → (∀ z : R3, R_0 < ‖z‖ → f z = 0) →
      Integrable f volume := fun {f} hfc hfs =>
    hfc.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : R3) R_0)
        fun z hz => by
          rw [Metric.mem_closedBall, dist_zero_right]; by_contra hgt
          exact hz (hfs z (not_le.mp hgt)))
  have hper : ∀ j l : Fin 3,
      ∫ z : R3, (K₁ z j l - K₂ z j l) ^ 2 ≤
        2 * (∫ z : R3, ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2) +
        2 * (∫ z : R3, (h₁ z j l - h₂ z j l) ^ 2) := fun j l => by
    have hiK : Integrable (fun z : R3 => (K₁ z j l - K₂ z j l) ^ 2) volume :=
      hcs_mk (f := fun z : R3 => (K₁ z j l - K₂ z j l) ^ 2)
        (((hK₁_c j l).sub (hK₂_c j l)).pow 2) fun z hz => by
          rw [hK₁_s z hz, hK₂_s z hz]; simp
    have hish : Integrable
        (fun z : R3 => 2 * ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2) volume :=
      (hcs_mk (f := fun z : R3 => ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2)
        ((((hh₁_c j l).add (hK₁_c j l)).sub ((hh₂_c j l).add (hK₂_c j l))).pow 2)
        fun z hz => by
          rw [hh₁_s z hz, hK₁_s z hz, hh₂_s z hz, hK₂_s z hz]; simp).const_mul 2
    have hih : Integrable (fun z : R3 => 2 * (h₁ z j l - h₂ z j l) ^ 2) volume :=
      (hcs_mk (f := fun z : R3 => (h₁ z j l - h₂ z j l) ^ 2)
        (((hh₁_c j l).sub (hh₂_c j l)).pow 2) fun z hz => by
          rw [hh₁_s z hz, hh₂_s z hz]; simp).const_mul 2
    have hpt : ∀ z : R3, (K₁ z j l - K₂ z j l) ^ 2 ≤
        2 * ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2 +
        2 * (h₁ z j l - h₂ z j l) ^ 2 := fun z => by
      simp only [Matrix.add_apply]
      set a := h₁ z j l - h₂ z j l
      set b := K₁ z j l - K₂ z j l
      have hdiff : (h₁ z j l + K₁ z j l) - (h₂ z j l + K₂ z j l) = a + b := by
        dsimp only [a, b]; ring
      rw [hdiff]
      have hsq : 0 ≤ (2 * a + b) ^ 2 := sq_nonneg _
      have hid : 2 * (a + b) ^ 2 + 2 * a ^ 2 - b ^ 2 = (2 * a + b) ^ 2 := by ring
      linarith only [hsq, hid]
    have hm := integral_mono_ae hiK (hish.add hih) (Eventually.of_forall hpt)
    dsimp only [Pi.add_apply] at hm
    rwa [integral_add hish hih, integral_const_mul, integral_const_mul] at hm
  calc (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K₁ z j l - K₂ z j l) ^ 2)
      ≤ ∑ j : Fin 3, ∑ l : Fin 3,
          (2 * (∫ z : R3, ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2) +
            2 * (∫ z : R3, (h₁ z j l - h₂ z j l) ^ 2)) :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hper j l
    _ = 2 * (∑ j : Fin 3, ∑ l : Fin 3,
            ∫ z : R3, ((h₁ z + K₁ z) j l - (h₂ z + K₂ z) j l) ^ 2) +
        2 * (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (h₁ z j l - h₂ z j l) ^ 2) := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * B_sh + 2 * B_bg :=
        add_le_add (mul_le_mul_of_nonneg_left hsh_le (by norm_num))
          (mul_le_mul_of_nonneg_left hbg_le (by norm_num))

lemma coulomb_and_solenoidal_aniso_L2_pythagoras_diff_3D {R_0 : ℝ} (hR0_pos : 0 < R_0)
    {A₁ A₂ A_coul₁ A_coul₂ v₁ v₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    {h₁ h₂ h_harm₁ h_harm₂ : AnisoMatR 3}
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A_coul₁ z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A_coul₂ z k))
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A_coul₁ z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A_coul₂ z = 0)
    (hsupp_φ₁ : ∀ z : R3, R_0 < ‖z‖ → φ₁ z = 0)
    (hsupp_φ₂ : ∀ z : R3, R_0 < ‖z‖ → φ₂ z = 0)
    (hdiv_A₁c : ∀ z : R3, divVec3D A_coul₁ z = 0)
    (hdiv_A₂c : ∀ z : R3, divVec3D A_coul₂ z = 0)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A_coul₁ z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A_coul₂ z + grad3D φ₂ z)
    (hh₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h_harm₁ z i j))
    (hh₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h_harm₂ z i j))
    (hh₁h_symm : ∀ z : R3, (h_harm₁ z).IsSymm) (hh₂h_symm : ∀ z : R3, (h_harm₂ z).IsSymm)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hsupp_h₁h : ∀ z : R3, R_0 < ‖z‖ → h_harm₁ z = 0)
    (hsupp_h₂h : ∀ z : R3, R_0 < ‖z‖ → h_harm₂ z = 0)
    (hsupp_v₁ : ∀ z : R3, R_0 < ‖z‖ → v₁ z = 0)
    (hsupp_v₂ : ∀ z : R3, R_0 < ‖z‖ → v₂ z = 0)
    (hdecomp_h₁ : ∀ z : R3, h₁ z = h_harm₁ z + symGrad3D v₁ z)
    (hdecomp_h₂ : ∀ z : R3, h₂ z = h_harm₂ z + symGrad3D v₂ z) :
    ((∀ (z : R3) (j : Fin 3), divAniso3D (fun y => h_harm₁ y - h_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_harm₁ z i j - h_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A_coul₁ z k - A_coul₂ z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) := by
  let Ad_coul : R3 → R3 := fun z => A_coul₁ z - A_coul₂ z
  let φd : R3 → ℝ := fun z => φ₁ z - φ₂ z
  have hAd_div0 : ∀ z : R3, divVec3D Ad_coul z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z, hdiv_A₁c z, hdiv_A₂c z, sub_self]
  have hpyth1 := (helmholtz_solenoidal_grad_L2_pythagoras_3D hR0_pos
    (fun k => ((hA₁c_cd k).sub (hA₂c_cd k)).of_le (by norm_num))
    (hφ₁_cd.sub hφ₂_cd)
    (fun z hz => by
      change A_coul₁ z - A_coul₂ z = 0; rw [hsupp_A₁c z hz, hsupp_A₂c z hz, sub_self])
    (fun z hz => by
      change φ₁ z - φ₂ z = 0; rw [hsupp_φ₁ z hz, hsupp_φ₂ z hz, sub_self])
    hAd_div0).2
  have hgr_sub : ∀ (z : R3) (k : Fin 3),
      Ad_coul z k + grad3D φd z k = A₁ z k - A₂ z k := fun z k => by
    have h1 := congrArg (fun w : R3 => w k) (hdecomp_A₁ z)
    have h2 := congrArg (fun w : R3 => w k) (hdecomp_A₂ z)
    simp only [PiLp.add_apply] at h1 h2
    rw [h1, h2]; dsimp only [Ad_coul, φd]; simp only [PiLp.sub_apply]
    rw [grad3D_apply, grad3D_apply, grad3D_apply,
      dR3_sub_apply (hφ₁_cd.differentiable (by norm_num))
        (hφ₂_cd.differentiable (by norm_num)) k z]
    ring
  have hpyth1' : (∑ k : Fin 3, ∫ z : R3, (A_coul₁ z k - A_coul₂ z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2 := by
    refine hpyth1.trans_eq ?_
    refine Finset.sum_congr rfl fun k _ =>
      integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (Ad_coul z k + grad3D φd z k) ^ 2 = (A₁ z k - A₂ z k) ^ 2
    rw [hgr_sub z k]
  have hpyth2' :
      (∀ (z : R3) (j : Fin 3), divAniso3D (fun y => h_harm₁ y - h_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_harm₁ z i j - h_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2 := fun hsol => by
    let hd_sol : AnisoMatR 3 := fun z => h_harm₁ z - h_harm₂ z
    let vd : R3 → R3 := fun z => v₁ z - v₂ z
    have hhd_symm : ∀ z : R3, (hd_sol z).IsSymm := fun z => (hh₁h_symm z).sub (hh₂h_symm z)
    have hvd_sub : ∀ k : Fin 3, (fun z : R3 => vd z k) = fun z => v₁ z k - v₂ z k :=
      fun k => funext fun _ => by dsimp only [vd]; simp only [PiLp.sub_apply]
    have hvd_cd2 : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => vd z k) := fun k => by
      rw [hvd_sub k]; exact ((hv₁_cd k).sub (hv₂_cd k)).of_le (by norm_num)
    have hp2 := (sharafutdinov_solenoidal_symGrad_L2_pythagoras_3D hR0_pos
      (fun i j => ((hh₁h_cd i j).sub (hh₂h_cd i j)).of_le (by norm_num))
      hhd_symm hvd_cd2
      (fun z hz => by
        change h_harm₁ z - h_harm₂ z = 0; rw [hsupp_h₁h z hz, hsupp_h₂h z hz, sub_self])
      (fun z hz => by change v₁ z - v₂ z = 0; rw [hsupp_v₁ z hz, hsupp_v₂ z hz, sub_self])
      hsol).2
    refine hp2.trans_eq ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (hd_sol z i j + symGrad3D vd z i j) ^ 2 = (h₁ z i j - h₂ z i j) ^ 2
    have h1 := congrFun (congrFun (hdecomp_h₁ z) i) j
    have h2 := congrFun (congrFun (hdecomp_h₂ z) i) j
    change h₁ z i j = h_harm₁ z i j + symGrad3D v₁ z i j at h1
    change h₂ z i j = h_harm₂ z i j + symGrad3D v₂ z i j at h2
    rw [h1, h2]; unfold symGrad3D
    have hhd_ij : hd_sol z i j = h_harm₁ z i j - h_harm₂ z i j := rfl
    rw [hhd_ij, hvd_sub j, hvd_sub i]
    have hdi : dR3 i (fun y => v₁ y j - v₂ y j) z =
        dR3 i (fun y => v₁ y j) z - dR3 i (fun y => v₂ y j) z :=
      dR3_sub_apply (((hv₁_cd j).of_le (by norm_num)).differentiable one_ne_zero)
        (((hv₂_cd j).of_le (by norm_num)).differentiable one_ne_zero) i z
    have hdj : dR3 j (fun y => v₁ y i - v₂ y i) z =
        dR3 j (fun y => v₁ y i) z - dR3 j (fun y => v₂ y i) z :=
      dR3_sub_apply (((hv₁_cd i).of_le (by norm_num)).differentiable one_ne_zero)
        (((hv₂_cd i).of_le (by norm_num)).differentiable one_ne_zero) j z
    rw [hdi, hdj]; ring
  exact ⟨hpyth2', hpyth1'⟩

/-- **Coordinate-Free Ungauged 30-Parameter (`21` Triclinic Hooke + `6` Background Metric +
`3` Convective/EM Drift) Curved-Ray Finite Sensor-Array Quotient Squared-Log Closure & Triple
Pythagorean Minimum-`L²`-Norm Theorem (`κ ≠ 1`, `0 ≤ ε ≤ 1 / 8`, Zero Gauge Assumption):**
From discrete noisy finite-array arrival times expressed **purely in `seismoEMCurvedFinslerDist3D`**
at `M_minus × M_plus` transceivers on disjoint caps `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`):
- Background reference wave `d_SEM(0, h_m, 0)` (`≤ δ_clock_bg`),
- Coupled background + Christoffel-trace shear wave `d_SEM(0, h_m + K(C_m), 0)` (`≤ δ_clock_sh`),
- Full 30-parameter bidirectional coupled wave `d_SEM(C_m, h_m, A_m)` (`≤ δ_clock_sem`),
recovers `(S_sol₁ - S_sol₂)` in `L²(ℝ³)`, `(K_harm₁ - K_harm₂)` in `L²(ℝ³)`, `(h_harm₁ - h_harm₂)`
across **all 5 derivative levels (`m = 0..4`) of `H⁴(ℝ³)`**, and `(A_coul₁ - A_coul₂)` in `H¹(ℝ³)`,
together with **all three Pythagorean minimum-`L²`-norm guarantees**! -/
theorem ultimate_30param_ungauged_quotient_minimum_norm_closure_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_h K_C L_h L_K L_Q L_A
      M_S0 M_S1 M_SVh0 M_SVh1 M_SVsh0 M_SVsh1 M_F0 M_F1 κ
      h_minus h_plus δ_clock_bg δ_clock_sh δ_clock_sem : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδbg_nn : 0 ≤ δ_clock_bg) (hδsh_nn : 0 ≤ δ_clock_sh) (hδsem_nn : 0 ≤ δ_clock_sem)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLK_nn : 0 ≤ L_K) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hMw_bg_le : (R_Ω * L_h + 1) * ε ≤ 1 / 2)
    (hMw_sh_le : (R_Ω * ((L_h + L_K) / 2) + 1) * (2 * ε) ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1)
    (hMSVh0_nn : 0 ≤ M_SVh0) (hMSVh1_nn : 0 ≤ M_SVh1)
    (hMSVsh0_nn : 0 ≤ M_SVsh0) (hMSVsh1_nn : 0 ≤ M_SVsh1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ S_sol₁ S_sol₂ : HookeField3D}
    {T₁ T₂ : SymTensor3Field3D}
    {h₁ h₂ h_harm₁ h_harm₂ K_harm₁ K_harm₂ : AnisoMatR 3}
    {A₁ A₂ A_coul₁ A_coul₂ v₁ v₂ w₁ w₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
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
    (hS₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₁ z))
    (hS₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₂ z))
    (hS₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₁ z i j k l))
    (hS₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₂ z i j k l))
    (hT₁_cd : ∀ i j k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => T₁ z i j k))
    (hT₂_cd : ∀ i j k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => T₂ z i j k))
    (hsupp_S₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₁ z i j k l = 0)
    (hsupp_S₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₂ z i j k l = 0)
    (hsupp_T₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T₁ z i j k = 0)
    (hsupp_T₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T₂ z i j k = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D S_sol₁) (hdiv_S₂ : IsDivFreeSym4_3D S_sol₂)
    (hdecomp_S₁ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₁ z) i j k l = S_sol₁ z i j k l + symGrad3To4_3D T₁ z i j k l)
    (hdecomp_S₂ : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₂ z) i j k l = S_sol₂ z i j k l + symGrad3To4_3D T₂ z i j k l)
    (hh₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h_harm₁ z i j))
    (hh₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h_harm₂ z i j))
    (hh₁h_symm : ∀ z : R3, (h_harm₁ z).IsSymm)
    (hh₂h_symm : ∀ z : R3, (h_harm₂ z).IsSymm)
    (hsupp_h₁h : ∀ z : R3, R_0 < ‖z‖ → h_harm₁ z = 0)
    (hsupp_h₂h : ∀ z : R3, R_0 < ‖z‖ → h_harm₂ z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hsupp_v₁ : ∀ z : R3, R_0 < ‖z‖ → v₁ z = 0)
    (hsupp_v₂ : ∀ z : R3, R_0 < ‖z‖ → v₂ z = 0)
    (hdecomp_h₁ : ∀ z : R3, h₁ z = h_harm₁ z + symGrad3D v₁ z)
    (hdecomp_h₂ : ∀ z : R3, h₂ z = h_harm₂ z + symGrad3D v₂ z)
    (hgauge_h₁ : IsKappaHarmonicGauge3D κ h_harm₁)
    (hgauge_h₂ : IsKappaHarmonicGauge3D κ h_harm₂)
    (hKh₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_harm₁ z j l))
    (hKh₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K_harm₂ z j l))
    (hsupp_Kh₁ : ∀ z : R3, R_0 < ‖z‖ → K_harm₁ z = 0)
    (hsupp_Kh₂ : ∀ z : R3, R_0 < ‖z‖ → K_harm₂ z = 0)
    (hw₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => w₁ z k))
    (hw₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => w₂ z k))
    (hdecomp_K₁ : ∀ z : R3, christoffelTracePt3D (C₁ z) = K_harm₁ z + symGrad3D w₁ z)
    (hdecomp_K₂ : ∀ z : R3, christoffelTracePt3D (C₂ z) = K_harm₂ z + symGrad3D w₂ z)
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ K_harm₁)
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ K_harm₂)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A_coul₁ z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A_coul₂ z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A_coul₁ z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A_coul₂ z = 0)
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hsupp_φ₁ : ∀ z : R3, R_0 < ‖z‖ → φ₁ z = 0)
    (hsupp_φ₂ : ∀ z : R3, R_0 < ‖z‖ → φ₂ z = 0)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A_coul₁ z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A_coul₂ z + grad3D φ₂ z)
    (hdiv_A₁c : ∀ z : R3, divVec3D A_coul₁ z = 0)
    (hdiv_A₂c : ∀ z : R3, divVec3D A_coul₂ z = 0)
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
    (hS₁_bd : ∀ (z : R3) (i j k l : Fin 3), |S_sol₁ z i j k l| ≤ M_S0)
    (hS₂_bd : ∀ (z : R3) (i j k l : Fin 3), |S_sol₂ z i j k l| ≤ M_S0)
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3), |dR3 m (fun y => S_sol₁ y i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3), |dR3 m (fun y => S_sol₂ y i j k l) z| ≤ M_S1)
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
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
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
          48 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          2 * (δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          48 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2) < 1)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2))
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let δ_bg_cont := δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let δ_sem_cont := δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_sem_cont + 2 * δ_bg_cont + 48 * R_Ω * C_sub * ε ^ 2
    let δ_mag := δ_sem_cont + 12 * R_Ω * C_sub * ε ^ 2
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let δ_bg_r := δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let η_bg_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_bg_r + 24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2)
    let A_SVh := (1 + (2 * M_SVh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVh := 9 * (((A_SVh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVh1 ^ 2) / θ_α2 ^ 2)
    let δ_sh_r := δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)
    let η_sh_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_sh_r + 24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2) + 1) ^ 2) * (2 * ε) ^ 2)
    let A_SVsh := (1 + (2 * M_SVsh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVsh := 9 * (((A_SVsh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVsh1 ^ 2) / θ_α2 ^ 2)
    let η_1_curv := (80 * R_0 ^ 2 / α2) * δ_mag
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol₁ z i j k l - S_sol₂ z i j k l) ^ 2) ≤
      C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) ∧
    ((∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K_harm₁ z j l - K_harm₂ z j l) ^ 2) ≤
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2)) +
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2))) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_harm₁ z i j - h_harm₂ z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3,
        ∫ z : R3, (dR3 a (fun y => h_harm₁ y i j - h_harm₂ y i j) z) ^ 2) ≤
      729 * R_0 ^ 6 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (fun y => h_harm₁ y i j - h_harm₂ y i j)) z) ^ 2) ≤
      81 * R_0 ^ 4 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
        ∫ z : R3, (dR3 a (dR3 b (dR3 c (fun y => h_harm₁ y i j - h_harm₂ y i j))) z) ^ 2) ≤
      9 * R_0 ^ 2 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h_harm₁ y i j - h_harm₂ y i j)))) z) ^ 2) ≤
      K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤
      C_F / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A_coul₁ z k - A_coul₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A_coul₁ y k - A_coul₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (S_sol₁ z i j k l - S_sol₂ z i j k l) ^ 2) ≤
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2) ∧
    ((∀ (z : R3) (j : Fin 3), divAniso3D (fun y => h_harm₁ y - h_harm₂ y) z j = 0) →
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h_harm₁ z i j - h_harm₂ z i j) ^ 2) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁ z i j - h₂ z i j) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A_coul₁ z k - A_coul₂ z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) := by
  intro L M_w C_sub δ_bg_cont δ_sem_cont δ_ray4 δ_mag α4 θ_α4 η_4_curv A_4 C_stab4
    α2 θ_α2 δ_bg_r η_bg_disc A_SVh C_SVh δ_sh_r η_sh_disc A_SVsh C_SVsh η_1_curv A_F C_F K_κ
  have hR_pos : 0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  have hε_le_qtr : ε ≤ 1 / 4 := hε_le.trans (by norm_num)
  have h2ε_nn : 0 ≤ 2 * ε := mul_nonneg (by norm_num) hε_nn
  have h2ε_le_qtr : 2 * ε ≤ 1 / 4 := by linarith only [hε_le]
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  -- 1. Transfer discrete Channel-1 and Channel-3 arrays to continuous disjoint-patch bounds:
  have h0_Qbd : ∀ (z θ : R3), ‖θ‖ = 1 →
      |longitudinalQuarticPt3D ((fun _ _ _ _ _ => 0 : HookeField3D) z) θ| ≤ ε := fun _ _ _ => by
    have hz : longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) = fun _ => 0 := by
      funext _; unfold longitudinalQuarticPt3D; simp
    change |longitudinalQuarticPt3D (fun _ _ _ _ => (0 : ℝ)) _| ≤ ε
    rw [hz, abs_zero]; exact hε_nn
  have h0_Abd : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ ε := fun _ => by
    simp only [Pi.zero_apply, norm_zero]; exact hε_nn
  have hpatch_bg := discrete_array_to_disjoint_patch_seismoEMCurvedFinslerDist3D
    hε_nn hε_le
    (fun _ _ _ _ => continuous_const) (fun _ _ _ _ => continuous_const)
    (fun i j => (hh₁_cd i j).continuous) (fun i j => (hh₂_cd i j).continuous)
    (fun _ => continuous_const) (fun _ => continuous_const)
    hh₁_op hh₂_op h0_Qbd h0_Qbd h0_Abd h0_Abd
    hP_in hQ_in hP_mesh hQ_mesh hbg_fwd_disc hbg_rev_disc
  have hpatch_sem := discrete_array_to_disjoint_patch_seismoEMCurvedFinslerDist3D
    hε_nn hε_le
    (fun i j k l => (hC₁_cd i j k l).continuous) (fun i j k l => (hC₂_cd i j k l).continuous)
    (fun i j => (hh₁_cd i j).continuous) (fun i j => (hh₂_cd i j).continuous)
    (fun k => (hA₁_cd k).continuous) (fun k => (hA₂_cd k).continuous)
    hh₁_op hh₂_op hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    hP_in hQ_in hP_mesh hQ_mesh hsem_fwd_disc hsem_rev_disc
  have hL_nn : 0 ≤ Real.sqrt (1 + 2 * ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hδbg_cont_nn : 0 ≤ δ_bg_cont :=
    add_nonneg hδbg_nn (mul_nonneg (mul_nonneg (by norm_num) hL_nn) (add_nonneg hhm_nn hhp_nn))
  have hδsem_cont_nn : 0 ≤ δ_sem_cont :=
    add_nonneg hδsem_nn (mul_nonneg (mul_nonneg (by norm_num) hL_nn) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨hdisj, _, hcap_I4, hcap_I1⟩ := coupled_seismoEM_disjoint_patch_xray_decoupling_3D
    hR0_pos hR0_core hcap_ap hcap_le hδbg_cont_nn hδsem_cont_nn hε_nn hε_le
    hKh_nn hKC_nn hLh_nn hLQ_nn hLA_nn hθ₀
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    (fun i j => (hh₁_cd i j).of_le (by norm_num))
    (fun i j => (hh₂_cd i j).of_le (by norm_num))
    (fun k => (hA₁_cd k).of_le (by norm_num))
    (fun k => (hA₂_cd k).of_le (by norm_num))
    hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
    hh₁_bd hh₂_bd hh₁_op hh₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
    hh₁_lip hh₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
    (fun p hp q hq => (hpatch_bg p hp q hq).1)
    (fun p hp q hq => (hpatch_sem p hp q hq).1)
    (fun p hp q hq => (hpatch_sem p hp q hq).2)
  have hCsub_nn : 0 ≤ C_sub :=
    add_nonneg (by norm_num) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hδ4_nn : 0 ≤ δ_ray4 :=
    add_nonneg
      (add_nonneg (mul_nonneg (by norm_num) hδsem_cont_nn) (mul_nonneg (by norm_num) hδbg_cont_nn))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  have hδmag_nn : 0 ≤ δ_mag :=
    add_nonneg hδsem_cont_nn
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  -- 2. Order-4 solenoidal projection S_sol₁ - S_sol₂ + Order-4 Pythagoras:
  have hT₁_cd1 : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T₁ z i j k) :=
    fun i j k => (hT₁_cd i j k).of_le (by norm_num)
  have hT₂_cd1 : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T₂ z i j k) :=
    fun i j k => (hT₂_cd i j k).of_le (by norm_num)
  have hcap_S : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S_sol₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S_sol₂) x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₁_cd i j k l).continuous) hT₁_cd1 hsupp_S₁ hsupp_T₁ hdecomp_S₁ x θ hθ,
      ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₂_cd i j k l).continuous) hT₂_cd1 hsupp_S₂ hsupp_T₂ hdecomp_S₂ x θ hθ]
    exact hcap_I4 θ x hθ hdir hx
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
          dR3 l (fun y => S_sol₁ y i j k l) z - dR3 l (fun y => S_sol₂ y i j k l) z :=
      fun l => dR3_sub_apply ((hS₁_cd i j k l).differentiable one_ne_zero)
        ((hS₂_cd i j k l).differentiable one_ne_zero) l z
    simp_rw [hterm, Finset.sum_sub_distrib, hdiv_S₁ z i j k, hdiv_S₂ z i j k, sub_self]
  have hpyth4 := (sym4_solenoidal_symGrad3To4_L2_pythagoras_3D hR0_pos hSd_sym
    (fun i j k l => (hS₁_cd i j k l).sub (hS₂_cd i j k l))
    (fun i j k => (hT₁_cd1 i j k).sub (hT₂_cd1 i j k))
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
      unfold symGrad3To4_3D; dsimp only [Sd_sol, Td]
      rw [dR3_sub_apply ((hT₁_cd1 j k l).differentiable one_ne_zero)
          ((hT₂_cd1 j k l).differentiable one_ne_zero) i z,
        dR3_sub_apply ((hT₁_cd1 i k l).differentiable one_ne_zero)
          ((hT₂_cd1 i k l).differentiable one_ne_zero) j z,
        dR3_sub_apply ((hT₁_cd1 i j l).differentiable one_ne_zero)
          ((hT₂_cd1 i j l).differentiable one_ne_zero) k z,
        dR3_sub_apply ((hT₁_cd1 i j k).differentiable one_ne_zero)
          ((hT₂_cd1 i j k).differentiable one_ne_zero) l z]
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
  -- 3. 5-level H⁴ Sobolev jet of h_harm₁ - h_harm₂ via Channel 1 + 4-way unification bridge:
  have h0_cd2 : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z : R3 => (0 : R3 → R3) z k) :=
    fun _ => contDiff_const
  have h0_supp : ∀ z : R3, R_0 < ‖z‖ → (0 : R3 → R3) z = 0 := fun _ _ => rfl
  have h0_decomp : ∀ z : R3, (0 : R3 → R3) z = (0 : R3 → R3) z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  have h0_div : ∀ z : R3, divVec3D (0 : R3 → R3) z = 0 := by
    intro z; unfold divVec3D; simp [dR3]
  have h0_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y : R3 => ⟪θ, (0 : R3 → R3) y⟫) z w| ≤ ((0 : ℝ) * ε) * ‖w‖ := by
    intro _ _ _ _; simp
  have h0_lip2 : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y : R3 => ⟪θ, (0 : R3 → R3) y⟫) z w| ≤ ((0 : ℝ) * (2 * ε)) * ‖w‖ := by
    intro _ _ _ _; simp
  have h0_Fbd : ∀ (z : R3) (i j : Fin 3), |curl3D (0 : R3 → R3) z i j| ≤ (0 : ℝ) := by
    intro z i j; unfold curl3D; simp [dR3]
  have h0_Fd : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => curl3D (0 : R3 → R3) y i j) z| ≤ (0 : ℝ) := by
    intro z i j k; unfold curl3D; simp [dR3]
  have hbg_rand_eq : ∀ (h : AnisoMatR 3) (p q : R3),
      seismoEMCurvedFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) (fun _ _ _ _ _ => 0) h 0 p q =
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h z) 0 p q :=
    fun h p q => (seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
      (Metric.closedBall (0 : R3) R_Ω) (fun _ _ _ _ _ => 0) h 0 p q).2.2.1
  have hbg_fwd_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) 0 (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) 0 (P_minus i) (Q_plus j)| ≤
        δ_clock_bg := fun i j => by
    rw [← hbg_rand_eq h₁, ← hbg_rand_eq h₂]; exact hbg_fwd_disc i j
  have hbg_rev_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) 0 (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) 0 (Q_plus j) (P_minus i)| ≤
        δ_clock_bg := fun i j => by
    rw [← hbg_rand_eq h₁, ← hbg_rand_eq h₂]; exact hbg_rev_disc i j
  have hMw_bg0 : (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) * ε ≤ 1 / 2 := by
    simp only [mul_zero, add_zero]; exact hMw_bg_le
  have hη_bg_pos0 : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) := by
    simp only [mul_zero, add_zero]; exact hη_bg_pos
  have hη_bg_lt1_0 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) < 1 := by
    simp only [mul_zero, add_zero]; exact hη_bg_lt1
  obtain ⟨_, hm0, hm1, hm2, hm3, hm4, _, _⟩ :=
    ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D
      (L_grad := L_h) (L_A := 0) (M_F0 := 0) (M_F1 := 0)
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδbg_nn hhm_nn hhp_nn hε_nn hε_le_qtr
      hLh_nn le_rfl hMw_bg0 hMSVh0_nn hMSVh1_nn le_rfl le_rfl hκ hθ₀
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      h0_cd2 h0_cd2 h0_supp h0_supp
      hh₁h_cd hh₂h_cd hsupp_h₁h hsupp_h₂h
      h0_cd2 h0_cd2 h0_supp h0_supp
      hv₁_cd hv₂_cd contDiff_const contDiff_const
      hdecomp_h₁ hdecomp_h₂ h0_decomp h0_decomp
      ⟨hgauge_h₁, h0_div⟩ ⟨hgauge_h₂, h0_div⟩
      hh₁_op hh₂_op hh₁_lip hh₂_lip hSVh₁_bd hSVh₂_bd hSVh₁_d hSVh₂_d
      h0_Abd h0_Abd h0_lip h0_lip h0_Fbd h0_Fbd h0_Fd h0_Fd
      hP_in hQ_in hP_mesh hQ_mesh hbg_fwd_rand hbg_rev_rand hη_bg_pos0 hη_bg_lt1_0
  have hη_bg_eq : (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_bg_r + 24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) =
      η_bg_disc := by dsimp only [η_bg_disc]; ring
  rw [hη_bg_eq] at hm0 hm1 hm2 hm3 hm4
  -- 4. Coupled shear-trace channel h_m + K(C_m) + background subtraction → K_harm₁ - K_harm₂ L²:
  let hsh₁ : AnisoMatR 3 := fun z => h₁ z + christoffelTracePt3D (C₁ z)
  let hsh₂ : AnisoMatR 3 := fun z => h₂ z + christoffelTracePt3D (C₂ z)
  let hsh_harm₁ : AnisoMatR 3 := fun z => h_harm₁ z + K_harm₁ z
  let hsh_harm₂ : AnisoMatR 3 := fun z => h_harm₂ z + K_harm₂ z
  let vw₁ : R3 → R3 := fun z => v₁ z + w₁ z
  let vw₂ : R3 → R3 := fun z => v₂ z + w₂ z
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => christoffelTracePt3D (C₁ z) j l) :=
    fun j l => by
      have heq : (fun z : R3 => christoffelTracePt3D (C₁ z) j l) =
          fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
        funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]; exact ((hC₁_cd 0 j 0 l).add (hC₁_cd 1 j 1 l)).add (hC₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => christoffelTracePt3D (C₂ z) j l) :=
    fun j l => by
      have heq : (fun z : R3 => christoffelTracePt3D (C₂ z) j l) =
          fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
        funext z; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
      rw [heq]; exact ((hC₂_cd 0 j 0 l).add (hC₂_cd 1 j 1 l)).add (hC₂_cd 2 j 2 l)
  have hsh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hsh₁ z i j) :=
    fun i j => (hh₁_cd i j).add (hK₁_cd i j)
  have hsh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hsh₂ z i j) :=
    fun i j => (hh₂_cd i j).add (hK₂_cd i j)
  have hsh₁_symm : ∀ z : R3, (hsh₁ z).IsSymm := fun z => by
    have hKsym : (christoffelTracePt3D (C₁ z)).IsSymm := by
      rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply]
      unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₁ z).2.2 _ l _ j]
    exact (hh₁_symm z).add hKsym
  have hsh₂_symm : ∀ z : R3, (hsh₂ z).IsSymm := fun z => by
    have hKsym : (christoffelTracePt3D (C₂ z)).IsSymm := by
      rw [Matrix.IsSymm]; ext j l; dsimp only [Matrix.transpose_apply]
      unfold christoffelTracePt3D; simp only [Fin.sum_univ_three, (hH₂ z).2.2 _ l _ j]
    exact (hh₂_symm z).add hKsym
  have hsh₁_supp : ∀ z : R3, R_0 < ‖z‖ → hsh₁ z = 0 := fun z hz => by
    ext j l; dsimp only [hsh₁, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C₁ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_C₁ z hz]
    rw [hsupp_h₁ z hz, hK0]; simp
  have hsh₂_supp : ∀ z : R3, R_0 < ‖z‖ → hsh₂ z = 0 := fun z hz => by
    ext j l; dsimp only [hsh₂, Matrix.add_apply, Matrix.zero_apply]
    have hK0 : christoffelTracePt3D (C₂ z) j l = 0 := by
      unfold christoffelTracePt3D; simp [hsupp_C₂ z hz]
    rw [hsupp_h₂ z hz, hK0]; simp
  have hshh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hsh_harm₁ z i j) :=
    fun i j => (hh₁h_cd i j).add (hKh₁_cd i j)
  have hshh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => hsh_harm₂ z i j) :=
    fun i j => (hh₂h_cd i j).add (hKh₂_cd i j)
  have hshh₁_supp : ∀ z : R3, R_0 < ‖z‖ → hsh_harm₁ z = 0 := fun z hz => by
    change h_harm₁ z + K_harm₁ z = 0; rw [hsupp_h₁h z hz, hsupp_Kh₁ z hz, add_zero]
  have hshh₂_supp : ∀ z : R3, R_0 < ‖z‖ → hsh_harm₂ z = 0 := fun z hz => by
    change h_harm₂ z + K_harm₂ z = 0; rw [hsupp_h₂h z hz, hsupp_Kh₂ z hz, add_zero]
  have hvw₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => vw₁ z k) :=
    fun k => by
      have heq : (fun z : R3 => vw₁ z k) = fun z => v₁ z k + w₁ z k :=
        funext fun z => by dsimp only [vw₁]; simp
      rw [heq]; exact (hv₁_cd k).add (hw₁_cd k)
  have hvw₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => vw₂ z k) :=
    fun k => by
      have heq : (fun z : R3 => vw₂ z k) = fun z => v₂ z k + w₂ z k :=
        funext fun z => by dsimp only [vw₂]; simp
      rw [heq]; exact (hv₂_cd k).add (hw₂_cd k)
  have hdecomp_sh₁ : ∀ z : R3, hsh₁ z = hsh_harm₁ z + symGrad3D vw₁ z := fun z => by
    dsimp only [hsh₁, hsh_harm₁, vw₁]
    rw [hdecomp_h₁ z, hdecomp_K₁ z,
      symGrad3D_add_of_contDiff (fun k => (hv₁_cd k).of_le (by norm_num))
        (fun k => (hw₁_cd k).of_le (by norm_num)) z]
    abel
  have hdecomp_sh₂ : ∀ z : R3, hsh₂ z = hsh_harm₂ z + symGrad3D vw₂ z := fun z => by
    dsimp only [hsh₂, hsh_harm₂, vw₂]
    rw [hdecomp_h₂ z, hdecomp_K₂ z,
      symGrad3D_add_of_contDiff (fun k => (hv₂_cd k).of_le (by norm_num))
        (fun k => (hw₂_cd k).of_le (by norm_num)) z]
    abel
  have hgauge_sh₁ : IsKappaHarmonicGauge3D κ hsh_harm₁ :=
    isKappaHarmonicGauge3D_add_of_contDiff (fun i j => (hh₁h_cd i j).of_le (by norm_num))
      (fun i j => (hKh₁_cd i j).of_le (by norm_num)) hgauge_h₁ hgauge_K₁
  have hgauge_sh₂ : IsKappaHarmonicGauge3D κ hsh_harm₂ :=
    isKappaHarmonicGauge3D_add_of_contDiff (fun i j => (hh₂h_cd i j).of_le (by norm_num))
      (fun i j => (hKh₂_cd i j).of_le (by norm_num)) hgauge_h₂ hgauge_K₂
  have hsh₁_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((hsh₁ z).mulVec u₂.ofLp)| ≤ (2 * ε) * ‖u₁‖ * ‖u₂‖ :=
    fun z u₁ u₂ => by
      dsimp only [hsh₁]; rw [Matrix.add_mulVec, dotProduct_add]
      calc |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp) +
              dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)|
          ≤ |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| +
              |dotProduct u₁.ofLp ((christoffelTracePt3D (C₁ z)).mulVec u₂.ofLp)| := abs_add_le _ _
        _ ≤ ε * ‖u₁‖ * ‖u₂‖ + ε * ‖u₁‖ * ‖u₂‖ := add_le_add (hh₁_op z u₁ u₂) (hK₁_op z u₁ u₂)
        _ = (2 * ε) * ‖u₁‖ * ‖u₂‖ := by ring
  have hsh₂_op : ∀ (z u₁ u₂ : R3),
      |dotProduct u₁.ofLp ((hsh₂ z).mulVec u₂.ofLp)| ≤ (2 * ε) * ‖u₁‖ * ‖u₂‖ :=
    fun z u₁ u₂ => by
      dsimp only [hsh₂]; rw [Matrix.add_mulVec, dotProduct_add]
      calc |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp) +
              dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)|
          ≤ |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| +
              |dotProduct u₁.ofLp ((christoffelTracePt3D (C₂ z)).mulVec u₂.ofLp)| := abs_add_le _ _
        _ ≤ ε * ‖u₁‖ * ‖u₂‖ + ε * ‖u₁‖ * ‖u₂‖ := add_le_add (hh₂_op z u₁ u₂) (hK₂_op z u₁ u₂)
        _ = (2 * ε) * ‖u₁‖ * ‖u₂‖ := by ring
  have hQsh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ hsh₁) z w| ≤ (((L_h + L_K) / 2) * (2 * ε)) * ‖w‖ :=
    rayDirQuad_sum_fderiv_le_of_contDiff
      (fun i j => (hh₁_cd i j).of_le (by norm_num))
      (fun i j => (hK₁_cd i j).of_le (by norm_num)) hh₁_lip hQK₁_lip
  have hQsh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ hsh₂) z w| ≤ (((L_h + L_K) / 2) * (2 * ε)) * ‖w‖ :=
    rayDirQuad_sum_fderiv_le_of_contDiff
      (fun i j => (hh₂_cd i j).of_le (by norm_num))
      (fun i j => (hK₂_cd i j).of_le (by norm_num)) hh₂_lip hQK₂_lip
  have h0_Abd2 : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ 2 * ε := fun _ => by
    simp only [Pi.zero_apply, norm_zero]; exact h2ε_nn
  have hsh_fwd_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + hsh₁ z) 0 (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + hsh₂ z) 0 (P_minus i) (Q_plus j)| ≤
        δ_clock_sh := fun i j => by
    rw [← hbg_rand_eq hsh₁, ← hbg_rand_eq hsh₂]; exact hsh_fwd_disc i j
  have hsh_rev_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + hsh₁ z) 0 (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + hsh₂ z) 0 (Q_plus j) (P_minus i)| ≤
        δ_clock_sh := fun i j => by
    rw [← hbg_rand_eq hsh₁, ← hbg_rand_eq hsh₂]; exact hsh_rev_disc i j
  have hMw_sh0 : (R_Ω * ((L_h + L_K) / 2 + 2 * (0 : ℝ)) + 1) * (2 * ε) ≤ 1 / 2 := by
    simp only [mul_zero, add_zero]; exact hMw_sh_le
  have hη_sh_pos0 : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2 + 2 * (0 : ℝ)) + 1) ^ 2) * (2 * ε) ^ 2) := by
    simp only [mul_zero, add_zero]; exact hη_sh_pos
  have hη_sh_lt1_0 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2 + 2 * (0 : ℝ)) + 1) ^ 2) *
          (2 * ε) ^ 2) < 1 := by
    simp only [mul_zero, add_zero]; exact hη_sh_lt1
  have hLhK_nn : 0 ≤ (L_h + L_K) / 2 := div_nonneg (add_nonneg hLh_nn hLK_nn) (by norm_num)
  obtain ⟨_, hm0_sh, _, _, _, _, _, _⟩ :=
    ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D
      (ε := 2 * ε) (L_grad := (L_h + L_K) / 2) (L_A := 0) (M_F0 := 0) (M_F1 := 0)
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδsh_nn hhm_nn hhp_nn h2ε_nn h2ε_le_qtr
      hLhK_nn le_rfl hMw_sh0 hMSVsh0_nn hMSVsh1_nn le_rfl le_rfl hκ hθ₀
      hsh₁_cd hsh₂_cd hsh₁_symm hsh₂_symm hsh₁_supp hsh₂_supp
      h0_cd2 h0_cd2 h0_supp h0_supp
      hshh₁_cd hshh₂_cd hshh₁_supp hshh₂_supp
      h0_cd2 h0_cd2 h0_supp h0_supp
      hvw₁_cd hvw₂_cd contDiff_const contDiff_const
      hdecomp_sh₁ hdecomp_sh₂ h0_decomp h0_decomp
      ⟨hgauge_sh₁, h0_div⟩ ⟨hgauge_sh₂, h0_div⟩
      hsh₁_op hsh₂_op hQsh₁_lip hQsh₂_lip hSVsh₁_bd hSVsh₂_bd hSVsh₁_d hSVsh₂_d
      h0_Abd2 h0_Abd2 h0_lip2 h0_lip2 h0_Fbd h0_Fbd h0_Fd h0_Fd
      hP_in hQ_in hP_mesh hQ_mesh hsh_fwd_rand hsh_rev_rand hη_sh_pos0 hη_sh_lt1_0
  have hη_sh_eq : (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_sh_r + 24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2 + 2 * (0 : ℝ)) + 1) ^ 2) *
        (2 * ε) ^ 2) = η_sh_disc := by dsimp only [η_sh_disc]; ring
  rw [hη_sh_eq] at hm0_sh
  have hK_L2 : (∑ j : Fin 3, ∑ l : Fin 3, ∫ z : R3, (K_harm₁ z j l - K_harm₂ z j l) ^ 2) ≤
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2)) +
      2 * (6561 * R_0 ^ 8 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2)) :=
    aniso_sub_L2_le_two_sum_L2_3D
      (fun j l => (hh₁h_cd j l).continuous) (fun j l => (hh₂h_cd j l).continuous)
      (fun j l => (hKh₁_cd j l).continuous) (fun j l => (hKh₂_cd j l).continuous)
      hsupp_h₁h hsupp_h₂h hsupp_Kh₁ hsupp_Kh₂ hm0_sh hm0
  -- 5. Order-1 Coulomb drift & vorticity H¹ recovery + Helmholtz & Sharafutdinov Pythagoras:
  obtain ⟨hcurl_L2, hA_L2, hA_H1⟩ :=
    open_cap_rayTransform1_curl3D_and_coulomb_H1_log_stability_3D
      hR0_pos hη_dir_pos hδmag_nn hMF0_nn hMF1_nn hθ₀
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hA₁c_cd hA₂c_cd hsupp_A₁c hsupp_A₂c
      hφ₁_cd hφ₂_cd hdecomp_A₁ hdecomp_A₂ hdiv_A₁c hdiv_A₂c
      hF₁_bd hF₂_bd hF₁_d hF₂_d hcap_I1 hη1_pos hη1_lt1
  obtain ⟨hpyth2', hpyth1'⟩ := coulomb_and_solenoidal_aniso_L2_pythagoras_diff_3D hR0_pos
    hA₁c_cd hA₂c_cd hφ₁_cd hφ₂_cd hsupp_A₁c hsupp_A₂c hsupp_φ₁ hsupp_φ₂
    hdiv_A₁c hdiv_A₂c hdecomp_A₁ hdecomp_A₂
    hh₁h_cd hh₂h_cd hh₁h_symm hh₂h_symm hv₁_cd hv₂_cd
    hsupp_h₁h hsupp_h₂h hsupp_v₁ hsupp_v₂ hdecomp_h₁ hdecomp_h₂
  exact ⟨hdisj, hS_L2, hK_L2, hm0, hm1, hm2, hm3, hm4, hcurl_L2, hA_L2, hA_H1,
    hpyth4', hpyth2', hpyth1'⟩

/-- **Ultimate Headline 30-Parameter (`21` Triclinic Hooke Elastic Moduli in `L²(ℝ³)` +
`6` Background Metric Components Across All `5` Levels of `H⁴(ℝ³)` + `3` Convective/EM Drift &
Vorticity Components in `H¹(ℝ³)`) True Curved-Ray Finite Sensor-Array Squared-Log Closure
(`κ ≠ 1`, `0 ≤ ε ≤ 1 / 8`, `Γ_- ∩ Γ_+ = ∅`):**
In the `(IsDivFreeSym4_3D, IsKappaHarmonicGauge3D κ, Coulomb)` gauge, discrete noisy arrival times
measured **solely via `seismoEMCurvedFinslerDist3D`** across `Fin M_- × Fin M_+ ⊂ Γ_- × Γ_+`
simultaneously bound **all 81 (`21` independent) Hooke moduli `C₁ - C₂` in `L²(ℝ³)`**, **all 9
(`6` independent) background metric perturbations `h₁ - h₂` across the full 5-level `H⁴(ℝ³)`
Sobolev jet**, and **all 3 drift & vorticity components `A₁ - A₂` in `H¹(ℝ³)`**! -/
theorem ultimate_30param_curved_finsler_discrete_array_L2_H4_H1_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_h K_C L_h L_K L_Q L_A
      M_S0 M_S1 M_SVh0 M_SVh1 M_SVsh0 M_SVsh1 M_F0 M_F1 κ
      h_minus h_plus δ_clock_bg δ_clock_sh δ_clock_sem : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδbg_nn : 0 ≤ δ_clock_bg) (hδsh_nn : 0 ≤ δ_clock_sh) (hδsem_nn : 0 ≤ δ_clock_sem)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    (hKh_nn : 0 ≤ K_h) (hKC_nn : 0 ≤ K_C)
    (hLh_nn : 0 ≤ L_h) (hLK_nn : 0 ≤ L_K) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    (hMw_bg_le : (R_Ω * L_h + 1) * ε ≤ 1 / 2)
    (hMw_sh_le : (R_Ω * ((L_h + L_K) / 2) + 1) * (2 * ε) ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1)
    (hMSVh0_nn : 0 ≤ M_SVh0) (hMSVh1_nn : 0 ≤ M_SVh1)
    (hMSVsh0_nn : 0 ≤ M_SVsh0) (hMSVsh1_nn : 0 ≤ M_SVsh1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D} {h₁ h₂ : AnisoMatR 3} {A₁ A₂ : R3 → R3}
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
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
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
          48 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          2 * (δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          48 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2) < 1)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2))
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω *
            ((2 : ℝ) + 2 * (9 * K_h + 162 * K_C + (R_Ω * (L_h + L_Q + 2 * L_A) + 1)) ^ 2) *
            ε ^ 2) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_h + L_Q + 2 * L_A) + 1
    let C_sub := (2 : ℝ) + 2 * (9 * K_h + 162 * K_C + M_w) ^ 2
    let δ_bg_cont := δ_clock_bg + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let δ_sem_cont := δ_clock_sem + 2 * (Real.sqrt (1 + 2 * ε) + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_sem_cont + 2 * δ_bg_cont + 48 * R_Ω * C_sub * ε ^ 2
    let δ_mag := δ_sem_cont + 12 * R_Ω * C_sub * ε ^ 2
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let δ_bg_r := δ_clock_bg + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let η_bg_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_bg_r + 24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2)
    let A_SVh := (1 + (2 * M_SVh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVh := 9 * (((A_SVh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVh1 ^ 2) / θ_α2 ^ 2)
    let δ_sh_r := δ_clock_sh + 2 * (Real.sqrt (1 + 2 * ε) + 2 * ε) * (h_minus + h_plus)
    let η_sh_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_sh_r + 24 * R_Ω * (5 + 9 * (R_Ω * ((L_h + L_K) / 2) + 1) ^ 2) * (2 * ε) ^ 2)
    let A_SVsh := (1 + (2 * M_SVsh0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVsh := 9 * (((A_SVsh ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVsh1 ^ 2) / θ_α2 ^ 2)
    let η_1_curv := (80 * R_0 ^ 2 / α2) * δ_mag
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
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
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1_curv)) ^ 2) := by
  intro L M_w C_sub δ_bg_cont δ_sem_cont δ_ray4 δ_mag α4 θ_α4 η_4_curv A_4 C_stab4
    α2 θ_α2 δ_bg_r η_bg_disc A_SVh C_SVh δ_sh_r η_sh_disc A_SVsh C_SVsh η_1_curv A_F C_F K_κ
  let S₁ : HookeField3D := fun z => symHooke4Pt3D (C₁ z)
  let S₂ : HookeField3D := fun z => symHooke4Pt3D (C₂ z)
  let K₁ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₁ z)
  let K₂ : AnisoMatR 3 := fun z => christoffelTracePt3D (C₂ z)
  let T0 : SymTensor3Field3D := fun _ _ _ _ => 0
  have hS₁_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₁ z i j k l) :=
    fun i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      exact ((((hC₁_cd i j k l).of_le (by norm_num)).add
        ((hC₁_cd i k l j).of_le (by norm_num))).add
        ((hC₁_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₂_cd1 : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S₂ z i j k l) :=
    fun i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      exact ((((hC₂_cd i j k l).of_le (by norm_num)).add
        ((hC₂_cd i k l j).of_le (by norm_num))).add
        ((hC₂_cd i l j k).of_le (by norm_num))).div_const 3
  have hS₁_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₁ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₁]; unfold symHooke4Pt3D
      rw [hsupp_C₁ z hz i j k l, hsupp_C₁ z hz i k l j, hsupp_C₁ z hz i l j k]; norm_num
  have hS₂_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S₂ z i j k l = 0 :=
    fun z hz i j k l => by
      dsimp only [S₂]; unfold symHooke4Pt3D
      rw [hsupp_C₂ z hz i j k l, hsupp_C₂ z hz i k l j, hsupp_C₂ z hz i l j k]; norm_num
  have hK₁_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₁ z j l) := fun j l => by
    have heq : (fun z : R3 => K₁ z j l) = fun z => C₁ z 0 j 0 l + C₁ z 1 j 1 l + C₁ z 2 j 2 l := by
      funext z; dsimp only [K₁]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₁_cd 0 j 0 l).add (hC₁_cd 1 j 1 l)).add (hC₁_cd 2 j 2 l)
  have hK₂_cd : ∀ j l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => K₂ z j l) := fun j l => by
    have heq : (fun z : R3 => K₂ z j l) = fun z => C₂ z 0 j 0 l + C₂ z 1 j 1 l + C₂ z 2 j 2 l := by
      funext z; dsimp only [K₂]; unfold christoffelTracePt3D; simp [Fin.sum_univ_three, add_assoc]
    rw [heq]; exact ((hC₂_cd 0 j 0 l).add (hC₂_cd 1 j 1 l)).add (hC₂_cd 2 j 2 l)
  have hK₁_supp : ∀ z : R3, R_0 < ‖z‖ → K₁ z = 0 := fun z hz => by
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D; simp [hsupp_C₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D; simp [hsupp_C₂ z hz]
  have htriv_S1 : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₁ z) i j k l = S₁ z i j k l + symGrad3To4_3D T0 z i j k l := by
    intro z i j k l; dsimp only [S₁, T0]; unfold symGrad3To4_3D; simp [dR3]
  have htriv_S2 : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C₂ z) i j k l = S₂ z i j k l + symGrad3To4_3D T0 z i j k l := by
    intro z i j k l; dsimp only [S₂, T0]; unfold symGrad3To4_3D; simp [dR3]
  have hsym0 : ∀ z : R3, symGrad3D (0 : R3 → R3) z = 0 := fun z => by
    ext i j; unfold symGrad3D
    have h0 : ∀ k : Fin 3, (fun y : R3 => (0 : R3 → R3) y k) = fun _ => 0 :=
      fun _ => funext fun _ => by simp
    rw [h0 j, h0 i]; simp [dR3]
  have htriv_h1 : ∀ z : R3, h₁ z = h₁ z + symGrad3D (0 : R3 → R3) z := by
    intro z; rw [hsym0 z, add_zero]
  have htriv_h2 : ∀ z : R3, h₂ z = h₂ z + symGrad3D (0 : R3 → R3) z := by
    intro z; rw [hsym0 z, add_zero]
  have htriv_K1 : ∀ z : R3, christoffelTracePt3D (C₁ z) = K₁ z + symGrad3D (0 : R3 → R3) z := by
    intro z; dsimp only [K₁]; rw [hsym0 z, add_zero]
  have htriv_K2 : ∀ z : R3, christoffelTracePt3D (C₂ z) = K₂ z + symGrad3D (0 : R3 → R3) z := by
    intro z; dsimp only [K₂]; rw [hsym0 z, add_zero]
  have htriv_A1 : ∀ z : R3, A₁ z = A₁ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  have htriv_A2 : ∀ z : R3, A₂ z = A₂ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  obtain ⟨hdisj, hS_L2, hK_L2, hm0, hm1, hm2, hm3, hm4, hcurl_L2, hA_L2, hA_H1, _, _, _⟩ :=
    ultimate_30param_ungauged_quotient_minimum_norm_closure_3D
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hhm_nn hhp_nn hδbg_nn hδsh_nn hδsem_nn hε_nn hε_le
      hKh_nn hKC_nn hLh_nn hLK_nn hLQ_nn hLA_nn hMw_bg_le hMw_sh_le
      hMS0_nn hMS1_nn hMSVh0_nn hMSVh1_nn hMSVsh0_nn hMSVsh1_nn hMF0_nn hMF1_nn hκ hθ₀
      hH₁ hH₂ hC₁_cd hC₂_cd hh₁_cd hh₂_cd hh₁_symm hh₂_symm hA₁_cd hA₂_cd
      hsupp_C₁ hsupp_C₂ hsupp_h₁ hsupp_h₂ hsupp_A₁ hsupp_A₂
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₁ z))
      (fun z => isTotallySym4PtR3D_symHooke4Pt3D (hH₂ z))
      hS₁_cd1 hS₂_cd1 (fun _ _ _ => contDiff_const) (fun _ _ _ => contDiff_const)
      hS₁_supp hS₂_supp (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)
      hdiv_S₁ hdiv_S₂ htriv_S1 htriv_S2
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      (fun _ => contDiff_const) (fun _ => contDiff_const)
      (fun _ _ => rfl) (fun _ _ => rfl)
      htriv_h1 htriv_h2 hgauge_h₁ hgauge_h₂
      hK₁_cd hK₂_cd hK₁_supp hK₂_supp
      (fun _ => contDiff_const) (fun _ => contDiff_const)
      htriv_K1 htriv_K2 hgauge_K₁ hgauge_K₂
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ contDiff_const contDiff_const
      (fun _ _ => rfl) (fun _ _ => rfl)
      htriv_A1 htriv_A2 hdiv_A₁ hdiv_A₂
      hh₁_bd hh₂_bd hh₁_op hh₂_op hK₁_op hK₂_op hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
      hh₁_lip hh₂_lip hQK₁_lip hQK₂_lip hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
      hS₁_bd hS₂_bd hS₁_d hS₂_d
      hSVh₁_bd hSVh₂_bd hSVh₁_d hSVh₂_d hSVsh₁_bd hSVsh₂_bd hSVsh₁_d hSVsh₂_d
      hF₁_bd hF₂_bd hF₁_d hF₂_d
      hP_cap hQ_cap hP_mesh hQ_mesh
      hbg_fwd_disc hbg_rev_disc hsh_fwd_disc hsh_rev_disc hsem_fwd_disc hsem_rev_disc
      hη_bg_pos hη_bg_lt1 hη_sh_pos hη_sh_lt1 hη4_pos hη4_lt1 hη1_pos hη1_lt1
  have hdecomp := hookeField_L2_le_symHooke4_and_christoffelTrace_L2_3D hH₁ hH₂
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous) hsupp_C₁ hsupp_C₂
  have hC_L2 : (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) +
      314928 * R_0 ^ 8 * K_κ *
        (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2 + C_SVh / (Real.log (1 / η_bg_disc)) ^ 2) := by
    refine hdecomp.trans ?_
    have h73 : 73 * (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l) ^ 2) ≤
        73 * (C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) :=
      mul_le_mul_of_nonneg_left hS_L2 (by norm_num)
    have h24 : 24 * (∑ j : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l) ^ 2) ≤
        314928 * R_0 ^ 8 * K_κ *
          (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2 + C_SVh / (Real.log (1 / η_bg_disc)) ^ 2) := by
      calc 24 * (∑ j : Fin 3, ∑ l : Fin 3,
              ∫ z : R3, (christoffelTracePt3D (C₁ z) j l - christoffelTracePt3D (C₂ z) j l) ^ 2)
          ≤ 24 * (2 * (6561 * R_0 ^ 8 * K_κ * (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2)) +
              2 * (6561 * R_0 ^ 8 * K_κ * (C_SVh / (Real.log (1 / η_bg_disc)) ^ 2))) :=
            mul_le_mul_of_nonneg_left hK_L2 (by norm_num)
        _ = 314928 * R_0 ^ 8 * K_κ *
              (C_SVsh / (Real.log (1 / η_sh_disc)) ^ 2 +
                C_SVh / (Real.log (1 / η_bg_disc)) ^ 2) := by ring
    exact add_le_add h73 h24
  exact ⟨hdisj, hC_L2, hm0, hm1, hm2, hm3, hm4, hcurl_L2, hA_L2, hA_H1⟩

/-- **Exact 30-Parameter Nonlinear Curved-Ray Potential-Drift Boundary Reciprocity Invisibility:**
Adding `grad3D φ` (`ContDiff ℝ 2 φ`) shifts `seismoEMCurvedFinslerCurveAction3D C h A₀ γ 0 1` by
`φ q - φ p`, leaving `seismoEMCurvedFinslerDist3D Ω C h (A₀ + grad3D φ) p q =
seismoEMCurvedFinslerDist3D Ω C h A₀ p q` whenever `φ p = φ q`! -/
theorem seismoEMCurvedFinslerDist3D_potential_drift_invariance_3D
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 8)
    {C : HookeField3D} {h : AnisoMatR 3} {A₀ : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hh_cont : ∀ i j : Fin 3, Continuous (fun z => h z i j))
    (hA₀_cont : ∀ k : Fin 3, Continuous (fun z => A₀ z k))
    (hh_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {Ω : Set R3} {φ : R3 → ℝ} (hφ : ContDiff ℝ (2 : ℕ∞) φ)
    {p q : R3} (hφ_eq : φ p = φ q) :
    seismoEMCurvedFinslerDist3D Ω C h (fun z => A₀ z + grad3D φ z) p q =
      seismoEMCurvedFinslerDist3D Ω C h A₀ p q := by
  have hact : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      seismoEMCurvedFinslerCurveAction3D C h (fun z => A₀ z + grad3D φ z) γ 0 1 =
        seismoEMCurvedFinslerCurveAction3D C h A₀ γ 0 1 := fun γ ⟨h0, h1, _, hγ⟩ => by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
    have hgr_cont : ∀ k : Fin 3, Continuous (fun z => grad3D φ z k) := fun k => by
      have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
      rw [heq]
      exact (contDiff_nat_dR3 (m := 1) k (hφ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) φ)).continuous
    have hF₀_cont := continuous_seismoEMCurvedFinslerSpeed3D_along_curve
      hε_nn hε_le hC_cont hh_cont hA₀_cont hh_op hQ_bd hγ
    have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
    have hgr_along : Continuous (fun t : ℝ => ⟪grad3D φ (γ t), deriv γ t⟫) := by
      have heq : (fun t : ℝ => ⟪grad3D φ (γ t), deriv γ t⟫) =
          fun t => ∑ k : Fin 3, grad3D φ (γ t) k * deriv γ t k :=
        funext fun _ => inner_R3_eq_sum _ _
      rw [heq]
      exact continuous_finsetSum3D Finset.univ fun k _ =>
        ((hgr_cont k).comp hγ.continuous).mul
          ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
    have hderiv_φ : ∀ t : ℝ, HasDerivAt (φ ∘ γ) ⟪grad3D φ (γ t), deriv γ t⟫ t := fun t => by
      have hdf := (hφ1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt
      have heq : fderiv ℝ φ (γ t) (deriv γ t) = ⟪grad3D φ (γ t), deriv γ t⟫ := by
        rw [inner_R3_eq_sum]
        have hsum : deriv γ t = ∑ k : Fin 3, (deriv γ t k) • e3 k := by
          ext m; fin_cases m <;> simp [e3, Fin.sum_univ_three]
        conv_lhs => rw [hsum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_smul, smul_eq_mul, grad3D_apply, mul_comm]; rfl
      rwa [heq] at hdf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv_φ t) (hgr_along.intervalIntegrable 0 1)
    simp only [Function.comp_apply, h0, h1, hφ_eq, sub_self] at hftc
    unfold seismoEMCurvedFinslerCurveAction3D
    have hpt : (fun t : ℝ => seismoEMCurvedFinslerSpeed3D C h
        (fun z => A₀ z + grad3D φ z) (γ t) (deriv γ t)) =
        fun t => seismoEMCurvedFinslerSpeed3D C h A₀ (γ t) (deriv γ t) +
          ⟪grad3D φ (γ t), deriv γ t⟫ := funext fun t => by
      unfold seismoEMCurvedFinslerSpeed3D; rw [inner_add_left]; ring
    rw [hpt, intervalIntegral.integral_add (hF₀_cont.intervalIntegrable 0 1)
      (hgr_along.intervalIntegrable 0 1), hftc, add_zero]
  unfold seismoEMCurvedFinslerDist3D
  congr 1; ext L
  exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ hγ)⟩,
    fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ hγ).symm⟩⟩

/-- **Complete 6-Fold Universal Curved-Ray 30-Parameter Boundary Rigidity Sharpness & Obstruction
Grand Master Suite:**
Packages **all six** sharp obstructions / phase transitions across our 20-module 3D boundary
rigidity program directly in terms of the universal 30-parameter `seismoEMCurvedFinslerDist3D`:
1. **Order-4 Longitudinal Potential Hooke Kernel (`S_pot = d^s T ≠ 0`):** `I₄(S_pot) ≡ 0`;
2. **6-Parameter Non-Cauchy Transverse-Traceless Skew-Hooke Curved-Ray Invisibility (`W_wit ≠ 0`):**
   `S⁴(W_wit) ≡ 0`, `I₄(W_wit) ≡ 0`, AND
   `seismoEMCurvedFinslerDist3D Ω (C + W_wit) h A p q = seismoEMCurvedFinslerDist3D Ω C h A p q`
   for **every** 30-parameter `(C, h, A)` and **every** `(p, q)`;
3. **Exact Curved-Ray Potential-Drift Boundary Reciprocity Invisibility (`A_pot ≠ 0`):**
   `A_pot 0 0 = 1`, `curl3D A_pot ≡ 0`, AND for **every** `C⁰` `(C, h, A₀)` (`0 ≤ ε ≤ 1 / 8`) and
   **every** boundary pair `p, q ∈ sphere 0 R_Ω`,
   `seismoEMCurvedFinslerDist3D Ω C h (A₀ + A_pot) p q = seismoEMCurvedFinslerDist3D Ω C h A₀ p q`;
4. **Non-Simple Trapping-Shell Full-Boundary Invisibility (`c₁ ≠ c₂`):** `0 < ∫ (c₁ - c₂)²` yet
   `seismoEMCurvedFinslerDist3D Ω 0 (c₁ • 1) 0 p q = seismoEMCurvedFinslerDist3D Ω 0 (c₂ • 1) 0 p q`
   across the **entire** boundary `sphere 0 R_Ω × sphere 0 R_Ω`;
5. **Critical `κ = 1` Potential-Hessian Diffeomorphism Phase Transition (`h_pot ≠ 0`):**
   `IsKappaHarmonicGauge3D 1 h_pot`, `D_SV(h_pot) ≡ 0`, and `I₂(h_pot) ≡ 0`;
6. **Universal Finite-Sensor Under-Sampling (`δ = 0`) Exact Curved-Ray Invisibility on Any
   `S : Finset (R3 × R3)`:** `C_alias ≠ 0` (`D_SV(K(C_alias)) ≠ 0`) has exact flat Euclidean
   `seismoEMCurvedFinslerDist3D Ω C_alias 0 0 e.1 e.2 = ‖e.2 - e.1‖` AND
   `seismoEMCurvedFinslerDist3D Ω 0 (K(C_alias)) 0 e.1 e.2 = ‖e.2 - e.1‖` at every `e ∈ S`! -/
theorem ultimate_30param_curved_finsler_sixfold_sharpness_suite_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 8)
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
            (fun z => christoffelTracePt3D (C_alias z)) 0 e.1 e.2 = ‖e.2 - e.1‖)) := by
  intro Ω
  have hε_le_qtr : ε ≤ 1 / 4 := hε_le.trans (by norm_num)
  have hR0_lt : R_0 < R_Ω := by linarith only [hR0_pos, hR0_core]
  -- 1 & 2: Order-4 potential kernel + 6-parameter non-Cauchy skew-Hooke witness:
  obtain ⟨⟨T, hSpot_sym, hSpot_ray0, hSpot_ne⟩,
      ⟨W_wit, hW_hooke, hW_sym0, hW_ray0, _, hW_ne⟩,
      ⟨c₁, c₂, hL2_pos, hfull_eq⟩,
      ⟨h_pot, _, hgauge1, hh_ne, _, hcurv0, hray0⟩, _⟩ :=
    triclinic_hooke_randers_fivefold_obstruction_suite_3D
      hR0_pos hR0_core hε_pos hε_le_qtr S hS_in
  have hW_sem_inv : ∀ (C : HookeField3D) (h : AnisoMatR 3) (A : R3 → R3) (p q : R3),
      seismoEMCurvedFinslerDist3D Ω
          (fun z i j k l => C z i j k l + W_wit z i j k l) h A p q =
        seismoEMCurvedFinslerDist3D Ω C h A p q := fun C h A p q => by
    have hW_skew : ∀ (z : R3) (i j k l : Fin 3),
        W_wit z i j k l = skewHooke4Pt3D (W_wit z) i j k l := fun z i j k l => by
      unfold skewHooke4Pt3D; rw [hW_sym0 z i j k l, sub_zero]
    have hfn : (fun z i j k l => C z i j k l + W_wit z i j k l) =
        fun z i j k l => C z i j k l + skewHooke4Pt3D (W_wit z) i j k l :=
      funext fun z => funext fun i => funext fun j => funext fun k => funext fun l => by
        rw [← hW_skew z i j k l]
    rw [hfn]
    exact (seismoEMCurvedFinslerDist3D_skewHooke4_invariance Ω C W_wit h A p q).2
  -- 3: Potential-drift boundary reciprocity invisibility witness φ_wit:
  let φ_wit : R3 → ℝ := fun z => z 0 * airyCutoff3D R_0 z
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun w : R3 => w k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hφ_cd2 : ContDiff ℝ (2 : ℕ∞) φ_wit :=
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul (hcut_cd 2)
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
  -- 4: Convert riemDist conformal counterexample to seismoEMCurvedFinslerDist3D:
  have hconf_eq : ∀ (c : R3 → ℝ),
      (fun z : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c z) =
        fun z => (1 + c z) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := fun c => by
    funext z; unfold conformalAniso3D; rw [add_smul, one_smul]
  -- 6: Universal finite-sensor exact invisibility witness C_alias:
  obtain ⟨C_alias, z_star, _, _, _, _, hC_zs, hSV_ne, hexact_qp⟩ :=
    curved_ray_qPFinsler_finite_sensor_exact_invisibility_3D
      hR0_pos hR0_core hε_pos hε_le_qtr S hS_in
  refine ⟨⟨T, hSpot_sym, hSpot_ray0, hSpot_ne⟩,
    ⟨W_wit, hW_hooke, hW_sym0, hW_ray0, hW_sem_inv, hW_ne⟩,
    ⟨φ_wit, hA00, hcurl_pot0, fun C h A₀ hCc hhc hAc hhop hQbd p hp q hq => ?_⟩,
    ⟨c₁, c₂, hL2_pos, fun p hp q hq => ?_⟩,
    ⟨h_pot, hgauge1, hh_ne, fun z => (hcurv0 z).1, fun θ x hθ hx => (hray0 θ x hθ hx).1⟩,
    ⟨C_alias, z_star, hC_zs, hSV_ne, fun e heS => ?_⟩⟩
  · have hp_norm : ‖p‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    have hq_norm : ‖q‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    have hφ_pq : φ_wit p = φ_wit q := by
      rw [hφ_supp p (by rwa [hp_norm]), hφ_supp q (by rwa [hq_norm])]
    exact seismoEMCurvedFinslerDist3D_potential_drift_invariance_3D
      hε_pos.le hε_le hCc hhc hAc hhop hQbd hφ_cd2 hφ_pq
  · rw [(seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
        Ω (fun _ _ _ _ _ => 0) (conformalAniso3D c₁) 0 p q).2.2.2,
      (seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
        Ω (fun _ _ _ _ _ => 0) (conformalAniso3D c₂) 0 p q).2.2.2,
      hconf_eq c₁, hconf_eq c₂]
    exact hfull_eq p hp q hq
  · rw [(seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
        Ω C_alias 0 0 e.1 e.2).2.1,
      (seismoEMCurvedFinslerDist3D_fourfold_unification_bridges
        Ω (fun _ _ _ _ _ => 0) (fun z => christoffelTracePt3D (C_alias z)) 0 e.1 e.2).2.2.2]
    exact ⟨(hexact_qp e heS).1, (hexact_qp e heS).2.2.1⟩

end MathlibExt.Analysis.Scattering.UltimateCurvedFinsler30ParamSeismoEMGrandClosure3D


