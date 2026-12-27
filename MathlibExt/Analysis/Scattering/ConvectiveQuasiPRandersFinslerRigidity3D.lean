/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.VariationalQuasiPFinslerBoundaryRigidity3D

/-!
# Asymmetric Curved-Ray 4th-Order Convective qP–Randers Finsler Boundary Rigidity, Time-Reversal
  Doppler–Elastic Decoupling & 24/30-Parameter Finite-Array Closure (Rung 19)

This module establishes **Rung 19** of the `BDRY-RIGIDITY-3D-PARTIAL` flagship stack, formalizing
3D inverse travel-time tomography for **moving / convecting 21-moduli triclinic elastic solids**
governed by the **asymmetric 1-homogeneous 4th-order qP–Randers Finsler Lagrangian**
`F_{qP, A}(C, A; y, v) = ‖v‖ * √(1 + Q_C(y, ‖v‖⁻¹ • v)) + ⟪A y, v⟫`:

1. **Asymmetric 4th-Order qP–Randers Finsler Speed, Directed Geodesic Distance
   `qPRandersFinslerDist3D` & Exact Unification Bridge (`Section 1`):**
   - `qPRandersFinslerSpeed3D`, `qPRandersFinslerCurveAction3D`, and
     `qPRandersFinslerDist3D Ω C A p q`
     (`sInf` over all globally `C¹` curved trajectories `AdmissibleCurve Ω p q γ` inside `Ω`),
     strictly unifying Rung 18's `qPFinslerDist3D` (`A = 0`) and Rung 5's `randersBoundaryDist3D`
     (`C = isotropicCauchyHookeField3D c`).
   - `qPRandersFinslerDist3D_skewHooke4_invariance`, `qPRandersFinslerDist3D_triangle`, &
     `abs_qPRandersFinslerDist3D_sub_le_endpoints`: exact 6-parameter non-Cauchy skew-Hooke
     variational invariance, **directed asymmetric `C¹` Hermite-cubic Finsler triangle inequality**
     `d(p, r) ≤ d(p, q) + d(q, r)`, and **scale-free `(√(1 + ε) + ε)` two-endpoint Lipschitz
     continuity** requiring only `C⁰` continuity of `(C, A)`.

2. **Bidirectional Legendre-Free Angular Curvature Damping + Doppler Primitive Calibration &
   Time-Reversal Sum/Difference X-Ray Decoupling (`Section 2`):**
   - `qPRanders_rayPrimitive_subEikonal_on_ball` &
     `qPRandersFinslerDist3D_quadratic_calibration_3D`:
     augments `qpRayCalibPotential3D θ R_Ω C` with the convective ray primitive of `⟪θ, A ·⟫` to
     prove two-sided `O(R_Ω ε²)` curved-ray calibration
     `|qPRandersFinslerDist3D Ω C A (x - T • θ) (x + T • θ) - 2 T -
         (1 / 2) ∫_{ℝ} Q_C(x + s θ, θ) ds - ∫_{ℝ} ⟪A(x + s θ), θ⟫ ds| ≤ O(R_Ω ε²)`!
   - `time_reversal_qPRandersFinsler_to_rayTransform4_and_rayTransform1_cap_3D`: bidirectional
     (`Γ_- ↔ Γ_+`, `Γ_- ∩ Γ_+ = ∅`) curved-ray travel times decouple the **even Order-4 elastic
     longitudinal X-ray transform `rayTransform4 (S⁴(C))`** (from `d(p, q) + d(q, p)`) from the
     **odd Order-1 convective Doppler X-ray transform `rayTransform1 A`** (`d(p, q) - d(q, p)`),
     plus explicit non-reciprocity `d(p, q) ≠ d(q, p)`!

3. **24-Parameter (`21` Triclinic Hooke Elastic + `3` Convective Flow/Vorticity) Curved-Ray
   Finite Sensor-Array Squared-Log Recovery (`L² × H¹`) & Ungauged Quotient Closure (`Section 3`):**
   - `curved_ray_convective_24param_hooke_randers_discrete_array_log_stability_3D` &
     `curved_ray_convective_24param_ungauged_quotient_log_stability_3D`: recovers **all 81 (`21`
     independent) triclinic Hooke moduli in `L²(ℝ³)`** AND **all 3 convective flow/vorticity
     components (`A` & `curl3D A`) in `H¹(ℝ³)`** simultaneously from finite discrete transceiver
     arrays on disjoint patches `Γ_- ∩ Γ_+ = ∅`!
   - `curved_ray_qPRanders_potential_flow_exact_reciprocity_invisibility_3D`: proves that any
     compactly supported potential drift `A = grad3D φ` (`φ ∈ C²_c(B(0, R_0))`) leaves
     `qPRandersFinslerDist3D Ω C (A₀ + grad3D φ) p q = qPRandersFinslerDist3D Ω C A₀ p q`
     **identically invariant at every boundary pair `(p, q) ∈ ∂Ω × ∂Ω`**, establishing sharpness of
     Coulomb solenoidality `divVec3D A = 0`!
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

namespace MathlibExt.Analysis.Scattering.ConvectiveQuasiPRandersFinslerRigidity3D

/-! ## Section 1: Asymmetric 1-Homogeneous 4th-Order Convective qP–Randers Finsler Speed, Directed
    Geodesic Distance `qPRandersFinslerDist3D` & Exact Unification Bridge -/

/-- Asymmetric 1-homogeneous 4th-order convective qP–Randers Finsler Lagrangian on `ℝ³ × ℝ³`:
`F_{qP, A}(C, A; y, v) = ‖v‖ * √(1 + Q_C(y, ‖v‖⁻¹ • v)) + ⟪A y, v⟫`. -/
noncomputable def qPRandersFinslerSpeed3D (C : HookeField3D) (A : R3 → R3) (y v : R3) : ℝ :=
  qPFinslerSpeed3D C y v + ⟪A y, v⟫

/-- Directed curved-ray qP–Randers travel-time action along `γ : ℝ → R3`. -/
noncomputable def qPRandersFinslerCurveAction3D
    (C : HookeField3D) (A : R3 → R3) (γ : ℝ → R3) (a b : ℝ) : ℝ :=
  ∫ t in a..b, qPRandersFinslerSpeed3D C A (γ t) (deriv γ t)

/-- **True Nonlinear Directed Variational Curved-Ray 4th-Order Convective qP–Randers Distance:**
Infimum of `qPRandersFinslerCurveAction3D C A γ 0 1` over **all** globally `C¹` curved trajectories
`AdmissibleCurve Ω p q γ` contained in `Ω` joining source `p` to receiver `q`. -/
noncomputable def qPRandersFinslerDist3D
    (Ω : Set R3) (C : HookeField3D) (A : R3 → R3) (p q : R3) : ℝ :=
  sInf {L : ℝ | ∃ γ : ℝ → R3,
    AdmissibleCurve Ω p q γ ∧ L = qPRandersFinslerCurveAction3D C A γ 0 1}

lemma qPRandersFinslerSpeed3D_zero (C : HookeField3D) (A : R3 → R3) (y : R3) :
    qPRandersFinslerSpeed3D C A y 0 = 0 := by
  unfold qPRandersFinslerSpeed3D; simp [qPFinslerSpeed3D_zero]

lemma qPRandersFinslerSpeed3D_smul_nonneg (C : HookeField3D) (A : R3 → R3) (y v : R3)
    {c : ℝ} (hc : 0 ≤ c) :
    qPRandersFinslerSpeed3D C A y (c • v) = c * qPRandersFinslerSpeed3D C A y v := by
  unfold qPRandersFinslerSpeed3D
  rw [qPFinslerSpeed3D_smul_nonneg C y v hc, real_inner_smul_right]
  ring

/-- Near-isotropic metric comparability of `qPRandersFinslerSpeed3D`:
whenever `|Q_C(y, θ)| ≤ ε ≤ 1 / 4` (`‖θ‖ = 1`) and `‖A y‖ ≤ ε`, every `(y, v) ∈ ℝ³ × ℝ³` satisfies
`(1 / 2) * ‖v‖ ≤ qPRandersFinslerSpeed3D C A y v ≤ (√(1 + ε) + ε) * ‖v‖` (strictly positive for
`v ≠ 0`)! -/
lemma qPRandersFinslerSpeed3D_comparability {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (y v : R3) :
    (1 / 2 : ℝ) * ‖v‖ ≤ qPRandersFinslerSpeed3D C A y v ∧
    qPRandersFinslerSpeed3D C A y v ≤ (Real.sqrt (1 + ε) + ε) * ‖v‖ := by
  obtain ⟨hlo, hhi⟩ := qPFinslerSpeed3D_comparability hε_nn hε_le hQ_bd y v
  have hAv_abs : |⟪A y, v⟫| ≤ ε * ‖v‖ :=
    (abs_real_inner_le_norm (A y) v).trans
      (mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg v))
  obtain ⟨hA_lo, hA_hi⟩ := abs_le.mp hAv_abs
  have hεv : ε * ‖v‖ ≤ (1 / 4 : ℝ) * ‖v‖ :=
    mul_le_mul_of_nonneg_right hε_le (norm_nonneg v)
  unfold qPRandersFinslerSpeed3D
  exact ⟨by linarith, by linarith⟩

lemma continuous_qPRandersFinslerSpeed3D_along_curve
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ : ℝ → R3} (hγ : ContDiff ℝ 1 γ) :
    Continuous (fun t : ℝ => qPRandersFinslerSpeed3D C A (γ t) (deriv γ t)) := by
  unfold qPRandersFinslerSpeed3D
  have h1 := continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hγ
  have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ).2
  have h2 : Continuous (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) := by
    have heq : (fun t : ℝ => ⟪A (γ t), deriv γ t⟫) =
        fun t => ∑ k : Fin 3, A (γ t) k * deriv γ t k :=
      funext fun t => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp hγ.continuous).mul
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
  exact h1.add h2

/-- **Exact Unification Bridge Identities:**
1. At zero drift (`A = 0`), `qPRandersFinslerDist3D Ω C 0 p q = qPFinslerDist3D Ω C p q`;
2. On isotropic Cauchy Hooke fields (`C = isotropicCauchyHookeField3D c`, `-1 ≤ c z`),
   `qPRandersFinslerDist3D Ω (isotropicCauchyHookeField3D c) A p q =
      randersBoundaryDist3D Ω (1 + conformalAniso3D c) A p q`! -/
theorem qPRandersFinslerDist3D_unification_bridges (Ω : Set R3) (C : HookeField3D)
    (c : R3 → ℝ) (_hc : ∀ z : R3, -1 ≤ c z) (A : R3 → R3) (p q : R3) :
    qPRandersFinslerDist3D Ω C 0 p q = qPFinslerDist3D Ω C p q ∧
    qPRandersFinslerDist3D Ω (isotropicCauchyHookeField3D c) A p q =
      randersBoundaryDist3D Ω
        (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c z) A p q := by
  refine ⟨?_, ?_⟩
  · have hact : ∀ γ : ℝ → R3,
        qPRandersFinslerCurveAction3D C 0 γ 0 1 = qPFinslerCurveAction3D C γ 0 1 := fun γ => by
      unfold qPRandersFinslerCurveAction3D qPFinslerCurveAction3D qPRandersFinslerSpeed3D
      simp
    unfold qPRandersFinslerDist3D qPFinslerDist3D
    congr 1; ext L
    exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ)⟩,
      fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ).symm⟩⟩
  · have hspd : ∀ y v : R3,
        qPRandersFinslerSpeed3D (isotropicCauchyHookeField3D c) A y v =
          randersSpeed3D (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c z) A y v :=
      fun y v => by
        unfold qPRandersFinslerSpeed3D randersSpeed3D qPFinslerSpeed3D riemSpeed
        congr 1
        have hdot : dotProduct v.ofLp
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c y).mulVec v.ofLp) =
            ‖v‖ ^ 2 * (1 + c y) := by
          unfold conformalAniso3D
          rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, dotProduct_self_eq_norm_sq_3D, smul_eq_mul]
          ring
        rw [hdot, Real.sqrt_mul (sq_nonneg ‖v‖), Real.sqrt_sq (norm_nonneg v)]
        by_cases hv : v = 0
        · subst hv; simp
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hu : ‖(‖v‖⁻¹ : ℝ) • v‖ = 1 := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos,
              inv_mul_cancel₀ hv_pos.ne']
          rw [longitudinalQuarticPt3D_isotropicCauchyHookeField3D, hu, one_pow, mul_one]
    have hact : ∀ γ : ℝ → R3,
        qPRandersFinslerCurveAction3D (isotropicCauchyHookeField3D c) A γ 0 1 =
          randersCurveAction3D
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c z) A γ 0 1 :=
      fun γ => by
        unfold qPRandersFinslerCurveAction3D randersCurveAction3D
        exact intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
    unfold qPRandersFinslerDist3D randersBoundaryDist3D
    congr 1; ext L
    exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ)⟩,
      fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ).symm⟩⟩

/-- **Exact Variational Curved-Ray Invariance of `qPRandersFinslerDist3D` Under Arbitrary
6-Parameter Skew-Hooke Fields:** -/
theorem qPRandersFinslerDist3D_skewHooke4_invariance
    (Ω : Set R3) (C H : HookeField3D) (A : R3 → R3) (p q : R3) :
    (∀ (γ : ℝ → R3) (a b : ℝ),
      qPRandersFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) A γ a b =
        qPRandersFinslerCurveAction3D C A γ a b) ∧
    qPRandersFinslerDist3D Ω
        (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) A p q =
      qPRandersFinslerDist3D Ω C A p q := by
  have hspd : ∀ y v : R3,
      qPRandersFinslerSpeed3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) A y v =
        qPRandersFinslerSpeed3D C A y v := fun y v => by
    unfold qPRandersFinslerSpeed3D qPFinslerSpeed3D
    congr 1; congr 2
    have hlin : longitudinalQuarticPt3D
        (fun i j k l => C y i j k l + skewHooke4Pt3D (H y) i j k l) ((‖v‖⁻¹ : ℝ) • v) =
        longitudinalQuarticPt3D (C y) ((‖v‖⁻¹ : ℝ) • v) +
          longitudinalQuarticPt3D (skewHooke4Pt3D (H y)) ((‖v‖⁻¹ : ℝ) • v) := by
      unfold longitudinalQuarticPt3D; simp only [Fin.sum_univ_three]; ring
    rw [hlin, (longitudinalQuarticPt3D_skewHooke4_eq_zero _ _).1, add_zero]
  have hact : ∀ (γ : ℝ → R3) (a b : ℝ),
      qPRandersFinslerCurveAction3D
          (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) A γ a b =
        qPRandersFinslerCurveAction3D C A γ a b := fun γ a b => by
    unfold qPRandersFinslerCurveAction3D
    exact intervalIntegral.integral_congr fun t _ => hspd (γ t) (deriv γ t)
  refine ⟨hact, ?_⟩
  unfold qPRandersFinslerDist3D
  congr 1; ext L
  exact ⟨fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1)⟩,
    fun ⟨γ, hγ, hL⟩ => ⟨γ, hγ, hL.trans (hact γ 0 1).symm⟩⟩

/-- **Exact Directed Convective qP–Randers Action Additivity Under `C¹` Hermite-Cubic Gluing:** -/
theorem qPRandersFinslerCurveAction3D_smoothCubicConcat3D
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {γ₁ γ₂ : ℝ → R3} (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) (hjoin : γ₁ 1 = γ₂ 0) :
    qPRandersFinslerCurveAction3D C A (smoothCubicConcat3D γ₁ γ₂) 0 1 =
      qPRandersFinslerCurveAction3D C A γ₁ 0 1 + qPRandersFinslerCurveAction3D C A γ₂ 0 1 := by
  let Γ := smoothCubicConcat3D γ₁ γ₂
  have hΓ_cd : ContDiff ℝ 1 Γ := contDiff_smoothCubicConcat3D hγ₁ hγ₂ hjoin
  have hΓ_deriv : ∀ t : ℝ, deriv Γ t = smoothCubicConcatDeriv3D γ₁ γ₂ t :=
    fun t => (hasDerivAt_smoothCubicConcat3D hγ₁ hγ₂ hjoin t).deriv
  have hcont_Γ : Continuous (fun t : ℝ => qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t)) :=
    continuous_qPRandersFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hA_cont hQ_bd hΓ_cd
  let F₁ : ℝ → ℝ := fun u => qPRandersFinslerSpeed3D C A (γ₁ u) (deriv γ₁ u)
  let F₂ : ℝ → ℝ := fun u => qPRandersFinslerSpeed3D C A (γ₂ u) (deriv γ₂ u)
  have hF₁_cont : Continuous F₁ :=
    continuous_qPRandersFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hA_cont hQ_bd hγ₁
  have hF₂_cont : Continuous F₂ :=
    continuous_qPRandersFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hA_cont hQ_bd hγ₂
  unfold qPRandersFinslerCurveAction3D
  change ∫ t in (0 : ℝ)..1, qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t) =
    (∫ u in (0 : ℝ)..1, F₁ u) + ∫ u in (0 : ℝ)..1, F₂ u
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont_Γ.intervalIntegrable 0 (1 / 2)) (hcont_Γ.intervalIntegrable (1 / 2) 1)]
  have hc_phi : Continuous hermiteCubic := by unfold hermiteCubic; fun_prop
  have hc_dphi : Continuous hermiteCubicDeriv := by unfold hermiteCubicDeriv; fun_prop
  have hhalf1 : (∫ t in (0 : ℝ)..(1 / 2), qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₁ u := by
    have hcongr : Set.EqOn (fun t : ℝ => qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t))
        (fun t : ℝ => F₁ (hermiteCubic (2 * t)) * (2 * hermiteCubicDeriv (2 * t)))
        (Set.uIcc (0 : ℝ) (1 / 2)) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hΓ_deriv t]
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
      rw [hG, hD, qPRandersFinslerSpeed3D_smul_nonneg C A _ _ hnn, mul_comm]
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
  have hhalf2 : (∫ t in (1 / 2 : ℝ)..1, qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t)) =
      ∫ u in (0 : ℝ)..1, F₂ u := by
    have hcongr : Set.EqOn (fun t : ℝ => qPRandersFinslerSpeed3D C A (Γ t) (deriv Γ t))
        (fun t : ℝ => F₂ (hermiteCubic (2 * t - 1)) * (2 * hermiteCubicDeriv (2 * t - 1)))
        (Set.uIcc (1 / 2 : ℝ) 1) := by
      intro t ht; dsimp only
      rw [Set.uIcc_of_le (by norm_num)] at ht; rw [hΓ_deriv t]
      rcases eq_or_lt_of_le ht.1 with hteq | htgt
      · subst hteq
        have h1 : (2 : ℝ) * (1 / 2) = 1 := by norm_num
        have h0 : (2 : ℝ) * (1 / 2) - 1 = 0 := by norm_num
        have hD0 : smoothCubicConcatDeriv3D γ₁ γ₂ (1 / 2) = 0 := by
          unfold smoothCubicConcatDeriv3D; split_ifs with h
          · rw [h1, hermiteCubicDeriv_one, mul_zero, zero_smul]
          · exact False.elim (h le_rfl)
        rw [hD0, h0, hermiteCubicDeriv_zero, mul_zero, mul_zero, qPRandersFinslerSpeed3D_zero]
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
        rw [hG, hD, qPRandersFinslerSpeed3D_smul_nonneg C A _ _ hnn, mul_comm]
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

/-- **Directed Asymmetric 4th-Order Convective qP–Randers Finsler Triangle Inequality:**
Whenever `|Q_C| ≤ ε ≤ 1 / 4` and `‖A‖ ≤ ε`,
`qPRandersFinslerDist3D Ω C A p r ≤ qPRandersFinslerDist3D Ω C A p q +
  qPRandersFinslerDist3D Ω C A q r`! -/
theorem qPRandersFinslerDist3D_triangle {Ω : Set R3} {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q r : R3}
    (hpq : ∃ γ₁ : ℝ → R3, AdmissibleCurve Ω p q γ₁)
    (hqr : ∃ γ₂ : ℝ → R3, AdmissibleCurve Ω q r γ₂) :
    qPRandersFinslerDist3D Ω C A p r ≤
      qPRandersFinslerDist3D Ω C A p q + qPRandersFinslerDist3D Ω C A q r := by
  let S_act : R3 → R3 → Set ℝ := fun a b =>
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ ∧ L = qPRandersFinslerCurveAction3D C A γ 0 1}
  have hbdd : ∀ a b : R3, BddBelow (S_act a b) := fun a b =>
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      have h1 := (qPRandersFinslerSpeed3D_comparability hε_nn hε_le hQ_bd hA_bd
        (γ t) (deriv γ t)).1
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖deriv γ t‖ := by positivity
      linarith⟩
  rcases hpq with ⟨γ₁₀, hγ₁₀⟩
  rcases hqr with ⟨γ₂₀, hγ₂₀⟩
  have hne_pq : (S_act p q).Nonempty := ⟨_, γ₁₀, hγ₁₀, rfl⟩
  have hne_qr : (S_act q r).Nonempty := ⟨_, γ₂₀, hγ₂₀, rfl⟩
  have hpair : ∀ L₁ ∈ S_act p q, ∀ L₂ ∈ S_act q r,
      qPRandersFinslerDist3D Ω C A p r ≤ L₁ + L₂ := by
    rintro L₁ ⟨γ₁, h₁, rfl⟩ L₂ ⟨γ₂, h₂, rfl⟩
    apply csInf_le (hbdd p r)
    refine ⟨smoothCubicConcat3D γ₁ γ₂, admissibleCurve_smoothCubicConcat3D h₁ h₂, ?_⟩
    exact (qPRandersFinslerCurveAction3D_smoothCubicConcat3D hε_nn hε_le hC_cont hA_cont hQ_bd
      h₁.2.2.2 h₂.2.2.2 (h₁.2.1.trans h₂.1.symm)).symm
  have hstep1 : ∀ L₂ ∈ S_act q r,
      qPRandersFinslerDist3D Ω C A p r - L₂ ≤ qPRandersFinslerDist3D Ω C A p q := fun L₂ hL₂ =>
    le_csInf hne_pq fun L₁ hL₁ => sub_le_iff_le_add.mpr (hpair L₁ hL₁ L₂ hL₂)
  have hstep2 : qPRandersFinslerDist3D Ω C A p r - qPRandersFinslerDist3D Ω C A p q ≤
      qPRandersFinslerDist3D Ω C A q r :=
    le_csInf hne_qr fun L₂ hL₂ => sub_le_comm.mp (hstep1 L₂ hL₂)
  linarith

/-- Straight-chord upper bounds on `qPRandersFinslerDist3D` over any convex domain `Ω`:
`qPRandersFinslerDist3D Ω C A p q ≤ qPStraightTravelTime3D C p q + ∫_0^1 ⟪A(σ(u)), q - p⟫ du`
AND `qPRandersFinslerDist3D Ω C A p q ≤ (√(1 + ε) + ε) * ‖q - p‖`! -/
theorem qPRandersFinslerDist3D_le_chord_of_convex {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p q : R3} (hp : p ∈ Ω) (hq : q ∈ Ω) :
    qPRandersFinslerDist3D Ω C A p q ≤
      qPStraightTravelTime3D C p q +
        ∫ u in (0 : ℝ)..1, ⟪A ((1 - u) • p + u • q), q - p⟫ ∧
    qPRandersFinslerDist3D Ω C A p q ≤ (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
  let σ := straightChordCurve3D p q
  have hadm : AdmissibleCurve Ω p q σ := admissibleCurve_straightChordCurve3D hΩ hp hq
  have hbdd : BddBelow
      {L : ℝ | ∃ γ : ℝ → R3,
        AdmissibleCurve Ω p q γ ∧ L = qPRandersFinslerCurveAction3D C A γ 0 1} :=
    ⟨0, fun L hL => by
      rcases hL with ⟨γ, _, rfl⟩
      refine intervalIntegral.integral_nonneg zero_le_one fun t _ => ?_
      have h1 := (qPRandersFinslerSpeed3D_comparability hε_nn hε_le hQ_bd hA_bd
        (γ t) (deriv γ t)).1
      have h2 : 0 ≤ (1 / 2 : ℝ) * ‖deriv γ t‖ := by positivity
      linarith⟩
  have hle_act : qPRandersFinslerDist3D Ω C A p q ≤ qPRandersFinslerCurveAction3D C A σ 0 1 :=
    csInf_le hbdd ⟨σ, hadm, rfl⟩
  have hcont_qp := continuous_qPFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hQ_bd hadm.2.2.2
  have hcont_A : Continuous (fun u : ℝ => ⟪A (σ u), deriv σ u⟫) := by
    have hd_cont : Continuous (deriv σ) := (contDiff_one_iff_deriv.mp hadm.2.2.2).2
    have heq : (fun u : ℝ => ⟪A (σ u), deriv σ u⟫) =
        fun u => ∑ k : Fin 3, A (σ u) k * deriv σ u k :=
      funext fun u => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp hadm.2.2.2.continuous).mul
        ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
  have hact_eq : qPRandersFinslerCurveAction3D C A σ 0 1 =
      qPStraightTravelTime3D C p q + ∫ u in (0 : ℝ)..1, ⟪A ((1 - u) • p + u • q), q - p⟫ := by
    unfold qPRandersFinslerCurveAction3D qPRandersFinslerSpeed3D
    rw [intervalIntegral.integral_add (hcont_qp.intervalIntegrable 0 1)
      (hcont_A.intervalIntegrable 0 1)]
    congr 1
    · unfold qPStraightTravelTime3D; dsimp only
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [σ]; rw [(hasDerivAt_straightChordCurve3D p q u).deriv]; rfl
    · refine intervalIntegral.integral_congr fun u _ => ?_
      dsimp only [σ]; rw [(hasDerivAt_straightChordCurve3D p q u).deriv]; rfl
  have hcont_tot := continuous_qPRandersFinslerSpeed3D_along_curve hε_nn hε_le
    hC_cont hA_cont hQ_bd hadm.2.2.2
  have hact_le : qPRandersFinslerCurveAction3D C A σ 0 1 ≤ (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
    unfold qPRandersFinslerCurveAction3D
    calc (∫ t in (0 : ℝ)..1, qPRandersFinslerSpeed3D C A (σ t) (deriv σ t))
        ≤ ∫ _t in (0 : ℝ)..1, ((Real.sqrt (1 + ε) + ε) * ‖q - p‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hcont_tot.intervalIntegrable 0 1) intervalIntegrable_const fun t _ => ?_
          have hc := (qPRandersFinslerSpeed3D_comparability hε_nn hε_le hQ_bd hA_bd
            (σ t) (deriv σ t)).2
          have hd : deriv σ t = q - p := (hasDerivAt_straightChordCurve3D p q t).deriv
          exact hc.trans_eq (by rw [hd])
      _ = (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
  exact ⟨hle_act.trans_eq hact_eq, hle_act.trans hact_le⟩

/-- **Scale-Free `(√(1 + ε) + ε)` Two-Endpoint Lipschitz Continuity of `qPRandersFinslerDist3D`:**
On any convex domain `Ω` (`p, p', q, q' ∈ Ω`), requiring **only `C⁰` continuity of `(C, A)`**:
`|qPRandersFinslerDist3D Ω C A p q - qPRandersFinslerDist3D Ω C A p' q'|
  ≤ (√(1 + ε) + ε) * (‖p - p'‖ + ‖q - q'‖)`! -/
theorem abs_qPRandersFinslerDist3D_sub_le_endpoints {Ω : Set R3} (hΩ : Convex ℝ Ω)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    {p p' q q' : R3} (hp : p ∈ Ω) (hp' : p' ∈ Ω) (hq : q ∈ Ω) (hq' : q' ∈ Ω) :
    |qPRandersFinslerDist3D Ω C A p q - qPRandersFinslerDist3D Ω C A p' q'| ≤
      (Real.sqrt (1 + ε) + ε) * (‖p - p'‖ + ‖q - q'‖) := by
  have hadm : ∀ a ∈ Ω, ∀ b ∈ Ω, ∃ γ : ℝ → R3, AdmissibleCurve Ω a b γ :=
    fun a ha b hb => ⟨straightChordCurve3D a b, admissibleCurve_straightChordCurve3D hΩ ha hb⟩
  have ht1 := qPRandersFinslerDist3D_triangle hε_nn hε_le hC_cont hA_cont hQ_bd hA_bd
    (hadm p hp p' hp') (hadm p' hp' q hq)
  have ht2 := qPRandersFinslerDist3D_triangle hε_nn hε_le hC_cont hA_cont hQ_bd hA_bd
    (hadm p' hp' q' hq') (hadm q' hq' q hq)
  have ht3 := qPRandersFinslerDist3D_triangle hε_nn hε_le hC_cont hA_cont hQ_bd hA_bd
    (hadm p' hp' p hp) (hadm p hp q' hq')
  have ht4 := qPRandersFinslerDist3D_triangle hε_nn hε_le hC_cont hA_cont hQ_bd hA_bd
    (hadm p hp q hq) (hadm q hq q' hq')
  have h_pp' := (qPRandersFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hA_cont hQ_bd hA_bd hp hp').2
  have h_p'p := (qPRandersFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hA_cont hQ_bd hA_bd hp' hp).2
  have h_q'q := (qPRandersFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hA_cont hQ_bd hA_bd hq' hq).2
  have h_qq' := (qPRandersFinslerDist3D_le_chord_of_convex hΩ hε_nn hε_le
    hC_cont hA_cont hQ_bd hA_bd hq hq').2
  rw [norm_sub_rev] at h_pp' h_qq'
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Bidirectional Finite Sensor-Array (`Fin M_- × Fin M_+`) to Continuous Disjoint-Patch Transfer
for Directed Convective `qPRandersFinslerDist3D`:** -/
theorem discrete_array_to_disjoint_patch_qPRandersFinslerDist3D
    {M_minus M_plus : ℕ} {R_Ω η_cap ε h_minus h_plus δ_clock : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {θ₀ : R3}
    {C₁ C₂ : HookeField3D} {A₁ A₂ : R3 → R3}
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hA₁_cont : ∀ k : Fin 3, Continuous (fun z => A₁ z k))
    (hA₂_cont : ∀ k : Fin 3, Continuous (fun z => A₂ z k))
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
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (P_minus i) (Q_plus j) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (P_minus i) (Q_plus j)| ≤
        δ_clock)
    (hrev_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (Q_plus j) (P_minus i) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (Q_plus j) (P_minus i)| ≤
        δ_clock) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let δ_cont := δ_clock + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPRandersFinslerDist3D Ω C₁ A₁ p q - qPRandersFinslerDist3D Ω C₂ A₂ p q| ≤ δ_cont ∧
      |qPRandersFinslerDist3D Ω C₁ A₁ q p - qPRandersFinslerDist3D Ω C₂ A₂ q p| ≤ δ_cont := by
  intro Ω δ_cont p hp q hq
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hpΩ : p ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp.1
  have hqΩ : q ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq.1
  obtain ⟨i, hi⟩ := hP_mesh p hp
  obtain ⟨j, hj⟩ := hQ_mesh q hq
  have hL_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hmesh : (Real.sqrt (1 + ε) + ε) * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤
      (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus) :=
    mul_le_mul_of_nonneg_left (add_le_add hi hj) hL_nn
  have hmesh_rev : (Real.sqrt (1 + ε) + ε) * (‖q - Q_plus j‖ + ‖p - P_minus i‖) ≤
      (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus) := by linarith
  refine ⟨?_, ?_⟩
  · have hlip1 := abs_qPRandersFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₁_cont hA₁_cont hQ₁_bd hA₁_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hlip2 := abs_qPRandersFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₂_cont hA₂_cont hQ₂_bd hA₂_bd hpΩ (hP_in i) hqΩ (hQ_in j)
    have hmid := hfwd_disc i j
    set d1 := qPRandersFinslerDist3D Ω C₁ A₁ p q
    set d1_ij := qPRandersFinslerDist3D Ω C₁ A₁ (P_minus i) (Q_plus j)
    set d2 := qPRandersFinslerDist3D Ω C₂ A₂ p q
    set d2_ij := qPRandersFinslerDist3D Ω C₂ A₂ (P_minus i) (Q_plus j)
    have htri : |d1 - d2| ≤ |d1 - d1_ij| + |d1_ij - d2_ij| + |d2 - d2_ij| := by
      have hdecomp : d1 - d2 = (d1 - d1_ij) + (d1_ij - d2_ij) - (d2 - d2_ij) := by ring
      rw [hdecomp]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [δ_cont]; linarith
  · have hlip1 := abs_qPRandersFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₁_cont hA₁_cont hQ₁_bd hA₁_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hlip2 := abs_qPRandersFinslerDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
      hC₂_cont hA₂_cont hQ₂_bd hA₂_bd hqΩ (hQ_in j) hpΩ (hP_in i)
    have hmid := hrev_disc i j
    set d1 := qPRandersFinslerDist3D Ω C₁ A₁ q p
    set d1_ji := qPRandersFinslerDist3D Ω C₁ A₁ (Q_plus j) (P_minus i)
    set d2 := qPRandersFinslerDist3D Ω C₂ A₂ q p
    set d2_ji := qPRandersFinslerDist3D Ω C₂ A₂ (Q_plus j) (P_minus i)
    have htri : |d1 - d2| ≤ |d1 - d1_ji| + |d1_ji - d2_ji| + |d2 - d2_ji| := by
      have hdecomp : d1 - d2 = (d1 - d1_ji) + (d1_ji - d2_ji) - (d2 - d2_ji) := by ring
      rw [hdecomp]; exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    dsimp only [δ_cont]; linarith
/-! ## Section 2: Bidirectional Legendre-Free Angular Curvature Damping + Convective Doppler
    Primitive Calibration & Time-Reversal Sum/Difference X-Ray Decoupling -/

/-- Combined 4th-order elastic + 1st-order convective ray-primitive calibration potential
`u_{θ}(y) = rayPrimitiveCalib3D θ R_Ω (conformalAniso3D (z ↦ Q_C(z, θ) + 2 * ⟪θ, A z⟫)) y`,
whose directional derivative along unit `θ` equals `1 + Q_C(y, θ) / 2 + ⟪θ, A y⟫`. -/
noncomputable def qPRandersCalibPotential3D
    (θ : R3) (R_Ω : ℝ) (C : HookeField3D) (A : R3 → R3) : R3 → ℝ :=
  rayPrimitiveCalib3D θ R_Ω
    (conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫))

private lemma contDiff_qPRanders_trace_field {C : HookeField3D} {A : R3 → R3} (θ : R3)
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k)) :
    ContDiff ℝ (1 : ℕ∞) (fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫) := by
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
  exact hQ.add hA

private lemma rayDirQuad_conformal_qPRanders_eq {θ : R3} (hθ : ‖θ‖ = 1)
    (C : HookeField3D) (A : R3 → R3) :
    rayDirQuad θ (conformalAniso3D (fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫)) =
      fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫ := by
  funext z
  unfold rayDirQuad conformalAniso3D
  dsimp only
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, dotProduct_self_eq_norm_sq_3D,
    hθ, one_pow, smul_eq_mul, mul_one]

/-- **Full Legendre-Free Sub-Eikonal Calibration Bound for `qPRandersCalibPotential3D θ R_Ω C A`
Against Directed 4th-Order Convective qP–Randers Speed `qPRandersFinslerSpeed3D` on
`closedBall 0 R_Ω`:**
For every `y ∈ closedBall 0 R_Ω` and **every** tangent vector `v ∈ ℝ³` (`ε ≤ 1 / 4`),
`fderiv ℝ (qPRandersCalibPotential3D θ R_Ω C A) y v ≤
  (1 + (3 / 2) * (1 / 2 + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1))²) * ε²) *
    qPRandersFinslerSpeed3D C A y v`! -/
theorem qPRanders_rayPrimitive_subEikonal_on_ball {θ : R3} (hθ : ‖θ‖ = 1)
    {R_Ω ε K_C L_Q L_A : ℝ} (hR_nn : 0 ≤ R_Ω) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    {y : R3} (hy : y ∈ Metric.closedBall (0 : R3) R_Ω) (v : R3) :
    let M_w := R_Ω * (L_Q + 2 * L_A) + 1
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + M_w) ^ 2
    fderiv ℝ (qPRandersCalibPotential3D θ R_Ω C A) y v ≤
      (1 + (3 / 2 : ℝ) * C_sub * ε ^ 2) * qPRandersFinslerSpeed3D C A y v := by
  intro M_w C_sub
  by_cases hv : v = 0
  · subst hv; simp [qPRandersFinslerSpeed3D_zero]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set u_dir : R3 := (‖v‖⁻¹ : ℝ) • v
    have hu_dir : ‖u_dir‖ = 1 := by
      dsimp only [u_dir]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hv_pos, inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = ‖v‖ • u_dir := by
      dsimp only [u_dir]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    let f_tr : R3 → ℝ := fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
    have hf_cd : ContDiff ℝ (1 : ℕ∞) f_tr := contDiff_qPRanders_trace_field θ hC_cd hA_cd
    let h_eff : AnisoMatR 3 := conformalAniso3D f_tr
    have hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_eff z i j) :=
      contDiff_conformalAniso3D hf_cd
    have hQ_eq : rayDirQuad θ h_eff = f_tr := rayDirQuad_conformal_qPRanders_eq hθ C A
    set U := qPRandersCalibPotential3D θ R_Ω C A
    set grad_u : R3 := (InnerProductSpace.toDual ℝ R3).symm (fderiv ℝ U y)
    have hriesz : ∀ w : R3, ⟪grad_u, w⟫ = fderiv ℝ U y w := fun _ =>
      InnerProductSpace.toDual_symm_apply
    set g_y : R3 := grad_u - A y
    set q₀ := longitudinalQuarticPt3D (C y) θ
    set w_perp : R3 := g_y - (1 + q₀ / 2) • θ
    have hθ_sq : ⟪θ, θ⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
    have horth_w : ⟪θ, w_perp⟫ = 0 := by
      dsimp only [w_perp, g_y]
      have halong := fderiv_rayPrimitiveCalib3D_along hθ R_Ω hh_cd y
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
        |fderiv ℝ (rayDirQuad θ h_eff) z w| ≤ ((L_Q + 2 * L_A) * ε) * ‖w‖ := fun z w => by
      rw [hQ_eq]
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
      change |fderiv ℝ ((fun y' => longitudinalQuarticPt3D (C y') θ) +
        (fun y' => 2 * ⟪θ, A y'⟫)) z w| ≤ _
      rw [fderiv_add hd_Q hd_2A, add_apply, fderiv_const_mul hd_A,
        smul_apply, smul_eq_mul]
      calc |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w +
              2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w|
          ≤ |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w| +
              |2 * fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := abs_add_le _ _
        _ = |fderiv ℝ (fun y' => longitudinalQuarticPt3D (C y') θ) z w| +
              2 * |fderiv ℝ (fun y' => ⟪θ, A y'⟫) z w| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ (L_Q * ε) * ‖w‖ + 2 * ((L_A * ε) * ‖w‖) :=
            add_le_add (hQ_lip z w) (mul_le_mul_of_nonneg_left (hA_lip z w) (by norm_num))
        _ = ((L_Q + 2 * L_A) * ε) * ‖w‖ := by ring
    have hMw_nn : 0 ≤ M_w := by dsimp only [M_w]; positivity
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
          (by positivity : 0 ≤ (L_Q + 2 * L_A) * ε) hh_cd hQ_eff_lip hy_abs horth_w
        change |fderiv ℝ U y w_perp| ≤ R_Ω * ((L_Q + 2 * L_A) * ε) * ‖w_perp‖ at habs_u
        have habs_A : |⟪A y, w_perp⟫| ≤ ε * ‖w_perp‖ :=
          (abs_real_inner_le_norm (A y) w_perp).trans
            (mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg _))
        have hle : ‖w_perp‖ ^ 2 ≤ (M_w * ε) * ‖w_perp‖ := by
          rw [hsq]
          calc fderiv ℝ U y w_perp - ⟪A y, w_perp⟫
              ≤ |fderiv ℝ U y w_perp| + |⟪A y, w_perp⟫| := by
                linarith [le_abs_self (fderiv ℝ U y w_perp), neg_abs_le ⟪A y, w_perp⟫]
            _ ≤ (R_Ω * ((L_Q + 2 * L_A) * ε)) * ‖w_perp‖ + ε * ‖w_perp‖ :=
                add_le_add habs_u habs_A
            _ = (M_w * ε) * ‖w_perp‖ := by dsimp only [M_w]; ring
        have hmul : ‖w_perp‖ * ‖w_perp‖ ≤ (M_w * ε) * ‖w_perp‖ := by
          simpa only [sq] using hle
        exact le_of_mul_le_mul_right hmul hw_pos
    have hg_decomp : g_y = (1 + q₀ / 2) • θ + w_perp := by dsimp only [w_perp]; abel
    have hunit := qp_finsler_angular_damping_subEikonal_unit_3D hθ horth_w hε_nn hε_le
      hKC_nn hMw_nn hw_norm (hC_bd y) (hQ_bd y) hu_dir
    have hgy_le : fderiv ℝ U y v - ⟪A y, v⟫ ≤ (1 + C_sub * ε ^ 2) * qPFinslerSpeed3D C y v := by
      have h1 : fderiv ℝ U y v - ⟪A y, v⟫ = ⟪g_y, v⟫ := by
        dsimp only [g_y]; rw [inner_sub_left, hriesz v]
      rw [h1, hg_decomp]
      calc ⟪(1 + q₀ / 2) • θ + w_perp, v⟫
          = ‖v‖ * ⟪(1 + q₀ / 2) • θ + w_perp, u_dir⟫ := by
            conv_lhs => rhs; rw [hv_eq]
            rw [real_inner_smul_right]
        _ ≤ ‖v‖ * ((1 + C_sub * ε ^ 2) *
              Real.sqrt (1 + longitudinalQuarticPt3D (C y) u_dir)) :=
            mul_le_mul_of_nonneg_left hunit hv_pos.le
        _ = (1 + C_sub * ε ^ 2) * qPFinslerSpeed3D C y v := by
            unfold qPFinslerSpeed3D; dsimp only [u_dir]; ring
    have hqp_lo := (qPFinslerSpeed3D_comparability hε_nn hε_le hQ_bd y v).1
    have hAv_abs : |⟪A y, v⟫| ≤ (1 / 4 : ℝ) * ‖v‖ :=
      (abs_real_inner_le_norm (A y) v).trans
        ((mul_le_mul_of_nonneg_right (hA_bd y) (norm_nonneg v)).trans
          (mul_le_mul_of_nonneg_right hε_le (norm_nonneg v)))
    have hqp_le_F : qPFinslerSpeed3D C y v ≤ (3 / 2 : ℝ) * qPRandersFinslerSpeed3D C A y v := by
      unfold qPRandersFinslerSpeed3D
      linarith [(abs_le.mp hAv_abs).1, hqp_lo]
    have hCε_nn : 0 ≤ C_sub * ε ^ 2 := by dsimp only [C_sub]; positivity
    have herr : (C_sub * ε ^ 2) * qPFinslerSpeed3D C y v ≤
        ((3 / 2 : ℝ) * C_sub * ε ^ 2) * qPRandersFinslerSpeed3D C A y v := by
      calc (C_sub * ε ^ 2) * qPFinslerSpeed3D C y v
          ≤ (C_sub * ε ^ 2) * ((3 / 2 : ℝ) * qPRandersFinslerSpeed3D C A y v) :=
            mul_le_mul_of_nonneg_left hqp_le_F hCε_nn
        _ = ((3 / 2 : ℝ) * C_sub * ε ^ 2) * qPRandersFinslerSpeed3D C A y v := by ring
    unfold qPRandersFinslerSpeed3D at herr ⊢
    linarith

/-- **General `C¹` Sub-Eikonal Calibration Lower Bound on Directed `qPRandersFinslerDist3D`:** -/
theorem subEikonal_lower_bound_qPRandersFinslerDist3D {Ω : Set R3}
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) {K : ℝ} (hK : 0 < K)
    (hsub : ∀ y ∈ Ω, ∀ v : R3, fderiv ℝ u y v ≤ K * qPRandersFinslerSpeed3D C A y v)
    {p q : R3} (hne : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ) :
    u q - u p ≤ K * qPRandersFinslerDist3D Ω C A p q := by
  let S : Set ℝ :=
    {L : ℝ | ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ ∧ L = qPRandersFinslerCurveAction3D C A γ 0 1}
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hS_ne : S.Nonempty := ⟨qPRandersFinslerCurveAction3D C A γ₀ 0 1, γ₀, hγ₀, rfl⟩
  have hcurve : ∀ γ : ℝ → R3, AdmissibleCurve Ω p q γ →
      u q - u p ≤ K * qPRandersFinslerCurveAction3D C A γ 0 1 := fun γ ⟨h0, h1, hmem, hγ⟩ => by
    have hderiv : ∀ t : ℝ, HasDerivAt (u ∘ γ) (fderiv ℝ u (γ t) (deriv γ t)) t := fun t =>
      ((hu.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable one_ne_zero t).hasDerivAt)
    have hcont_lhs : Continuous (fun t : ℝ => fderiv ℝ u (γ t) (deriv γ t)) := by
      have h1' : Continuous (fun t : ℝ => (fderiv ℝ u (γ t), deriv γ t)) :=
        ((hu.continuous_fderiv one_ne_zero).comp hγ.continuous).prodMk
          (contDiff_one_iff_deriv.mp hγ).2
      exact isBoundedBilinearMap_apply.continuous.comp h1'
    have hcont_F :=
      continuous_qPRandersFinslerSpeed3D_along_curve hε_nn hε_le hC_cont hA_cont hQ_bd hγ
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hderiv t) (hcont_lhs.intervalIntegrable 0 1)
    simp only [Function.comp_apply, h0, h1] at hftc
    rw [← hftc]
    unfold qPRandersFinslerCurveAction3D
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      (hcont_lhs.intervalIntegrable 0 1) ((continuous_const.mul hcont_F).intervalIntegrable 0 1)
      fun t ht => hsub (γ t) (hmem t ht) (deriv γ t)
  have hdiv_le : (u q - u p) / K ≤ sInf S := by
    refine le_csInf hS_ne ?_
    rintro L ⟨γ, hγ, rfl⟩
    rw [div_le_iff₀ hK]
    linarith [hcurve γ hγ, mul_comm K (qPRandersFinslerCurveAction3D C A γ 0 1)]
  have hmul := (div_le_iff₀ hK).mp hdiv_le
  unfold qPRandersFinslerDist3D
  linarith [mul_comm K (sInf S)]

/-- **True Nonlinear Directed Variational Curved-Ray `qPRandersFinslerDist3D` Near-Isotropic
Quadratic Calibration Theorem:**
For any `C¹` Hooke perturbation `C` and convective flow `A` supported in `closedBall 0 R_0 ⊂
closedBall 0 R_Ω` with `|Q_C| ≤ ε ≤ 1 / 4`, `‖A‖ ≤ ε`, `|C_{ijkl}| ≤ K_C * ε`,
`|fderiv ℝ (z ↦ Q_C(z, θ)) z w| ≤ (L_Q * ε) * ‖w‖`, and
`|fderiv ℝ (z ↦ ⟪θ, A z⟫) z w| ≤ (L_A * ε) * ‖w‖`, every symmetric boundary chord
`(x - T • θ, x + T • θ)` (`0 < T ≤ R_Ω`, `‖x‖ + R_0 ≤ T`, `⟪θ, x⟫ = 0`, `‖θ‖ = 1`) satisfies:
`|qPRandersFinslerDist3D Ω C A (x - T • θ) (x + T • θ) - 2 * T -
    (1 / 2) * ∫_{ℝ} Q_C(x + s • θ, θ) ds - ∫_{ℝ} ⟪A(x + s • θ), θ⟫ ds|
  ≤ 6 * R_Ω * C_sub * ε²`! -/
theorem qPRandersFinslerDist3D_quadratic_calibration_3D
    {R_0 R_Ω T ε K_C L_Q L_A : ℝ} (hT_pos : 0 < T) (hT_le : T ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {x θ : R3} (hθ : ‖θ‖ = 1) (hx_orth : ⟪θ, x⟫ = 0) (hTR : ‖x‖ + R_0 ≤ T)
    (hp_mem : x - T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    (hq_mem : x + T • θ ∈ Metric.closedBall (0 : R3) R_Ω)
    {C : HookeField3D} {A : R3 → R3}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hA_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A z k))
    (hsupp_C : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0)
    (hsupp_A : ∀ z : R3, R_0 < ‖z‖ → A z = 0)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ K_C * ε)
    (hQ_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C z) u| ≤ ε)
    (hA_bd : ∀ z : R3, ‖A z‖ ≤ ε)
    (hQ_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA_lip : ∀ z w : R3,
      |fderiv ℝ (fun y => ⟪θ, A y⟫) z w| ≤ (L_A * ε) * ‖w‖) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    let M_w := R_Ω * (L_Q + 2 * L_A) + 1
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + M_w) ^ 2
    |qPRandersFinslerDist3D Ω C A (x - T • θ) (x + T • θ) - 2 * T -
      (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) -
      (∫ s : ℝ, ⟪A (x + s • θ), θ⟫)| ≤
      6 * R_Ω * C_sub * ε ^ 2 := by
  intro Ω M_w C_sub
  have hR_pos : 0 < R_Ω := hT_pos.trans_le hT_le
  have hMw_nn : 0 ≤ M_w := by dsimp only [M_w]; positivity
  have hCsub_ge : (1 / 2 : ℝ) ≤ C_sub := by
    dsimp only [C_sub]
    have hnn : 0 ≤ 2 * (162 * K_C + M_w) ^ 2 := by positivity
    linarith
  have hCsub_nn : 0 ≤ C_sub := le_trans (by norm_num) hCsub_ge
  have hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l) :=
    fun i j k l => (hC_cd i j k l).continuous
  have hA_cont : ∀ k : Fin 3, Continuous (fun z => A z k) := fun k => (hA_cd k).continuous
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  set p := x - T • θ
  set q := x + T • θ
  set D := qPRandersFinslerDist3D Ω C A p q
  set I_Q := ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ
  set I_A := ∫ s : ℝ, ⟪A (x + s • θ), θ⟫
  have hout_T : ∀ {s : ℝ}, s ∉ Set.Icc (-T) T → R_0 < ‖x + s • θ‖ := fun {s} hs => by
    have hgt : T < |s| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hs
      rcases hs with h1 | h2
      · have hneg : s < 0 := by linarith
        rw [abs_of_neg hneg]; linarith
      · have hpos : 0 < s := by linarith
        rw [abs_of_pos hpos]; linarith
    have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by simpa using norm_add_le (x + s • θ) (-x)
    rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
    linarith
  -- 1. Upper bound via straightChordCurve3D:
  obtain ⟨hD_le_ch, hD_le_eucl⟩ := qPRandersFinslerDist3D_le_chord_of_convex
    hΩ_conv hε_nn hε_le hC_cont hA_cont hQ_bd hA_bd hp_mem hq_mem
  have hqp_eq : q - p = (2 * T) • θ := by dsimp only [p, q]; ext m; simp; ring
  have hqp_norm : ‖q - p‖ = 2 * T := by
    have h2T_pos : 0 < 2 * T := by positivity
    rw [hqp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos h2T_pos, hθ, mul_one]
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
  have hAs_cont : Continuous (fun s : ℝ => ⟪A (x + s • θ), θ⟫) := by
    have heq : (fun s : ℝ => ⟪A (x + s • θ), θ⟫) =
        fun s => ∑ k : Fin 3, A (x + s • θ) k * θ k :=
      funext fun s => inner_R3_eq_sum _ _
    rw [heq]
    exact continuous_finsetSum3D Finset.univ fun k _ =>
      ((hA_cont k).comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const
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
  have hIA_chord : (∫ u in (0 : ℝ)..1, ⟪A ((1 - u) • p + u • q), q - p⟫) = I_A := by
    have hcongr : (fun u : ℝ => ⟪A ((1 - u) • p + u • q), q - p⟫) =
        fun u => (2 * T) * ⟪A (x + ((2 * u - 1) * T) • θ), θ⟫ := funext fun u => by
      rw [hchord_pt u, hqp_eq, real_inner_smul_right]
    rw [hcongr, intervalIntegral.integral_const_mul, hIA_trunc]
    have hchg := intervalIntegral.integral_comp_mul_add
      (f := fun s : ℝ => ⟪A (x + s • θ), θ⟫)
      (a := 0) (b := 1) (c := 2 * T) (d := -T) (by positivity : (2 * T : ℝ) ≠ 0)
    have harg : (fun u : ℝ => ⟪A (x + (2 * T * u + -T) • θ), θ⟫) =
        fun u => ⟪A (x + ((2 * u - 1) * T) • θ), θ⟫ :=
      funext fun u => by congr 2; ring_nf
    have hend0 : 2 * T * (0 : ℝ) + -T = -T := by ring
    have hend1 : 2 * T * (1 : ℝ) + -T = T := by ring
    rw [harg, hend0, hend1, smul_eq_mul] at hchg
    rw [hchg]
    field_simp [hT_pos.ne']
  -- Reuse Rung 18's calibration on C alone for the qPStraightTravelTime3D upper bound:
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
        fun u => longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ :=
      funext fun u => by congr 2; ring_nf
    have hend0 : 2 * T * (0 : ℝ) + -T = -T := by ring
    have hend1 : 2 * T * (1 : ℝ) + -T = T := by ring
    rw [harg, hend0, hend1, smul_eq_mul] at hchg
    rw [hchg]; field_simp [hT_pos.ne']
  have htau_eq : qPStraightTravelTime3D C p q =
      (2 * T) * ∫ u in (0 : ℝ)..1,
        Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) := by
    unfold qPStraightTravelTime3D; dsimp only
    rw [hqp_norm, hqp_dir]; congr 1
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
    rw [htau_eq, hIQ_trunc]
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
    have h2T_pos : 0 < 2 * T := by positivity
    calc qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q
        ≤ |qPStraightTravelTime3D C p q - 2 * T - (1 / 2 : ℝ) * I_Q| := le_abs_self _
      _ ≤ (2 * T) * ∫ _u in (0 : ℝ)..1, (ε ^ 2 / 4) := by
          rw [hst_diff, abs_mul, abs_of_pos h2T_pos]
          refine mul_le_mul_of_nonneg_left
            ((intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
              (intervalIntegral.integral_mono_on zero_le_one ?_ intervalIntegrable_const
                fun u _ => ?_)) h2T_pos.le
          · exact ((Real.continuous_sqrt.comp (continuous_const.add (hQs_cont.comp haff))).sub
              (continuous_const.add ((hQs_cont.comp haff).div_const 2))).abs.intervalIntegrable
                0 1
          · set qu := longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ
            have hqu : |qu| ≤ ε := hQ_bd _ θ hθ
            have h1 : |Real.sqrt (1 + qu) - (1 + qu / 2)| ≤ qu ^ 2 / 4 := by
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
              calc |Real.sqrt (1 + qu) - (1 + qu / 2)|
                  = |Real.sqrt (1 + qu) - (1 + qu / 2)| * 1 := (mul_one _).symm
                _ ≤ |Real.sqrt (1 + qu) - (1 + qu / 2)| *
                      (Real.sqrt (1 + qu) + (1 + qu / 2)) :=
                    mul_le_mul_of_nonneg_left hge1 (abs_nonneg _)
                _ = qu ^ 2 / 4 := habs_p
            have h2 : qu ^ 2 ≤ ε ^ 2 := by
              rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg qu) hqu 2
            linarith only [h1, h2]
      _ = (T / 2) * ε ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, one_smul]; ring
      _ ≤ (R_Ω / 2) * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith only [hT_le]) (sq_nonneg ε)
  rw [hIA_chord] at hD_le_ch
  have hup : D - 2 * T - (1 / 2 : ℝ) * I_Q - I_A ≤ 6 * R_Ω * C_sub * ε ^ 2 := by
    have h1 : D - 2 * T - (1 / 2 : ℝ) * I_Q - I_A ≤ (R_Ω / 2) * ε ^ 2 := by
      linarith only [hD_le_ch, hst_up]
    have h2 : R_Ω / 2 ≤ 6 * R_Ω * C_sub := by
      calc R_Ω / 2 ≤ 6 * R_Ω * (1 / 2 : ℝ) := by linarith only [hR_pos]
        _ ≤ 6 * R_Ω * C_sub := mul_le_mul_of_nonneg_left hCsub_ge (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg ε))
  -- 2. Sub-eikonal lower bound over ALL curved C¹ trajectories via qPRandersCalibPotential3D:
  let f_tr : R3 → ℝ := fun z => longitudinalQuarticPt3D (C z) θ + 2 * ⟪θ, A z⟫
  let h_eff : AnisoMatR 3 := conformalAniso3D f_tr
  have hh_cd : ∀ i j : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => h_eff z i j) :=
    contDiff_conformalAniso3D (contDiff_qPRanders_trace_field θ hC_cd hA_cd)
  have hh_supp : ∀ z : R3, R_0 < ‖z‖ → h_eff z = 0 := fun z hz => by
    have hQ0 : longitudinalQuarticPt3D (C z) θ = 0 := by
      unfold longitudinalQuarticPt3D
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
          rw [hsupp_C z hz i j k l]; ring
    have hf0 : f_tr z = 0 := by
      dsimp only [f_tr]; rw [hQ0, hsupp_A z hz, inner_zero_right, mul_zero, add_zero]
    dsimp only [h_eff]; unfold conformalAniso3D
    rw [hf0, zero_smul]
  have hu_cd : ContDiff ℝ 1 (qPRandersCalibPotential3D θ R_Ω C A) :=
    contDiff_rayPrimitiveCalib3D θ R_Ω hh_cd
  have h32Cε_nn : 0 ≤ (3 / 2 : ℝ) * C_sub * ε ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) hCsub_nn) (sq_nonneg ε)
  have hK_pos : 0 < 1 + (3 / 2 : ℝ) * C_sub * ε ^ 2 :=
    add_pos_of_pos_of_nonneg one_pos h32Cε_nn
  have hne_adm : ∃ γ : ℝ → R3, AdmissibleCurve Ω p q γ :=
    ⟨straightChordCurve3D p q, admissibleCurve_straightChordCurve3D hΩ_conv hp_mem hq_mem⟩
  have hlow_raw := subEikonal_lower_bound_qPRandersFinslerDist3D hε_nn hε_le
    hC_cont hA_cont hQ_bd hu_cd hK_pos
    (fun y hy v => qPRanders_rayPrimitive_subEikonal_on_ball hθ hR_pos.le hε_nn hε_le
      hKC_nn hLQ_nn hLA_nn hC_cd hA_cd hC_bd hQ_bd hA_bd hQ_lip hA_lip hy v) hne_adm
  have hu_diff := rayPrimitiveCalib3D_symmChord_diff_eq hθ hx_orth (R_Ω := R_Ω) hT_pos.le hTR
    (fun i j => (hh_cd i j).continuous) hh_supp
  rw [rayDirQuad_conformal_qPRanders_eq hθ C A] at hu_diff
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
  have hsplit_int : (∫ s : ℝ, (longitudinalQuarticPt3D (C (x + s • θ)) θ +
        2 * ⟪θ, A (x + s • θ)⟫)) = I_Q + 2 * I_A := by
    rw [integral_add hint_Q hint_2A]
    congr 1
    have hpt : (fun s : ℝ => 2 * ⟪θ, A (x + s • θ)⟫) = fun s => 2 * ⟪A (x + s • θ), θ⟫ :=
      funext fun s => by rw [real_inner_comm (A (x + s • θ)) θ]
    rw [hpt, integral_const_mul]
  rw [hsplit_int] at hu_diff
  change qPRandersCalibPotential3D θ R_Ω C A q - qPRandersCalibPotential3D θ R_Ω C A p =
    2 * T + (1 / 2 : ℝ) * (I_Q + 2 * I_A) at hu_diff
  rw [hu_diff] at hlow_raw
  have hD_le_4R : D ≤ 4 * R_Ω := by
    have hrt_le : Real.sqrt (1 + ε) + ε ≤ 2 := by
      have h1 : Real.sqrt (1 + ε) ≤ 3 / 2 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
        exact Real.sqrt_le_sqrt (by linarith only [hε_le])
      linarith only [h1, hε_le]
    calc D ≤ (Real.sqrt (1 + ε) + ε) * ‖q - p‖ := hD_le_eucl
      _ = (Real.sqrt (1 + ε) + ε) * (2 * T) := by rw [hqp_norm]
      _ ≤ 2 * (2 * R_Ω) :=
          mul_le_mul hrt_le (by linarith only [hT_le]) (by positivity) (by norm_num)
      _ = 4 * R_Ω := by ring
  have hlow : -(6 * R_Ω * C_sub * ε ^ 2) ≤ D - 2 * T - (1 / 2 : ℝ) * I_Q - I_A := by
    have h1 : (2 * T + (1 / 2 : ℝ) * I_Q + I_A) - D ≤ ((3 / 2 : ℝ) * C_sub * ε ^ 2) * D := by
      linarith only [hlow_raw]
    have h2 : ((3 / 2 : ℝ) * C_sub * ε ^ 2) * D ≤ ((3 / 2 : ℝ) * C_sub * ε ^ 2) * (4 * R_Ω) :=
      mul_le_mul_of_nonneg_left hD_le_4R h32Cε_nn
    linarith only [h1, h2]
  exact abs_le.mpr ⟨hlow, hup⟩

/-- **Time-Reversal Parity Decoupling for Directed Curved-Ray `qPRandersFinslerDist3D` Across
Strictly Disjoint Caps (`Γ_- ↔ Γ_+`, `Γ_- ∩ Γ_+ = ∅`):**
Bidirectional curved-ray arrival times (`|d₁(p, q) - d₂(p, q)| ≤ δ` and
`|d₁(q, p) - d₂(q, p)| ≤ δ` on `Γ_- × Γ_+`) simultaneously isolate:
1. Even Order-4 elastic X-ray transform:
   `‖rayTransform4 (realHookeToSymTensor4 C₁) x θ - rayTransform4 (realHookeToSymTensor4 C₂) x θ‖
     ≤ 2 * δ + 24 * R_Ω * C_sub * ε²`, AND
2. Odd Order-1 convective Doppler X-ray transform:
   `‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤ δ + 12 * R_Ω * C_sub * ε²`! -/
theorem time_reversal_qPRandersFinsler_to_rayTransform4_and_rayTransform1_cap_3D
    {R_0 R_Ω η_dir η_cap ε K_C L_Q L_A δ : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hδ_nn : 0 ≤ δ) (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D} {A₁ A₂ : R3 → R3}
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε)
    (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ (L_Q * ε) * ‖w‖)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hfwd_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ p q -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ p q| ≤ δ)
    (hrev_patch : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ q p -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ q p| ≤ δ) :
    let M_w := R_Ω * (L_Q + 2 * L_A) + 1
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + M_w) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤
        2 * δ + 24 * R_Ω * C_sub * ε ^ 2) ∧
    (∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ + 12 * R_Ω * C_sub * ε ^ 2) := by
  intro M_w C_sub
  have hR0_lt : R_0 < R_Ω := by linarith
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
  have hCsub_nn : 0 ≤ C_sub := by dsimp only [C_sub]; positivity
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
  have hboth : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤
        2 * δ + 24 * R_Ω * C_sub * ε ^ 2 ∧
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤
        δ + 12 * R_Ω * C_sub * ε ^ 2 := fun θ x hθ hdir hx_orth => by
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
      have h_negθ : ‖-θ‖ = 1 := by rw [norm_neg, hθ]
      have hx_neg_orth : ⟪-θ, x⟫ = 0 := by rw [inner_neg_left, hx_orth, neg_zero]
      have hp_eq_rev : x + T • (-θ) = x - T • θ := by rw [smul_neg, ← sub_eq_add_neg]
      have hq_eq_rev : x - T • (-θ) = x + T • θ := by rw [smul_neg, sub_neg_eq_add]
      have hQ_even : ∀ (C : HookeField3D) (z : R3),
          longitudinalQuarticPt3D (C z) (-θ) = longitudinalQuarticPt3D (C z) θ := fun C z => by
        unfold longitudinalQuarticPt3D
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        simp only [PiLp.neg_apply]; ring
      have hc1_fwd := qPRandersFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC₁_cd hA₁_cd hsupp_C₁ hsupp_A₁ hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hQ₁_lip θ z w hθ) (fun z w => hA₁_lip θ z w hθ)
      have hc2_fwd := qPRandersFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hLA_nn hθ hx_orth hTR hp_mem hq_mem
        hC₂_cd hA₂_cd hsupp_C₂ hsupp_A₂ hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hQ₂_lip θ z w hθ) (fun z w => hA₂_lip θ z w hθ)
      have hc1_rev := qPRandersFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hLA_nn h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₁_cd hA₁_cd hsupp_C₁ hsupp_A₁ hC₁_bd hQ₁_bd hA₁_bd
        (fun z w => hQ₁_lip (-θ) z w h_negθ) (fun z w => hA₁_lip (-θ) z w h_negθ)
      have hc2_rev := qPRandersFinslerDist3D_quadratic_calibration_3D
        hT_pos hT_le hε_nn hε_le hKC_nn hLQ_nn hLA_nn h_negθ hx_neg_orth hTR
        (by rw [hq_eq_rev]; exact hq_mem) (by rw [hp_eq_rev]; exact hp_mem)
        hC₂_cd hA₂_cd hsupp_C₂ hsupp_A₂ hC₂_bd hQ₂_bd hA₂_bd
        (fun z w => hQ₂_lip (-θ) z w h_negθ) (fun z w => hA₂_lip (-θ) z w h_negθ)
      let Ω := Metric.closedBall (0 : R3) R_Ω
      let E := 6 * R_Ω * C_sub * ε ^ 2
      change |qPRandersFinslerDist3D Ω C₁ A₁ (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₁ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪A₁ (x + s • θ), θ⟫)| ≤ E at hc1_fwd
      change |qPRandersFinslerDist3D Ω C₂ A₂ (x - T • θ) (x + T • θ) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₂ (x + s • θ)) θ) -
        (∫ s : ℝ, ⟪A₂ (x + s • θ), θ⟫)| ≤ E at hc2_fwd
      change |qPRandersFinslerDist3D Ω C₁ A₁ (x - T • (-θ)) (x + T • (-θ)) - 2 * T -
        (1 / 2 : ℝ) * (∫ s : ℝ, longitudinalQuarticPt3D (C₁ (x + s • (-θ))) (-θ)) -
        (∫ s : ℝ, ⟪A₁ (x + s • (-θ)), -θ⟫)| ≤ E at hc1_rev
      change |qPRandersFinslerDist3D Ω C₂ A₂ (x - T • (-θ)) (x + T • (-θ)) - 2 * T -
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
          rw [norm_add_smul_orth_sq hθ hx_orth s]; nlinarith [hs2, sq_nonneg ‖x‖]
        nlinarith [norm_nonneg (x + s • θ), hR0_pos, hnsq]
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
      rw [hIQ_rev hsupp_C₁, hIA_rev hsupp_A₁] at hc1_rev
      rw [hIQ_rev hsupp_C₂, hIA_rev hsupp_A₂] at hc2_rev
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
      have hpf := hfwd_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      have hpr := hrev_patch (x - T • θ) hp_cap (x + T • θ) hq_cap
      change |qPRandersFinslerDist3D Ω C₁ A₁ (x - T • θ) (x + T • θ) -
        qPRandersFinslerDist3D Ω C₂ A₂ (x - T • θ) (x + T • θ)| ≤ δ at hpf
      change |qPRandersFinslerDist3D Ω C₁ A₁ (x + T • θ) (x - T • θ) -
        qPRandersFinslerDist3D Ω C₂ A₂ (x + T • θ) (x - T • θ)| ≤ δ at hpr
      obtain ⟨l1f, u1f⟩ := abs_le.mp hc1_fwd
      obtain ⟨l2f, u2f⟩ := abs_le.mp hc2_fwd
      obtain ⟨l1r, u1r⟩ := abs_le.mp hc1_rev
      obtain ⟨l2r, u2r⟩ := abs_le.mp hc2_rev
      obtain ⟨ldf, udf⟩ := abs_le.mp hpf
      obtain ⟨ldr, udr⟩ := abs_le.mp hpr
      have h4E : 24 * R_Ω * C_sub * ε ^ 2 = 4 * E := by dsimp only [E]; ring
      have h2E : 12 * R_Ω * C_sub * ε ^ 2 = 2 * E := by dsimp only [E]; ring
      refine ⟨?_, ?_⟩
      · rw [hray4_real C₁ x θ, hray4_real C₂ x θ, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, h4E]
        exact abs_le.mpr
          ⟨by linarith only [l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r, ldf, udf, ldr, udr],
            by linarith only [l1f, u1f, l2f, u2f, l1r, u1r, l2r, u2r, ldf, udf, ldr, udr]⟩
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
      refine ⟨?_, ?_⟩
      · rw [hz4 C₁ hsupp_C₁, hz4 C₂ hsupp_C₂, sub_self, norm_zero]
        exact add_nonneg (mul_nonneg (by norm_num) hδ_nn)
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
      · rw [hz1, norm_zero]
        exact add_nonneg hδ_nn
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  exact ⟨bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀,
    fun θ x hθ hdir hx => (hboth θ x hθ hdir hx).1,
    fun θ x hθ hdir hx => (hboth θ x hθ hdir hx).2⟩

/-! ## Section 3: 24-Parameter (`21` Triclinic Hooke Elastic + `3` Convective Flow/Vorticity)
    Curved-Ray Finite Sensor-Array Squared-Log Recovery (`L² × H¹`), Ungauged Quotient Closure &
    Potential-Flow Exact Boundary Reciprocity Invisibility -/

/-- **Standalone Open-Cap Order-1 Doppler X-Ray (`rayTransform1`) → Vorticity (`curl3D`) & Coulomb
Flow `H¹(ℝ³)` Squared-Logarithmic Stability Theorem:** -/
theorem open_cap_rayTransform1_curl3D_and_coulomb_H1_log_stability_3D
    {R_0 η_dir M_F0 M_F1 δ_mag : ℝ}
    (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hδ_nn : 0 ≤ δ_mag)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {A₁ A₂ A₁_coul A₂_coul : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁_coul z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂_coul z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A₁_coul z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A₂_coul z = 0)
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A₁_coul z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A₂_coul z + grad3D φ₂ z)
    (hdiv_A₁c : ∀ z : R3, divVec3D A₁_coul z = 0)
    (hdiv_A₂c : ∀ z : R3, divVec3D A₂_coul z = 0)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    (hcap_mag : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform1 (fun z => A₁ z - A₂ z) x θ‖ ≤ δ_mag)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) * δ_mag)
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) * δ_mag < 1) :
    let α := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α)
    let L := 3 * R_0
    let η_1 := (80 * R_0 ^ 2 / α) * δ_mag
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2)
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤
      C_F / (Real.log (1 / η_1)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_1)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1)) ^ 2) := by
  intro α θ_α L η_1 A_F C_F
  have hL_pos : 0 < L := by dsimp only [L]; positivity
  have hθ_pos : 0 < θ_α := by dsimp only [θ_α]; positivity
  have hθ_le1 : θ_α ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  set s : ℝ := Real.log (1 / η_1)
  have hs_pos : 0 < s := Real.log_pos (one_lt_one_div hη1_pos hη1_lt1)
  set R' : ℝ := (θ_α / (4 * L)) * s
  have hR'_pos : 0 < R' := by dsimp only [R']; positivity
  have hLR' : L * R' = (θ_α / 4) * s := by dsimp only [R']; field_simp [hL_pos.ne']
  have hη_eq : η_1 = Real.exp (-s) := by
    dsimp only [s]; rw [one_div, Real.log_inv, neg_neg, Real.exp_log hη1_pos]
  have htwo_F := disjoint_patch_curl3D_two_scale_3D hR0_pos hη_dir_pos hδ_nn
    hMF0_nn hMF1_nn hR'_pos hθ₀ hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂
    hF₁_bd hF₂_bd hF₁_d hF₂_d hcap_mag
  dsimp only at htwo_F
  set M_gF : ℝ := 2 * M_F0 + 1
  set ε_F : ℝ := (R' * η_1) ^ θ_α * (M_gF * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α)
  have htwo_F' : ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 ≤
      9 * ((R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := by
    have hηF_eq : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) * R' * δ_mag = R' * η_1 := by
      dsimp only [η_1, α]; ring
    have htail_eq : ((2 * M_F0 + 1) * (3 * R_0) ^ 3 * Real.exp (3 * R_0 * R')) ^
        (1 - (1 / (2 : ℝ)) ^ Nat.ceil (32 / min (1 / 2 : ℝ) (η_dir / 4))) =
        (M_gF * L ^ 3 * Real.exp (L * R')) ^ (1 - θ_α) := by
      dsimp only [M_gF, L, θ_α, α]
    have hexp_eq : (1 / (2 : ℝ)) ^ Nat.ceil (32 / min (1 / 2 : ℝ) (η_dir / 4)) = θ_α := rfl
    rw [hηF_eq, htail_eq, hexp_eq] at htwo_F
    exact htwo_F
  have hR1_rpow : R' ^ θ_α ≤ (1 + (θ_α / (4 * L))) * (1 + s) := by
    have h1 : R' ^ θ_α ≤ (1 + R') ^ θ_α :=
      Real.rpow_le_rpow hR'_pos.le (le_add_of_nonneg_left zero_le_one) hθ_pos.le
    have h2 : (1 + R') ^ θ_α ≤ 1 + R' := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith) hθ_le1
    have h3 : 1 + R' ≤ (1 + (θ_α / (4 * L))) * (1 + s) := by
      dsimp only [R']
      nlinarith [show 0 ≤ θ_α / (4 * L) by positivity, hs_pos]
    exact (h1.trans h2).trans h3
  have hMgF_rpow : (M_gF * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_gF * L ^ 3 := by
    have hMgF_nn : 0 ≤ M_gF * L ^ 3 := by dsimp only [M_gF]; positivity
    have h1 : (M_gF * L ^ 3) ^ (1 - θ_α) ≤ (1 + M_gF * L ^ 3) ^ (1 - θ_α) :=
      Real.rpow_le_rpow hMgF_nn (le_add_of_nonneg_left zero_le_one) (by linarith [hθ_le1])
    have h2 : (1 + M_gF * L ^ 3) ^ (1 - θ_α) ≤ 1 + M_gF * L ^ 3 := by
      calc (1 + M_gF * L ^ 3) ^ (1 - θ_α)
          ≤ (1 + M_gF * L ^ 3) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith [hMgF_nn]) (by linarith [hθ_pos])
        _ = 1 + M_gF * L ^ 3 := Real.rpow_one _
    exact h1.trans h2
  have hexp_rpow : (Real.exp (L * R')) ^ (1 - θ_α) ≤ Real.exp ((θ_α / 4) * s) := by
    calc (Real.exp (L * R')) ^ (1 - θ_α)
        ≤ (Real.exp (L * R')) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity)) (by linarith)
      _ = Real.exp ((θ_α / 4) * s) := by rw [Real.rpow_one, hLR']
  have hεF_le : ε_F ≤ A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s) := by
    dsimp only [ε_F]
    rw [Real.mul_rpow hR'_pos.le hη1_pos.le,
      Real.mul_rpow (by dsimp only [M_gF]; positivity) (Real.exp_pos _).le]
    have hη_pow : η_1 ^ θ_α = Real.exp (-θ_α * s) := by
      rw [hη_eq, ← Real.exp_mul]; congr 1; ring
    rw [hη_pow]
    calc (R' ^ θ_α * Real.exp (-θ_α * s)) *
            ((M_gF * L ^ 3) ^ (1 - θ_α) * (Real.exp (L * R')) ^ (1 - θ_α))
        ≤ (((1 + (θ_α / (4 * L))) * (1 + s)) * Real.exp (-θ_α * s)) *
            ((1 + M_gF * L ^ 3) * Real.exp ((θ_α / 4) * s)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hR1_rpow (Real.exp_pos _).le)
            (mul_le_mul hMgF_rpow hexp_rpow (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = A_F * (1 + s) * (Real.exp (-θ_α * s) * Real.exp ((θ_α / 4) * s)) := by
          dsimp only [A_F, M_gF]; ring
      _ = A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s) := by
          rw [← Real.exp_add]; congr 2; ring
  have h1s_sq : (1 + s) ^ 2 ≤ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (1 - s)]
  have hεF2_le : ε_F ^ 2 ≤ A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s) := by
    have h1 := pow_le_pow_left₀ (by dsimp only [ε_F, M_gF]; positivity) hεF_le 2
    have hexp2 : (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 = Real.exp (-(3 * θ_α / 2) * s) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc ε_F ^ 2 ≤ (A_F * (1 + s) * Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := h1
      _ = A_F ^ 2 * (1 + s) ^ 2 * (Real.exp (-(3 * θ_α / 4) * s)) ^ 2 := by ring
      _ = A_F ^ 2 * (1 + s) ^ 2 * Real.exp (-(3 * θ_α / 2) * s) := by rw [hexp2]
      _ ≤ A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left h1s_sq (sq_nonneg A_F)) (Real.exp_pos _).le
  have hdom3 := pow_mul_exp_neg_le_inv_sq 3 hs_pos (c := 3 * θ_α / 2) (by positivity)
  have hdom5 := pow_mul_exp_neg_le_inv_sq 5 hs_pos (c := 3 * θ_α / 2) (by positivity)
  have h5c : ((3 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 10 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  have h7c : ((5 + 2 : ℕ) : ℝ) / (3 * θ_α / 2) = 14 / (3 * θ_α) := by
    push_cast; field_simp [hθ_pos.ne']; ring
  rw [h5c] at hdom3; rw [h7c] at hdom5
  have hlow_F : (R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 ≤
      (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
        (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 := by
    have hR3 : R' ^ 3 / Real.pi ^ 3 = (θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3 := by
      dsimp only [R']; field_simp [hL_pos.ne', Real.pi_ne_zero]; ring
    calc (R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2
        ≤ ((θ_α ^ 3 / (64 * L ^ 3 * Real.pi ^ 3)) * s ^ 3) *
            (A_F ^ 2 * (2 + 2 * s ^ 2) * Real.exp (-(3 * θ_α / 2) * s)) := by
          rw [hR3]; exact mul_le_mul_of_nonneg_left hεF2_le (by positivity)
      _ = ((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (s ^ 3 * Real.exp (-(3 * θ_α / 2) * s)) +
              2 * (s ^ 5 * Real.exp (-(3 * θ_α / 2) * s))) := by ring
      _ ≤ ((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * ((10 / (3 * θ_α)) ^ 5 / s ^ 2) +
              2 * ((14 / (3 * θ_α)) ^ 7 / s ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (add_le_add (mul_le_mul_of_nonneg_left hdom3 (by norm_num))
              (mul_le_mul_of_nonneg_left hdom5 (by norm_num)))
            (by dsimp only [A_F]; positivity)
      _ = (((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 := by ring
  have hhigh_F : (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2 =
      ((192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2) / s ^ 2 := by
    dsimp only [R']; field_simp [hL_pos.ne', hθ_pos.ne', hs_pos.ne']; ring
  have hcurl_L2 :
      (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤
        C_F / s ^ 2 := by
    calc ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2
        ≤ 9 * ((R' ^ 3 / Real.pi ^ 3) * ε_F ^ 2 + (12 * L ^ 3 * M_F1 ^ 2) / R' ^ 2) := htwo_F'
      _ ≤ 9 * ((((A_F ^ 2 * θ_α ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
            (2 * (10 / (3 * θ_α)) ^ 5 + 2 * (14 / (3 * θ_α)) ^ 7)) / s ^ 2 +
            ((192 * L ^ 5 * M_F1 ^ 2) / θ_α ^ 2) / s ^ 2) := by
          rw [hhigh_F]
          exact mul_le_mul_of_nonneg_left (add_le_add hlow_F le_rfl) (by norm_num)
      _ = C_F / s ^ 2 := by dsimp only [C_F]; ring
  -- Upgrade curl3D L² bound to Coulomb H¹(ℝ³) via solenoidal_vec_L2_and_H1_le_curl3D_L2:
  have hgr_cd1 : ∀ {φ : R3 → ℝ}, ContDiff ℝ (2 : ℕ∞) φ →
      ∀ k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => grad3D φ z k) := fun {φ} hφ k => by
    have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
    rw [heq]; exact contDiff_nat_dR3 (m := 1) k (hφ : ContDiff ℝ ((1 + 1 : ℕ) : ℕ∞) φ)
  have hcurl_A1 : ∀ (z : R3) (i j : Fin 3), curl3D A₁_coul z i j = curl3D A₁ z i j :=
    fun z i j => by
      have hsub_eq : A₁_coul = fun y => A₁ y - grad3D φ₁ y :=
        funext fun y => eq_sub_of_add_eq (hdecomp_A₁ y).symm
      rw [hsub_eq, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₁_cd k).of_le (by norm_num)) (hgr_cd1 hφ₁_cd) z i j,
        curl3D_grad3D_eq_zero hφ₁_cd z, Matrix.zero_apply, sub_zero]
  have hcurl_A2 : ∀ (z : R3) (i j : Fin 3), curl3D A₂_coul z i j = curl3D A₂ z i j :=
    fun z i j => by
      have hsub_eq : A₂_coul = fun y => A₂ y - grad3D φ₂ y :=
        funext fun y => eq_sub_of_add_eq (hdecomp_A₂ y).symm
      rw [hsub_eq, MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
        (fun k => (hA₂_cd k).of_le (by norm_num)) (hgr_cd1 hφ₂_cd) z i j,
        curl3D_grad3D_eq_zero hφ₂_cd z, Matrix.zero_apply, sub_zero]
  let Bd : R3 → R3 := fun z => A₁_coul z - A₂_coul z
  have hBd_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => Bd z k) :=
    fun k => (hA₁c_cd k).sub (hA₂c_cd k)
  have hBd_supp : ∀ z : R3, R_0 < ‖z‖ → Bd z = 0 :=
    fun z hz => by change A₁_coul z - A₂_coul z = 0; rw [hsupp_A₁c z hz, hsupp_A₂c z hz, sub_self]
  have hBd_div0 : ∀ z : R3, divVec3D Bd z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z, hdiv_A₁c z, hdiv_A₂c z, sub_self]
  obtain ⟨hBd_H1, hBd_L2⟩ :=
    solenoidal_vec_L2_and_H1_le_curl3D_L2 hR0_pos hBd_cd hBd_supp hBd_div0
  have hcurl_Bd_eq : (∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D Bd z i j) ^ 2) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      integral_congr_ae (Eventually.of_forall fun z => by
        dsimp only
        rw [MovingMediumAcousticBoundaryRigidity3D.curl3D_sub
          (fun k => (hA₁c_cd k).of_le (by norm_num))
          (fun k => (hA₂c_cd k).of_le (by norm_num)) z i j,
          hcurl_A1 z i j, hcurl_A2 z i j])
  rw [hcurl_Bd_eq] at hBd_H1 hBd_L2
  have hA_L2 : (∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / s ^ 2 := by
    calc (∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2)
        ≤ ((9 / 2 : ℝ) * R_0 ^ 2) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_L2
      _ ≤ ((9 / 2 : ℝ) * R_0 ^ 2) * (C_F / s ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by positivity)
      _ = ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / s ^ 2 := by ring
  have hA_H1 :
      (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / s ^ 2 := by
    calc (∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2)
        = (1 / 2 : ℝ) *
            ∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2 := hBd_H1
      _ ≤ (1 / 2 : ℝ) * (C_F / s ^ 2) :=
          mul_le_mul_of_nonneg_left hcurl_L2 (by norm_num)
      _ = ((1 / 2 : ℝ) * C_F) / s ^ 2 := by ring
  exact ⟨hcurl_L2, hA_L2, hA_H1⟩

/-- **Headline 24-Parameter (`21` Triclinic Hooke Elastic Moduli in `L²(ℝ³)` + `3` Convective
Flow/Vorticity Components in `H¹(ℝ³)`) True Curved-Ray Finite Sensor-Array Squared-Log Recovery
(`κ ≠ 1`, `Γ_- ∩ Γ_+ = ∅`):**
From discrete noisy bidirectional curved-ray qP–Randers arrival times
(`qPRandersFinslerDist3D Ω C_m A_m`, `≤ δ_clock_qPA`) and Riemannian Christoffel-trace arrival
times (`riemDist Ω (1 + K(C_m))`, `≤ δ_clock_K`) at `M_minus × M_plus` transceivers on disjoint
caps `Γ_- × Γ_+`, **all 81 (`21` independent) 3D triclinic Hooke stiffness moduli** (`L²(ℝ³)`) AND
**all 3 Coulomb convective drift / vorticity components** (`L²(ℝ³)`, `∇A ∈ L²(ℝ³)`, and
`curl3D A ∈ L²(ℝ³)`) obey simultaneous closed-form squared-logarithmic stability! -/
theorem curved_ray_convective_24param_hooke_randers_discrete_array_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_C L_Q L_A L_h M_S0 M_S1 M_SV0 M_SV1 M_F0 M_F1 κ
      h_minus h_plus δ_clock_qPA δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqPA_nn : 0 ≤ δ_clock_qPA) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A) (hLh_nn : 0 ≤ L_h)
    (hMw_K_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1) (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D} {A₁ A₂ : R3 → R3}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hdiv_A₁ : ∀ z : R3, divVec3D A₁ z = 0)
    (hdiv_A₂ : ∀ z : R3, divVec3D A₂ z = 0)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε)
    (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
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
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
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
    (hfwd_qPA_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (P_minus i) (Q_plus j) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_qPA)
    (hrev_qPA_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (Q_plus j) (P_minus i) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (Q_plus j) (P_minus i)| ≤
        δ_clock_qPA)
    (hK_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (P_minus i) (Q_plus j)| ≤ δ_clock_K)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2) < 1)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2))
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2) < 1)
    (hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_Q + 2 * L_A) + 1
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + M_w) ^ 2
    let δ_qPA := δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qPA + 24 * R_Ω * C_sub * ε ^ 2
    let δ_mag := δ_qPA + 12 * R_Ω * C_sub * ε ^ 2
    let δ_K := δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_1_curv := (80 * R_0 ^ 2 / α2) * δ_mag
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α2 ^ 2)
    let η_0_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_base := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_base ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α2 ^ 2)
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4_curv)) ^ 2) +
      157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (curl3D A₁ z i j - curl3D A₂ z i j) ^ 2) ≤
      C_F / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁ y k - A₂ y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1_curv)) ^ 2) := by
  intro L M_w C_sub δ_qPA δ_ray4 δ_mag δ_K α4 θ_α4 η_4_curv A_4 C_stab4 α2 θ_α2
    η_1_curv A_F C_F η_0_disc A_base C_SV
  have hR_pos : 0 < R_Ω := by linarith
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  have hpatch_qPA := discrete_array_to_disjoint_patch_qPRandersFinslerDist3D
    hε_nn hε_le
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    (fun k => (hA₁_cd k).continuous)
    (fun k => (hA₂_cd k).continuous)
    hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd hP_in hQ_in hP_mesh hQ_mesh hfwd_qPA_disc hrev_qPA_disc
  have hL_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hδqPA_nn' : 0 ≤ δ_qPA :=
    add_nonneg hδqPA_nn (mul_nonneg (mul_nonneg (by norm_num) hL_nn) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨hdisj, hcap_I4, hcap_I1⟩ :=
    time_reversal_qPRandersFinsler_to_rayTransform4_and_rayTransform1_cap_3D
      hR0_pos hR0_core hcap_ap hcap_le hδqPA_nn' hε_nn hε_le hKC_nn hLQ_nn hLA_nn hθ₀
      (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
      (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
      (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num))
      hsupp_C₁ hsupp_C₂ hsupp_A₁ hsupp_A₂ hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
      hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
      (fun p hp q hq => (hpatch_qPA p hp q hq).1)
      (fun p hp q hq => (hpatch_qPA p hp q hq).2)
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
    add_nonneg (mul_nonneg (by norm_num) hδqPA_nn')
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  have hδmag_nn : 0 ≤ δ_mag :=
    add_nonneg hδqPA_nn'
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  have hδK_nn' : 0 ≤ δ_K :=
    add_nonneg hδK_nn (mul_nonneg (mul_nonneg (by norm_num) hL_nn) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨_, hC_L2⟩ := end_to_end_21moduli_hooke_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
    hδ4_nn hδK_nn' hε_nn hε_le hLh_nn hMw_K_le
    hMS0_nn hMS1_nn hMSV0_nn hMSV1_nn hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hsupp_C₁ hsupp_C₂ hdiv_S₁ hdiv_S₂ hgauge_K₁ hgauge_K₂
    hS₁_bd hS₂_bd hS₁_d hS₂_d hK₁_op hK₂_op hQK₁_lip hQK₂_lip
    hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hcap_I4 hpatch_K hη4_pos hη4_lt1 hη0_pos hη0_lt1
  have htriv_A1 : ∀ z : R3, A₁ z = A₁ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  have htriv_A2 : ∀ z : R3, A₂ z = A₂ z + grad3D (fun _ => (0 : ℝ)) z := by
    intro z; ext k; simp [grad3D_apply, dR3]
  obtain ⟨hcurl_L2, hA_L2, hA_H1⟩ :=
    open_cap_rayTransform1_curl3D_and_coulomb_H1_log_stability_3D
      hR0_pos hη_dir_pos hδmag_nn hMF0_nn hMF1_nn hθ₀
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂
      contDiff_const contDiff_const htriv_A1 htriv_A2 hdiv_A₁ hdiv_A₂
      hF₁_bd hF₂_bd hF₁_d hF₂_d hcap_I1 hη1_pos hη1_lt1
  exact ⟨hdisj, hC_L2, hcurl_L2, hA_L2, hA_H1⟩

/-- **Coordinate-Free Ungauged 24-Parameter (`S⁴(C) = S_sol + d^s T`, `K(C) = K_harm + symGrad3D v`,
`A = A_coul + grad3D φ`) Curved-Ray Finite Sensor-Array Quotient Squared-Log Stability &
Pythagorean Minimum-`L²`-Norm Theorem (`κ ≠ 1`, Zero Gauge Assumption):** -/
theorem curved_ray_convective_24param_ungauged_quotient_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε K_C L_Q L_A L_h M_S0 M_S1 M_SV0 M_SV1 M_F0 M_F1 κ
      h_minus h_plus δ_clock_qPA δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqPA_nn : 0 ≤ δ_clock_qPA) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hKC_nn : 0 ≤ K_C) (hLQ_nn : 0 ≤ L_Q) (hLA_nn : 0 ≤ L_A) (hLh_nn : 0 ≤ L_h)
    (hMw_K_le : (R_Ω * L_h + 1) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1) (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ S_sol₁ S_sol₂ : HookeField3D}
    {T₁ T₂ : SymTensor3Field3D}
    {K_harm₁ K_harm₂ : AnisoMatR 3}
    {A₁ A₂ A₁_coul A₂_coul v₁ v₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hS₁_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₁ z))
    (hS₂_sym : ∀ z : R3, IsTotallySym4PtR3D (S_sol₂ z))
    (hS₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₁ z i j k l))
    (hS₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => S_sol₂ z i j k l))
    (hsupp_S₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₁ z i j k l = 0)
    (hsupp_S₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol₂ z i j k l = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D S_sol₁)
    (hdiv_S₂ : IsDivFreeSym4_3D S_sol₂)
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
    (hgauge_Kh₁ : IsKappaHarmonicGauge3D κ K_harm₁)
    (hgauge_Kh₂ : IsKappaHarmonicGauge3D κ K_harm₂)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hdecomp_K₁ : ∀ z : R3, christoffelTracePt3D (C₁ z) = K_harm₁ z + symGrad3D v₁ z)
    (hdecomp_K₂ : ∀ z : R3, christoffelTracePt3D (C₂ z) = K_harm₂ z + symGrad3D v₂ z)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁_coul z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂_coul z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A₁_coul z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A₂_coul z = 0)
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hsupp_φ₁ : ∀ z : R3, R_0 < ‖z‖ → φ₁ z = 0)
    (hsupp_φ₂ : ∀ z : R3, R_0 < ‖z‖ → φ₂ z = 0)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A₁_coul z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A₂_coul z + grad3D φ₂ z)
    (hdiv_A₁c : ∀ z : R3, divVec3D A₁_coul z = 0)
    (hdiv_A₂c : ∀ z : R3, divVec3D A₂_coul z = 0)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ K_C * ε)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ K_C * ε)
    (hQ₁_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₁ z) u| ≤ ε)
    (hQ₂_bd : ∀ (z u : R3), ‖u‖ = 1 → |longitudinalQuarticPt3D (C₂ z) u| ≤ ε)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε)
    (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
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
    (hS₁_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_sol₁ y i j k l) z| ≤ M_S1)
    (hS₂_d : ∀ (z : R3) (i j k l m : Fin 3),
      |dR3 m (fun y => S_sol₂ y i j k l) z| ≤ M_S1)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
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
    (hfwd_qPA_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (P_minus i) (Q_plus j) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_qPA)
    (hrev_qPA_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₁ A₁ (Q_plus j) (P_minus i) -
        qPRandersFinslerDist3D (Metric.closedBall (0 : R3) R_Ω) C₂ A₂ (Q_plus j) (P_minus i)| ≤
        δ_clock_qPA)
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
        (2 * (δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2) < 1)
    (hη1_pos : 0 < (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2))
    (hη1_lt1 : (80 * R_0 ^ 2 / min (1 / 2 : ℝ) (η_dir / 4)) *
        ((δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * ((1 / 2 : ℝ) + 2 * (162 * K_C + (R_Ω * (L_Q + 2 * L_A) + 1)) ^ 2) * ε ^ 2) < 1)
    (hηK_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2))
    (hηK_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let M_w := R_Ω * (L_Q + 2 * L_A) + 1
    let C_sub := (1 / 2 : ℝ) + 2 * (162 * K_C + M_w) ^ 2
    let δ_qPA := δ_clock_qPA + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qPA + 24 * R_Ω * C_sub * ε ^ 2
    let δ_mag := δ_qPA + 12 * R_Ω * C_sub * ε ^ 2
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_curv := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_1_curv := (80 * R_0 ^ 2 / α2) * δ_mag
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α2 ^ 2)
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
    ((∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_1_curv)) ^ 2) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2) := by
  intro L M_w C_sub δ_qPA δ_ray4 δ_mag α4 θ_α4 η_4_curv A_4 C_stab4 α2 θ_α2
    η_1_curv A_F C_F δ_K η_K_disc A_SV C_SV K_κ
  have hR_pos : 0 < R_Ω := by linarith
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  have hpatch_qPA := discrete_array_to_disjoint_patch_qPRandersFinslerDist3D
    hε_nn hε_le
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    (fun k => (hA₁_cd k).continuous)
    (fun k => (hA₂_cd k).continuous)
    hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd hP_in hQ_in hP_mesh hQ_mesh hfwd_qPA_disc hrev_qPA_disc
  have hL_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hδqPA_nn' : 0 ≤ δ_qPA :=
    add_nonneg hδqPA_nn (mul_nonneg (mul_nonneg (by norm_num) hL_nn) (add_nonneg hhm_nn hhp_nn))
  obtain ⟨hdisj, hcap_I4, hcap_I1⟩ :=
    time_reversal_qPRandersFinsler_to_rayTransform4_and_rayTransform1_cap_3D
      hR0_pos hR0_core hcap_ap hcap_le hδqPA_nn' hε_nn hε_le hKC_nn hLQ_nn hLA_nn hθ₀
      (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
      (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
      (fun k => (hA₁_cd k).of_le (by norm_num))
      (fun k => (hA₂_cd k).of_le (by norm_num))
      hsupp_C₁ hsupp_C₂ hsupp_A₁ hsupp_A₂ hC₁_bd hC₂_bd hQ₁_bd hQ₂_bd hA₁_bd hA₂_bd
      hQ₁_lip hQ₂_lip hA₁_lip hA₂_lip
      (fun p hp q hq => (hpatch_qPA p hp q hq).1)
      (fun p hp q hq => (hpatch_qPA p hp q hq).2)
  have hCsub_nn : 0 ≤ C_sub := by dsimp only [C_sub]; positivity
  have hδ4_nn : 0 ≤ δ_ray4 :=
    add_nonneg (mul_nonneg (by norm_num) hδqPA_nn')
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  have hδmag_nn : 0 ≤ δ_mag :=
    add_nonneg hδqPA_nn'
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hR_pos.le) hCsub_nn) (sq_nonneg ε))
  -- 1. Order-4 solenoidal projection S_sol₁ - S_sol₂ + Pythagoras:
  have hcap_S : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S_sol₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S_sol₂) x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₁_cd i j k l).continuous) hT₁_cd hsupp_S₁ hsupp_T₁ hdecomp_S₁ x θ hθ,
      ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₂_cd i j k l).continuous) hT₂_cd hsupp_S₂ hsupp_T₂ hdecomp_S₂ x θ hθ]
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
      unfold symGrad3To4_3D; dsimp only [Sd_sol, Td]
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
  -- 2. Order-2 Christoffel trace K_harm₁ - K_harm₂ via Rung 14 (A = 0):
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
    ext j l; dsimp only [K₁]; unfold christoffelTracePt3D; simp [hsupp_C₁ z hz]
  have hK₂_supp : ∀ z : R3, R_0 < ‖z‖ → K₂ z = 0 := fun z hz => by
    ext j l; dsimp only [K₂]; unfold christoffelTracePt3D; simp [hsupp_C₂ z hz]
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
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) 0 (P_minus i) (Q_plus j)| ≤
        δ_clock_K := fun i j => by
    simp only [randersBoundaryDist3D_zero_eq_riemDist]; exact hK_fwd_disc i j
  have hrev_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) 0 (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) 0 (Q_plus j) (P_minus i)| ≤
        δ_clock_K := fun i j => by
    simp only [randersBoundaryDist3D_zero_eq_riemDist]; exact hK_rev_disc i j
  have hMw_le0 : (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) * ε ≤ 1 / 2 := by simpa using hMw_K_le
  have hηK_pos0 : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) := by
    simpa using hηK_pos
  have hηK_lt1_0 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
      (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
        24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) < 1 := by
    simpa using hηK_lt1
  obtain ⟨_, hm0, _, _, _, _, _, _⟩ :=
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
      (2 * δ_K + 24 * R_Ω * (5 + 9 * (R_Ω * (L_h + 2 * (0 : ℝ)) + 1) ^ 2) * ε ^ 2) =
      η_K_disc := by
    dsimp only [η_K_disc]; ring
  rw [hη_eq] at hm0
  -- 3. Order-1 Coulomb convective projection A₁_coul - A₂_coul + Helmholtz Pythagoras:
  obtain ⟨_, hA_L2, hA_H1⟩ :=
    open_cap_rayTransform1_curl3D_and_coulomb_H1_log_stability_3D
      hR0_pos hη_dir_pos hδmag_nn hMF0_nn hMF1_nn hθ₀
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂ hA₁c_cd hA₂c_cd hsupp_A₁c hsupp_A₂c
      hφ₁_cd hφ₂_cd hdecomp_A₁ hdecomp_A₂ hdiv_A₁c hdiv_A₂c
      hF₁_bd hF₂_bd hF₁_d hF₂_d hcap_I1 hη1_pos hη1_lt1
  let Ad_coul : R3 → R3 := fun z => A₁_coul z - A₂_coul z
  let φd : R3 → ℝ := fun z => φ₁ z - φ₂ z
  have hAd_div0 : ∀ z : R3, divVec3D Ad_coul z = 0 := fun z => by
    rw [divVec3D_sub (fun k => (hA₁c_cd k).of_le (by norm_num))
      (fun k => (hA₂c_cd k).of_le (by norm_num)) z, hdiv_A₁c z, hdiv_A₂c z, sub_self]
  have hpyth1 := (helmholtz_solenoidal_grad_L2_pythagoras_3D hR0_pos
    (fun k => ((hA₁c_cd k).sub (hA₂c_cd k)).of_le (by norm_num))
    (hφ₁_cd.sub hφ₂_cd)
    (fun z hz => by
      change A₁_coul z - A₂_coul z = 0; rw [hsupp_A₁c z hz, hsupp_A₂c z hz, sub_self])
    (fun z hz => by
      change φ₁ z - φ₂ z = 0; rw [hsupp_φ₁ z hz, hsupp_φ₂ z hz, sub_self])
    hAd_div0).2
  have hgr_sub : ∀ (z : R3) (k : Fin 3),
      Ad_coul z k + grad3D φd z k = A₁ z k - A₂ z k := fun z k => by
    have h1 := congrArg (fun w : R3 => w k) (hdecomp_A₁ z)
    have h2 := congrArg (fun w : R3 => w k) (hdecomp_A₂ z)
    simp only [PiLp.add_apply] at h1 h2
    rw [h1, h2]
    dsimp only [Ad_coul, φd]
    simp only [PiLp.sub_apply]
    rw [grad3D_apply, grad3D_apply, grad3D_apply,
      dR3_sub_apply (hφ₁_cd.differentiable (by norm_num))
        (hφ₂_cd.differentiable (by norm_num)) k z]
    ring
  have hpyth1' : (∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ∑ k : Fin 3, ∫ z : R3, (A₁ z k - A₂ z k) ^ 2 := by
    refine hpyth1.trans_eq ?_
    refine Finset.sum_congr rfl fun k _ =>
      integral_congr_ae (Eventually.of_forall fun z => ?_)
    change (Ad_coul z k + grad3D φd z k) ^ 2 = _
    rw [hgr_sub z k]
  exact ⟨hdisj, hS_L2, hpyth4', hm0, hA_L2, hA_H1, hpyth1'⟩

/-- **Exact Nonlinear Curved-Ray Potential-Flow Boundary Reciprocity Invisibility Theorem &
Smooth Non-Zero Potential-Drift Gauge Witness (`qPRandersFinslerDist3D Ω C (A₀ + grad3D φ) =
qPRandersFinslerDist3D Ω C A₀`):**
1. For **every** `C¹` potential `φ : R3 → ℝ`, **every** `C⁰` Hooke tensor field `C` (`|Q_C| ≤ ε ≤
   1 / 4`), **every** `C⁰` drift `A₀`, and **every** `C¹` trajectory `AdmissibleCurve Ω p q γ`:
   `qPRandersFinslerCurveAction3D C (fun z => A₀ z + grad3D φ z) γ 0 1 =
     qPRandersFinslerCurveAction3D C A₀ γ 0 1 + (φ q - φ p)`;
2. Whenever `φ p = φ q` (in particular for **all** boundary pairs `p, q ∈ sphere 0 R_Ω` when
   `R_0 < R_Ω` and `φ` vanishes outside `closedBall 0 R_0`), the exact nonlinear curved-ray
   distance satisfies `qPRandersFinslerDist3D Ω C (fun z => A₀ z + grad3D φ z) p q =
   qPRandersFinslerDist3D Ω C A₀ p q` **identically**;
3. For every `0 < R_0 < R_Ω`, there exists an explicit `C^∞_c(B(0, R_0))` potential `φ_wit` whose
   gradient `A_pot = grad3D φ_wit` is **strictly non-zero** (`A_pot 0 0 = 1`) with `curl3D A_pot =
   0` yet is **100% invisible to curved-ray `qPRandersFinslerDist3D` at every boundary pair**! -/
theorem curved_ray_qPRanders_potential_flow_exact_reciprocity_invisibility_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_lt : R_0 < R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {C : HookeField3D} {A₀ : R3 → R3}
    (hC_cont : ∀ i j k l : Fin 3, Continuous (fun z => C z i j k l))
    (hA₀_cont : ∀ k : Fin 3, Continuous (fun z => A₀ z k))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε) :
    (∀ (Ω : Set R3) (φ : R3 → ℝ) (p q : R3) (γ : ℝ → R3),
      ContDiff ℝ (2 : ℕ∞) φ →
      AdmissibleCurve Ω p q γ →
      qPRandersFinslerCurveAction3D C (fun z => A₀ z + grad3D φ z) γ 0 1 =
        qPRandersFinslerCurveAction3D C A₀ γ 0 1 + (φ q - φ p)) ∧
    (∀ (Ω : Set R3) (φ : R3 → ℝ) (p q : R3),
      ContDiff ℝ (2 : ℕ∞) φ →
      φ p = φ q →
      qPRandersFinslerDist3D Ω C (fun z => A₀ z + grad3D φ z) p q =
        qPRandersFinslerDist3D Ω C A₀ p q) ∧
    (∃ (φ_wit : R3 → ℝ),
      (∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) φ_wit) ∧
      (∀ z : R3, R_0 < ‖z‖ → φ_wit z = 0) ∧
      (∀ z : R3, R_0 < ‖z‖ → grad3D φ_wit z = 0) ∧
      grad3D φ_wit 0 0 = 1 ∧
      (∀ z : R3, curl3D (grad3D φ_wit) z = 0) ∧
      (∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        qPRandersFinslerDist3D Ω C (fun z => A₀ z + grad3D φ_wit z) p q =
          qPRandersFinslerDist3D Ω C A₀ p q)) := by
  have hact_shift : ∀ (Ω : Set R3) (φ : R3 → ℝ) (p q : R3) (γ : ℝ → R3),
      ContDiff ℝ (2 : ℕ∞) φ →
      AdmissibleCurve Ω p q γ →
      qPRandersFinslerCurveAction3D C (fun z => A₀ z + grad3D φ z) γ 0 1 =
        qPRandersFinslerCurveAction3D C A₀ γ 0 1 + (φ q - φ p) :=
    fun Ω φ p q γ hφ_cd hγ => by
      have hφ1 : ContDiff ℝ (1 : ℕ∞) φ := hφ_cd.of_le (by norm_num)
      have hgr_cont : ∀ k : Fin 3, Continuous (fun z => grad3D φ z k) := fun k => by
        have heq : (fun z : R3 => grad3D φ z k) = dR3 k φ := funext fun z => grad3D_apply φ z k
        rw [heq]
        exact (contDiff_nat_dR3 (m := 0) k
          (hφ1 : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) φ)).continuous
      have hcont_base := continuous_qPRandersFinslerSpeed3D_along_curve
        hε_nn hε_le hC_cont hA₀_cont hQ_bd hγ.2.2.2
      have hd_cont : Continuous (deriv γ) := (contDiff_one_iff_deriv.mp hγ.2.2.2).2
      have hcont_gr : Continuous (fun t : ℝ => ⟪grad3D φ (γ t), deriv γ t⟫) := by
        have heq : (fun t : ℝ => ⟪grad3D φ (γ t), deriv γ t⟫) =
            fun t => ∑ k : Fin 3, grad3D φ (γ t) k * deriv γ t k :=
          funext fun t => inner_R3_eq_sum _ _
        rw [heq]
        exact continuous_finsetSum3D Finset.univ fun k _ =>
          ((hgr_cont k).comp hγ.2.2.2.continuous).mul
            ((EuclideanSpace.proj k : R3 →L[ℝ] ℝ).continuous.comp hd_cont)
      have hderiv_φγ : ∀ t : ℝ,
          HasDerivAt (fun s : ℝ => φ (γ s)) ⟪grad3D φ (γ t), deriv γ t⟫ t := fun t => by
        have h1d := (hφ1.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t
          (hγ.2.2.2.differentiable one_ne_zero t).hasDerivAt
        have hv_decomp : deriv γ t = ∑ k : Fin 3, (deriv γ t k) • e3 k := by
          rw [Fin.sum_univ_three]; ext l; fin_cases l <;> simp [e3]
        have happ := congrArg (fderiv ℝ φ (γ t)) hv_decomp
        have hval : fderiv ℝ φ (γ t) (deriv γ t) = ⟪grad3D φ (γ t), deriv γ t⟫ := by
          rw [happ, map_sum, inner_R3_eq_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [map_smul, smul_eq_mul, grad3D_apply]; dsimp only [dR3]; ring
        rwa [hval] at h1d
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv_φγ t) (hcont_gr.intervalIntegrable 0 1)
      rw [hγ.2.1, hγ.1] at hftc
      unfold qPRandersFinslerCurveAction3D
      have hpt : (fun t : ℝ => qPRandersFinslerSpeed3D C (fun z => A₀ z + grad3D φ z)
            (γ t) (deriv γ t)) =
          fun t => qPRandersFinslerSpeed3D C A₀ (γ t) (deriv γ t) +
            ⟪grad3D φ (γ t), deriv γ t⟫ := funext fun t => by
        unfold qPRandersFinslerSpeed3D; rw [inner_add_left]; ring
      rw [hpt, intervalIntegral.integral_add (hcont_base.intervalIntegrable 0 1)
        (hcont_gr.intervalIntegrable 0 1), hftc]
  have hdist_inv : ∀ (Ω : Set R3) (φ : R3 → ℝ) (p q : R3),
      ContDiff ℝ (2 : ℕ∞) φ →
      φ p = φ q →
      qPRandersFinslerDist3D Ω C (fun z => A₀ z + grad3D φ z) p q =
        qPRandersFinslerDist3D Ω C A₀ p q := fun Ω φ p q hφ_cd hpq => by
    unfold qPRandersFinslerDist3D
    congr 1; ext L
    constructor
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨γ, hγ, ?_⟩
      rw [hact_shift Ω φ p q γ hφ_cd hγ, hpq, sub_self, add_zero]
    · rintro ⟨γ, hγ, rfl⟩
      refine ⟨γ, hγ, ?_⟩
      rw [hact_shift Ω φ p q γ hφ_cd hγ, hpq, sub_self, add_zero]
  refine ⟨hact_shift, hdist_inv, ?_⟩
  obtain ⟨hAg_cd, hAg_supp, hAg_00, hAg_curl, -, -, -, -⟩ :=
    concrete_randers_gauge_vs_field_dichotomy_witness_3D hR0_pos
  let φ_wit : R3 → ℝ := fun z => z 0 * airyCutoff3D R_0 z
  have hcut_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) (airyCutoff3D R_0) := fun m => by
    have hproj : ∀ k : Fin 3, ContDiff ℝ ((m : ℕ) : ℕ∞) (fun z : R3 => z k) := fun k =>
      (EuclideanSpace.proj k : R3 →L[ℝ] ℝ).contDiff
    have hsum := contDiff_finsetSum3D Finset.univ fun k _ => (hproj k).pow 2
    unfold airyCutoff3D
    exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hsum).div_const _)
  have hφ_cd : ∀ m : ℕ, ContDiff ℝ ((m : ℕ) : ℕ∞) φ_wit := fun m =>
    ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).contDiff).mul (hcut_cd m)
  have hφ_supp : ∀ z : R3, R_0 < ‖z‖ → φ_wit z = 0 := fun z hz => by
    dsimp only [φ_wit]
    have hcut0 : airyCutoff3D R_0 z = 0 := by
      unfold airyCutoff3D
      apply Real.smoothTransition.zero_of_nonpos
      rw [← norm_sq_R3_eq_sum, div_nonpos_iff]
      right; refine ⟨?_, by positivity⟩
      have hsq := pow_lt_pow_left₀ hz hR0_pos.le two_ne_zero
      nlinarith [hR0_pos, hsq]
    rw [hcut0, mul_zero]
  refine ⟨φ_wit, hφ_cd, hφ_supp, hAg_supp, hAg_00, hAg_curl, fun p hp q hq => ?_⟩
  have hp_gt : R_0 < ‖p‖ := by
    have hnp : ‖p‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hp
    linarith
  have hq_gt : R_0 < ‖q‖ := by
    have hnq : ‖q‖ = R_Ω := by simpa [Metric.mem_sphere, dist_zero_right] using hq
    linarith
  exact hdist_inv (Metric.closedBall (0 : R3) R_Ω) φ_wit p q (hφ_cd 2)
    (by rw [hφ_supp p hp_gt, hφ_supp q hq_gt])

end MathlibExt.Analysis.Scattering.ConvectiveQuasiPRandersFinslerRigidity3D
