/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.Order4LongitudinalRayTransformHookeClosure3D

/-!
# Coordinate-Free Ungauged 21-Moduli 3D Triclinic Hooke Quotient Rigidity, Finite Discrete
  Seismic Sensor-Array Stability & Unified 30-Parameter Multi-Physics Grand Closure (Rung 17)

This module establishes **Rung 17** of the `BDRY-RIGIDITY-3D-PARTIAL` flagship stack, uniting our
coordinate-free ungauged quotient & finite discrete sensor-array architecture (Rungs 13–14) with
our full 21-moduli 3D triclinic Hooke Bianchi–Christoffel & Order-4 longitudinal X-ray stack
(Rungs 15–16):

1. **Nonlinear Elastic qP Straight-Ray Travel Time, Exact Non-Cauchy Skew-Hooke Travel-Time
   Invariance, Two-Endpoint Sensor-Mesh Lipschitz Continuity & `O(R_Ω ε²)` Order-4 X-Ray
   Calibration (`Section 1`):**
   - `chordUnitDir3D` & `qPStraightTravelTime3D`: nonlinear elastic qP chord travel time
     `‖q - p‖ * ∫_{0}^{1} √(1 + Q_C((1 - u) p + u q, θ_{pq})) du` (`θ_{pq} = (q - p) / ‖q - p‖`).
   - `qPStraightTravelTime3D_skewHooke4_invariance`: adding **any** 6-parameter non-Cauchy
     skew-Hooke field `skewHooke4Pt3D (H z)` leaves `qPStraightTravelTime3D` **identically
     invariant** between every pair of points `(p, q) ∈ ℝ³ × ℝ³`!
   - `abs_qPStraightTravelTime3D_sub_le_endpoints` &
     `discrete_array_to_disjoint_patch_qPStraightTravelTime3D`: proves two-endpoint spatial +
     directional Lipschitz continuity of `qPStraightTravelTime3D` (`L' * ‖θ - θ'‖ ≤ 2 (‖p - p'‖ +
     ‖q - q'‖)`) and transfers noisy finite transceiver-array (`Fin M_- × Fin M_+`) qP arrival
     times to continuous disjoint-patch `Γ_- × Γ_+` (`Γ_- ∩ Γ_+ = ∅`) bounds!
   - `disjoint_patch_qPStraightTravelTime3D_to_rayTransform4_cap_3D`: calibrates disjoint-patch
     nonlinear qP chord travel-time discrepancy directly into open-cap Order-4 longitudinal X-ray
     bounds `‖I₄(C₁) - I₄(C₂)‖ ≤ 2 * δ_qP + 2 * R_Ω * ε ^ 2` on `‖θ - θ₀‖ < η_dir`!

2. **Coordinate-Free Ungauged `Sym⁴ / d^s(Sym³)` × `Sym² / d^s(T¹)` 21-Moduli Quotient Recovery,
   Exact Gauge Equivalence & Finite Discrete Sensor-Array (`Fin M_- × Fin M_+`) Stability
   (`Section 2`):**
   - `discrete_sensor_array_21moduli_hooke_disjoint_patch_log_stability_3D`: **Finite discrete
     transceiver-array (`Fin M_- × Fin M_+` on `Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`)** squared-log `L²(ℝ³)`
     recovery of all `81` (`21` independent) triclinic Hooke stiffness components from discrete qP
     and Christoffel-trace travel times!
   - `ungauged_21moduli_hooke_open_cap_minimum_norm_log_stability_3D` &
     `ungauged_21moduli_hooke_open_cap_exact_gauge_equivalence_3D`: **Zero-gauge-assumption**
     recovery of the unique minimum-`L²`-norm solenoidal/harmonic projections and **exact potential
     gauge equivalence** `S⁴(C₁ - C₂) = symGrad3To4_3D (T₁ - T₂)` ∧
     `K(C₁ - C₂) = symGrad3D (v₁ - v₂)` directly from ungauged `(I₄(C), I₂(K(C)))` data!

3. **Unified 30-Parameter (`21` Triclinic Hooke Elastic + `6` Riemannian/Gravitational + `3`
   Magnetic/Spacetime-Rotation) Multi-Physics Grand Closure & 5-Fold Obstruction Suite
   (`Section 3`):**
   - `unified_30param_hooke_randers_discrete_array_disjoint_patch_log_stability_3D`: simultaneous
     finite-array disjoint-patch squared-logarithmic recovery of all `21` Hooke elastic moduli
     (`L²(ℝ³)`), all `6` background metric / gravitational potentials (`H⁴(ℝ³)`), and all `3`
     magnetic / frame-dragging potentials (`H¹(ℝ³)`).
   - `triclinic_hooke_randers_fivefold_obstruction_suite_3D`: packages all 5 sharp mathematical
     obstructions (Order-4 potential `d^s T ∈ ker I₄`, pure non-Cauchy TT `W_wit ∈ ker I₄` &
     `τ_qP(C + W_wit) = τ_qP(C)`, critical `κ = 1` Hessian gauge failure, universal finite-sensor
     `δ = 0` aliasing for any `S : Finset (R3 × R3)`, and non-simple trapping-barrier invisibility)
     into one capstone theorem!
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

namespace MathlibExt.Analysis.Scattering.UngaugedDiscreteArrayTriclinicHookeClosure3D

/-! ## Section 1: Nonlinear Elastic qP Straight-Ray Travel Time, Exact Skew-Hooke Invariance,
    Two-Endpoint Sensor-Mesh Lipschitz Continuity & `O(R_Ω ε²)` Order-4 X-Ray Calibration -/

/-- Unit chord direction `(‖q - p‖⁻¹) • (q - p)` between transceivers `p, q ∈ ℝ³`. -/
noncomputable def chordUnitDir3D (p q : R3) : R3 :=
  (‖q - p‖⁻¹ : ℝ) • (q - p)

lemma norm_chordUnitDir3D {p q : R3} (hpq : p ≠ q) :
    ‖chordUnitDir3D p q‖ = 1 := by
  have hpos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  unfold chordUnitDir3D
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']

/-- Scale-free chord-direction stability bound: for any two non-degenerate chords `p ≠ q` and
`p' ≠ q'` in `ℝ³`,
`‖q' - p'‖ * ‖chordUnitDir3D p q - chordUnitDir3D p' q'‖ ≤ 2 * (‖p - p'‖ + ‖q - q'‖)`! -/
lemma norm_mul_chordUnitDir3D_sub_le {p q p' q' : R3} (hpq : p ≠ q) (hpq' : p' ≠ q') :
    ‖q' - p'‖ * ‖chordUnitDir3D p q - chordUnitDir3D p' q'‖ ≤
      2 * (‖p - p'‖ + ‖q - q'‖) := by
  set L := ‖q - p‖
  set L' := ‖q' - p'‖
  have hL_pos : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  have hL'_pos : 0 < L' := norm_pos_iff.mpr (sub_ne_zero.mpr hpq'.symm)
  have hsmul : L' • (chordUnitDir3D p q - chordUnitDir3D p' q') =
      ((q - p) - (q' - p')) + ((L' - L) / L) • (q - p) := by
    unfold chordUnitDir3D
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hL'_pos.ne', one_smul]
    have hsc : L' * L⁻¹ = 1 + (L' - L) / L := by field_simp [hL_pos.ne']; ring
    change (L' * L⁻¹) • (q - p) - (q' - p') = _
    rw [hsc, add_smul, one_smul]
    abel
  have hnorm_lhs : L' * ‖chordUnitDir3D p q - chordUnitDir3D p' q'‖ =
      ‖L' • (chordUnitDir3D p q - chordUnitDir3D p' q')‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL'_pos]
  rw [hnorm_lhs, hsmul]
  have hdiff_le : ‖(q - p) - (q' - p')‖ ≤ ‖p - p'‖ + ‖q - q'‖ := by
    have hrew : (q - p) - (q' - p') = (q - q') - (p - p') := by abel
    rw [hrew]
    exact (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hL_diff : |L' - L| ≤ ‖(q - p) - (q' - p')‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le (q - p) (q' - p')
  calc ‖((q - p) - (q' - p')) + ((L' - L) / L) • (q - p)‖
      ≤ ‖(q - p) - (q' - p')‖ + ‖((L' - L) / L) • (q - p)‖ := norm_add_le _ _
    _ = ‖(q - p) - (q' - p')‖ + |L' - L| := by
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hL_pos]
        congr 1
        exact div_mul_cancel₀ _ hL_pos.ne'
    _ ≤ 2 * ‖(q - p) - (q' - p')‖ := by linarith
    _ ≤ 2 * (‖p - p'‖ + ‖q - q'‖) := by linarith

/-- Nonlinear near-isotropic qP straight-ray travel time between transceivers `p, q ∈ ℝ³`:
`τ_qP(C; p, q) = ‖q - p‖ * ∫_{u ∈ [0, 1]} √(1 + Q_C((1 - u) p + u q, θ_{pq})) du`. -/
noncomputable def qPStraightTravelTime3D (C : HookeField3D) (p q : R3) : ℝ :=
  let θ := chordUnitDir3D p q
  ‖q - p‖ * ∫ u in (0 : ℝ)..1,
    Real.sqrt (1 + longitudinalQuarticPt3D (C ((1 - u) • p + u • q)) θ)

/-- **Exact Nonlinear qP Straight-Ray Travel-Time Invariance Under Arbitrary 6-Parameter Skew-Hooke
Perturbations (`τ_qP(C + W(H); p, q) = τ_qP(C; p, q)`):**
For **every** baseline 4-tensor field `C : HookeField3D`, **every** auxiliary 4-tensor field
`H : HookeField3D`, and **every** transceiver pair `(p, q) ∈ ℝ³ × ℝ³`, adding the non-Cauchy
skew-Hooke field `z ↦ skewHooke4Pt3D (H z)` leaves `qPStraightTravelTime3D` **identically
unchanged**! -/
theorem qPStraightTravelTime3D_skewHooke4_invariance (C H : HookeField3D) (p q : R3) :
    qPStraightTravelTime3D
        (fun z i j k l => C z i j k l + skewHooke4Pt3D (H z) i j k l) p q =
      qPStraightTravelTime3D C p q := by
  unfold qPStraightTravelTime3D
  dsimp only
  congr 1
  refine intervalIntegral.integral_congr fun u _ => ?_
  congr 2
  have hlin : longitudinalQuarticPt3D
      (fun i j k l => C ((1 - u) • p + u • q) i j k l +
        skewHooke4Pt3D (H ((1 - u) • p + u • q)) i j k l)
      (chordUnitDir3D p q) =
      longitudinalQuarticPt3D (C ((1 - u) • p + u • q)) (chordUnitDir3D p q) +
        longitudinalQuarticPt3D (skewHooke4Pt3D (H ((1 - u) • p + u • q)))
          (chordUnitDir3D p q) := by
    unfold longitudinalQuarticPt3D
    simp only [Fin.sum_univ_three]
    ring
  rw [hlin, (longitudinalQuarticPt3D_skewHooke4_eq_zero _ _).1, add_zero]

private lemma abs_sqrt_one_add_sub_linear {q : ℝ} (hq : |q| ≤ 1 / 2) :
    |Real.sqrt (1 + q) - (1 + q / 2)| ≤ q ^ 2 / 4 := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hq
  have h1q : 0 ≤ 1 + q := by linarith
  have hdenom_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + q) + (1 + q / 2) := by
    have hrt_nn : 0 ≤ Real.sqrt (1 + q) := Real.sqrt_nonneg _
    have hlin_ge : (3 / 4 : ℝ) ≤ 1 + q / 2 := by linarith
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

private lemma abs_quartic_unit_dir_sub_le {T : Tensor4Pt3D} {ε_c : ℝ}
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

/-- **Two-Endpoint Spatial + Directional Lipschitz Continuity of `qPStraightTravelTime3D`:**
For any `C¹` Hooke perturbation `C : HookeField3D` with `|Q_C(z, θ)| ≤ ε` (`0 ≤ ε ≤ 1 / 4`),
`|C z i j k l| ≤ M_C`, and `|fderiv ℝ (z ↦ Q_C(z, θ)) z w| ≤ L_Q * ‖w‖` (`‖θ‖ = 1`), any two
non-degenerate chords `p ≠ q`, `p' ≠ q'` inside `closedBall (0 : R3) R_Ω` satisfy:
`|qPStraightTravelTime3D C p q - qPStraightTravelTime3D C p' q'|
  ≤ (√(1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖)`! -/
theorem abs_qPStraightTravelTime3D_sub_le_endpoints
    {R_Ω ε M_C L_Q : ℝ} (_hR_nn : 0 ≤ R_Ω) (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMC_nn : 0 ≤ M_C) (hLQ_nn : 0 ≤ L_Q)
    {C : HookeField3D}
    (hC_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C z i j k l))
    (hQ_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C z) θ| ≤ ε)
    (hC_bd : ∀ (z : R3) (i j k l : Fin 3), |C z i j k l| ≤ M_C)
    (hQ_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C y) θ) z w| ≤ L_Q * ‖w‖)
    {p q p' q' : R3} (hpq : p ≠ q) (hpq' : p' ≠ q')
    (hp' : p' ∈ Metric.closedBall (0 : R3) R_Ω) (hq' : q' ∈ Metric.closedBall (0 : R3) R_Ω) :
    |qPStraightTravelTime3D C p q - qPStraightTravelTime3D C p' q'| ≤
      (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := by
  set θ := chordUnitDir3D p q
  set θ' := chordUnitDir3D p' q'
  have hθ : ‖θ‖ = 1 := norm_chordUnitDir3D hpq
  have hθ' : ‖θ'‖ = 1 := norm_chordUnitDir3D hpq'
  set F : ℝ → ℝ := fun u =>
    Real.sqrt (1 + longitudinalQuarticPt3D (C ((1 - u) • p + u • q)) θ)
  set F' : ℝ → ℝ := fun u =>
    Real.sqrt (1 + longitudinalQuarticPt3D (C ((1 - u) • p' + u • q')) θ')
  have hcont_line : ∀ (a b v : R3), Continuous (fun u : ℝ =>
      Real.sqrt (1 + longitudinalQuarticPt3D (C ((1 - u) • a + u • b)) v)) :=
    fun a b v => by
      have hlin : Continuous (fun u : ℝ => (1 - u) • a + u • b) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hQ : Continuous (fun u : ℝ =>
          longitudinalQuarticPt3D (C ((1 - u) • a + u • b)) v) :=
        continuous_finsetSum3D Finset.univ fun i _ =>
          continuous_finsetSum3D Finset.univ fun j _ =>
            continuous_finsetSum3D Finset.univ fun k _ =>
              continuous_finsetSum3D Finset.univ fun l _ =>
                (((((hC_cd i j k l).continuous.comp hlin).mul continuous_const).mul
                  continuous_const).mul continuous_const).mul continuous_const
      exact Real.continuous_sqrt.comp (continuous_const.add hQ)
  have hF_cont : Continuous F := hcont_line p q θ
  have hF'_cont : Continuous F' := hcont_line p' q' θ'
  have hI_bd : |∫ u in (0 : ℝ)..1, F u| ≤ Real.sqrt (1 + ε) := by
    calc |∫ u in (0 : ℝ)..1, F u|
        ≤ ∫ u in (0 : ℝ)..1, |F u| := intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ _u in (0 : ℝ)..1, Real.sqrt (1 + ε) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (hF_cont.abs.intervalIntegrable 0 1) intervalIntegrable_const fun u _ => ?_
          dsimp only [F]
          rw [abs_of_nonneg (Real.sqrt_nonneg _)]
          have hQu := (abs_le.mp (hQ_bd ((1 - u) • p + u • q) θ hθ)).2
          exact Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (1 + ε) := by rw [intervalIntegral.integral_const, sub_zero, one_smul]
  have hL'_le : ‖q' - p'‖ ≤ 2 * R_Ω := by
    have h1 : ‖p'‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hp'
    have h2 : ‖q'‖ ≤ R_Ω := by simpa [Metric.mem_closedBall, dist_zero_right] using hq'
    calc ‖q' - p'‖ ≤ ‖q'‖ + ‖p'‖ := norm_sub_le _ _
      _ ≤ 2 * R_Ω := by linarith
  have hQ_diff_mvt : ∀ z₁ z₂ : R3,
      |longitudinalQuarticPt3D (C z₁) θ - longitudinalQuarticPt3D (C z₂) θ| ≤
        L_Q * ‖z₁ - z₂‖ := fun z₁ z₂ => by
    let gQ : R3 → ℝ := fun y => longitudinalQuarticPt3D (C y) θ
    have hgQ_cd : ContDiff ℝ (1 : ℕ∞) gQ :=
      contDiff_finsetSum3D Finset.univ fun i _ =>
        contDiff_finsetSum3D Finset.univ fun j _ =>
          contDiff_finsetSum3D Finset.univ fun k _ =>
            contDiff_finsetSum3D Finset.univ fun l _ =>
              ((((hC_cd i j k l).mul contDiff_const).mul contDiff_const).mul contDiff_const).mul
                contDiff_const
    have hgQ_diff : Differentiable ℝ gQ := hgQ_cd.differentiable one_ne_zero
    have hfd_le : ∀ y : R3, ‖fderiv ℝ gQ y‖ ≤ L_Q := fun y =>
      ContinuousLinearMap.opNorm_le_bound _ hLQ_nn fun w => by
        rw [Real.norm_eq_abs]; exact hQ_lip θ y w hθ
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => hgQ_diff y) (fun y _ => hfd_le y) (Set.mem_univ z₂) (Set.mem_univ z₁)
  have hpt_diff : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ‖q' - p'‖ * |F u - F' u| ≤
        (2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := fun u hu => by
    set z_u := (1 - u) • p + u • q
    set z'_u := (1 - u) • p' + u • q'
    have hzu_diff : ‖z_u - z'_u‖ ≤ ‖p - p'‖ + ‖q - q'‖ := by
      have hrew : z_u - z'_u = (1 - u) • (p - p') + u • (q - q') := by
        dsimp only [z_u, z'_u]; ext m; simp; ring
      rw [hrew]
      calc ‖(1 - u) • (p - p') + u • (q - q')‖
          ≤ ‖(1 - u) • (p - p')‖ + ‖u • (q - q')‖ := norm_add_le _ _
        _ = (1 - u) * ‖p - p'‖ + u * ‖q - q'‖ := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (by linarith [hu.2]), abs_of_nonneg hu.1]
        _ ≤ 1 * ‖p - p'‖ + 1 * ‖q - q'‖ :=
            add_le_add (mul_le_mul_of_nonneg_right (by linarith [hu.1]) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _))
        _ = ‖p - p'‖ + ‖q - q'‖ := by ring
    have hsqrt_lip : |F u - F' u| ≤
        |longitudinalQuarticPt3D (C z_u) θ - longitudinalQuarticPt3D (C z'_u) θ'| := by
      dsimp only [F, F']
      set q₁ := longitudinalQuarticPt3D (C z_u) θ
      set q₂ := longitudinalQuarticPt3D (C z'_u) θ'
      have hq₁ := (abs_le.mp (hQ_bd z_u θ hθ)).1
      have hq₂ := (abs_le.mp (hQ_bd z'_u θ' hθ')).1
      have hrt1 : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q₁) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hrt2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 + q₂) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hsum_ge1 : (1 : ℝ) ≤ Real.sqrt (1 + q₁) + Real.sqrt (1 + q₂) := by linarith
      have hconj : (Real.sqrt (1 + q₁) - Real.sqrt (1 + q₂)) *
          (Real.sqrt (1 + q₁) + Real.sqrt (1 + q₂)) = q₁ - q₂ := by
        nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 + q₁),
          Real.sq_sqrt (by linarith : 0 ≤ 1 + q₂)]
      have habs_conj : |Real.sqrt (1 + q₁) - Real.sqrt (1 + q₂)| *
          (Real.sqrt (1 + q₁) + Real.sqrt (1 + q₂)) = |q₁ - q₂| := by
        have h1 := congrArg abs hconj
        have hsum_pos : 0 < Real.sqrt (1 + q₁) + Real.sqrt (1 + q₂) := by linarith
        rw [abs_mul, abs_of_pos hsum_pos] at h1
        exact h1
      nlinarith [abs_nonneg (Real.sqrt (1 + q₁) - Real.sqrt (1 + q₂)), hsum_ge1, habs_conj]
    have hsp := (hQ_diff_mvt z_u z'_u).trans (mul_le_mul_of_nonneg_left hzu_diff hLQ_nn)
    have hdir_part := abs_quartic_unit_dir_sub_le (hC_bd z'_u) hθ hθ'
    have hQ_tot : |longitudinalQuarticPt3D (C z_u) θ - longitudinalQuarticPt3D (C z'_u) θ'| ≤
        L_Q * (‖p - p'‖ + ‖q - q'‖) + 324 * M_C * ‖θ - θ'‖ := by
      have hsplit_q : longitudinalQuarticPt3D (C z_u) θ - longitudinalQuarticPt3D (C z'_u) θ' =
          (longitudinalQuarticPt3D (C z_u) θ - longitudinalQuarticPt3D (C z'_u) θ) +
          (longitudinalQuarticPt3D (C z'_u) θ - longitudinalQuarticPt3D (C z'_u) θ') := by ring
      rw [hsplit_q]
      exact (abs_add_le _ _).trans (add_le_add hsp hdir_part)
    have hchord_dir := norm_mul_chordUnitDir3D_sub_le hpq hpq'
    calc ‖q' - p'‖ * |F u - F' u|
        ≤ ‖q' - p'‖ * (L_Q * (‖p - p'‖ + ‖q - q'‖) + 324 * M_C * ‖θ - θ'‖) :=
          mul_le_mul_of_nonneg_left (hsqrt_lip.trans hQ_tot) (norm_nonneg _)
      _ = (‖q' - p'‖ * L_Q) * (‖p - p'‖ + ‖q - q'‖) +
            324 * M_C * (‖q' - p'‖ * ‖θ - θ'‖) := by ring
      _ ≤ (2 * R_Ω * L_Q) * (‖p - p'‖ + ‖q - q'‖) +
            324 * M_C * (2 * (‖p - p'‖ + ‖q - q'‖)) :=
          add_le_add
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL'_le hLQ_nn)
              (add_nonneg (norm_nonneg _) (norm_nonneg _)))
            (mul_le_mul_of_nonneg_left hchord_dir (by positivity))
      _ = (2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := by ring
  unfold qPStraightTravelTime3D
  change |‖q - p‖ * (∫ u in (0 : ℝ)..1, F u) - ‖q' - p'‖ * (∫ u in (0 : ℝ)..1, F' u)| ≤ _
  have hsplit : ‖q - p‖ * (∫ u in (0 : ℝ)..1, F u) - ‖q' - p'‖ * (∫ u in (0 : ℝ)..1, F' u) =
      (‖q - p‖ - ‖q' - p'‖) * (∫ u in (0 : ℝ)..1, F u) +
        ‖q' - p'‖ * ((∫ u in (0 : ℝ)..1, F u) - ∫ u in (0 : ℝ)..1, F' u) := by ring
  have hL_sub : |‖q - p‖ - ‖q' - p'‖| ≤ ‖p - p'‖ + ‖q - q'‖ := by
    have hrew : (q - p) - (q' - p') = (q - q') - (p - p') := by abel
    calc |‖q - p‖ - ‖q' - p'‖| ≤ ‖(q - p) - (q' - p')‖ := abs_norm_sub_norm_le _ _
      _ = ‖(q - q') - (p - p')‖ := by rw [hrew]
      _ ≤ ‖p - p'‖ + ‖q - q'‖ := (norm_sub_le _ _).trans_eq (add_comm _ _)
  have hterm1 : |(‖q - p‖ - ‖q' - p'‖) * (∫ u in (0 : ℝ)..1, F u)| ≤
      Real.sqrt (1 + ε) * (‖p - p'‖ + ‖q - q'‖) := by
    rw [abs_mul, mul_comm]
    exact mul_le_mul hI_bd hL_sub (abs_nonneg _) (Real.sqrt_nonneg _)
  have hterm2 : |‖q' - p'‖ * ((∫ u in (0 : ℝ)..1, F u) - ∫ u in (0 : ℝ)..1, F' u)| ≤
      (2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := by
    rw [← intervalIntegral.integral_sub (hF_cont.intervalIntegrable 0 1)
      (hF'_cont.intervalIntegrable 0 1), abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc ‖q' - p'‖ * |∫ u in (0 : ℝ)..1, (F u - F' u)|
        ≤ ‖q' - p'‖ * (∫ u in (0 : ℝ)..1, |F u - F' u|) :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (norm_nonneg _)
      _ = ∫ u in (0 : ℝ)..1, ‖q' - p'‖ * |F u - F' u| :=
          (intervalIntegral.integral_const_mul _ _).symm
      _ ≤ ∫ _u in (0 : ℝ)..1, (2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) :=
          intervalIntegral.integral_mono_on zero_le_one
            ((continuous_const.mul (hF_cont.sub hF'_cont).abs).intervalIntegrable 0 1)
            intervalIntegrable_const fun u hu => hpt_diff u hu
      _ = (2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := by
          rw [intervalIntegral.integral_const, sub_zero, one_smul]
  rw [hsplit]
  calc |(‖q - p‖ - ‖q' - p'‖) * (∫ u in (0 : ℝ)..1, F u) +
          ‖q' - p'‖ * ((∫ u in (0 : ℝ)..1, F u) - ∫ u in (0 : ℝ)..1, F' u)|
      ≤ |(‖q - p‖ - ‖q' - p'‖) * (∫ u in (0 : ℝ)..1, F u)| +
          |‖q' - p'‖ * ((∫ u in (0 : ℝ)..1, F u) - ∫ u in (0 : ℝ)..1, F' u)| := abs_add_le _ _
    _ ≤ (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (‖p - p'‖ + ‖q - q'‖) := by
        linarith [hterm1, hterm2]

/-- **Discrete-Array to Continuous Disjoint-Patch Transfer for `qPStraightTravelTime3D`:**
Transfers noisy discrete qP arrival times `≤ δ_clock_qP` at `P_minus × Q_plus` (`P_minus i ≠
Q_plus j`, mesh radii `h_minus, h_plus`) to continuous disjoint-patch `Γ_- × Γ_+` discrepancy
`≤ δ_clock_qP + 2 * (√(1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)`! -/
theorem discrete_array_to_disjoint_patch_qPStraightTravelTime3D
    {M_minus M_plus : ℕ}
    {R_Ω η_cap ε M_C L_Q h_minus h_plus δ_clock_qP : ℝ}
    (hR_pos : 0 < R_Ω) (hcap_le : η_cap ≤ R_Ω)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4) (hMC_nn : 0 ≤ M_C) (hLQ_nn : 0 ≤ L_Q)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => C₂ z i j k l))
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ M_C)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ M_C)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ L_Q * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ L_Q * ‖w‖)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hPQ_ne : ∀ (i : Fin M_minus) (j : Fin M_plus), P_minus i ≠ Q_plus j)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hqP_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPStraightTravelTime3D C₁ (P_minus i) (Q_plus j) -
        qPStraightTravelTime3D C₂ (P_minus i) (Q_plus j)| ≤ δ_clock_qP) :
    let L_lip := Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C
    ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPStraightTravelTime3D C₁ p q - qPStraightTravelTime3D C₂ p q| ≤
        δ_clock_qP + 2 * L_lip * (h_minus + h_plus) := by
  intro L_lip p hp q hq
  have hdisj := bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀
  have hpq_ne : p ≠ q := fun heq => Set.disjoint_left.mp hdisj hp (heq ▸ hq)
  obtain ⟨i, hi⟩ := hP_mesh p hp
  obtain ⟨j, hj⟩ := hQ_mesh q hq
  have hlip1 := abs_qPStraightTravelTime3D_sub_le_endpoints hR_pos.le hε_nn hε_le hMC_nn hLQ_nn
    hC₁_cd hQ₁_bd hC₁_bd hQ₁_lip hpq_ne (hPQ_ne i j) (hP_in i) (hQ_in j)
  have hlip2 := abs_qPStraightTravelTime3D_sub_le_endpoints hR_pos.le hε_nn hε_le hMC_nn hLQ_nn
    hC₂_cd hQ₂_bd hC₂_bd hQ₂_lip hpq_ne (hPQ_ne i j) (hP_in i) (hQ_in j)
  have hmid := hqP_disc i j
  have hL_nn : 0 ≤ L_lip := by dsimp only [L_lip]; positivity
  have hmesh : L_lip * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤ L_lip * (h_minus + h_plus) :=
    mul_le_mul_of_nonneg_left (add_le_add hi hj) hL_nn
  set t1 := qPStraightTravelTime3D C₁ p q
  set t1_ij := qPStraightTravelTime3D C₁ (P_minus i) (Q_plus j)
  set t2 := qPStraightTravelTime3D C₂ p q
  set t2_ij := qPStraightTravelTime3D C₂ (P_minus i) (Q_plus j)
  have htri : |t1 - t2| ≤ |t1 - t1_ij| + |t1_ij - t2_ij| + |t2 - t2_ij| := by
    have hdecomp : t1 - t2 = (t1 - t1_ij) + (t1_ij - t2_ij) - (t2 - t2_ij) := by ring
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Disjoint-Patch (`Γ_- × Γ_+`, `Γ_- ∩ Γ_+ = ∅`) Nonlinear `qPStraightTravelTime3D` → Open-Cap
Order-4 Longitudinal X-Ray (`rayTransform4`) Calibration Theorem:**
Whenever `0 < R_0`, `3 * R_0 ≤ R_Ω`, `2 * R_0 + R_Ω * η_dir ≤ η_cap ≤ R_Ω`, and `C₁, C₂` vanish
outside `closedBall 0 R_0` with `|Q_{C_m}(z, θ)| ≤ ε ≤ 1 / 4`, disjoint-patch qP travel-time
discrepancy `|qPStraightTravelTime3D C₁ p q - qPStraightTravelTime3D C₂ p q| ≤ δ_qP` on
`Γ_- × Γ_+` implies
`‖rayTransform4 (realHookeToSymTensor4 C₁) x θ - rayTransform4 (realHookeToSymTensor4 C₂) x θ‖
  ≤ 2 * δ_qP + 2 * R_Ω * ε ^ 2` for every unit `θ` in `‖θ - θ₀‖ < η_dir` and `⟪θ, x⟫ = 0`! -/
theorem disjoint_patch_qPStraightTravelTime3D_to_rayTransform4_cap_3D
    {R_0 R_Ω η_dir η_cap ε δ_qP : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (_hδ_nn : 0 ≤ δ_qP) (_hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    (hC₁_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₁ z i j k l))
    (hC₂_cont : ∀ i j k l : Fin 3, Continuous (fun z => C₂ z i j k l))
    (hsupp₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hpatch_qP : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |qPStraightTravelTime3D C₁ p q - qPStraightTravelTime3D C₂ p q| ≤ δ_qP) :
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 C₁) x θ -
        rayTransform4 (realHookeToSymTensor4 C₂) x θ‖ ≤ 2 * δ_qP + 2 * R_Ω * ε ^ 2 := by
  have hR0_lt : R_0 < R_Ω := by linarith
  have hR_pos : 0 < R_Ω := hR0_pos.trans hR0_lt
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
    set p := x - T • θ
    set q := x + T • θ
    have hqp_eq : q - p = (2 * T) • θ := by dsimp only [p, q]; ext m; simp; ring
    have hqp_norm : ‖q - p‖ = 2 * T := by
      rw [hqp_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), hθ, mul_one]
    have hqp_dir : chordUnitDir3D p q = θ := by
      unfold chordUnitDir3D
      rw [hqp_norm, hqp_eq, smul_smul, inv_mul_cancel₀ (by positivity), one_smul]
    have hchord_pt : ∀ u : ℝ, (1 - u) • p + u • q = x + ((2 * u - 1) * T) • θ := fun u => by
      dsimp only [p, q]; ext m; simp; ring
    have hcal_one : ∀ (C : HookeField3D),
        (∀ i j k l : Fin 3, Continuous (fun z => C z i j k l)) →
        (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C z i j k l = 0) →
        (∀ (z v : R3), ‖v‖ = 1 → |longitudinalQuarticPt3D (C z) v| ≤ ε) →
        |qPStraightTravelTime3D C p q - 2 * T -
          (1 / 2 : ℝ) * ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ| ≤
          (R_Ω / 2) * ε ^ 2 := fun C hCc hCs hQb => by
      have hQs_cont : Continuous (fun s : ℝ => longitudinalQuarticPt3D (C (x + s • θ)) θ) :=
        continuous_finsetSum3D Finset.univ fun i _ =>
          continuous_finsetSum3D Finset.univ fun j _ =>
            continuous_finsetSum3D Finset.univ fun k _ =>
              continuous_finsetSum3D Finset.univ fun l _ =>
                (((((hCc i j k l).comp (continuous_const.add
                  (continuous_id.smul continuous_const))).mul continuous_const).mul
                  continuous_const).mul continuous_const).mul continuous_const
      have hI_trunc : (∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ) =
          ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ := by
        rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T),
          ← integral_Icc_eq_integral_Ioc]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T)
          fun s hs => ?_).symm
        have hgt : T < |s| := by
          simp only [Set.mem_Icc, not_and_or, not_le] at hs
          rcases hs with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hnorm : R_0 < ‖x + s • θ‖ := by
          have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
            simpa using norm_add_le (x + s • θ) (-x)
          rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
          linarith
        unfold longitudinalQuarticPt3D
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
          Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => by
            rw [hCs _ hnorm i j k l]; ring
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
        (Real.continuous_sqrt.comp (continuous_const.add (hQs_cont.comp haff))).intervalIntegrable
          0 1
      have hi_lin : IntervalIntegrable
          (fun u : ℝ => 1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)
          volume 0 1 :=
        (continuous_const.add ((hQs_cont.comp haff).div_const 2)).intervalIntegrable 0 1
      have hdiff_eq : qPStraightTravelTime3D C p q - 2 * T -
            (1 / 2 : ℝ) * ∫ s : ℝ, longitudinalQuarticPt3D (C (x + s • θ)) θ =
          (2 * T) * ∫ u in (0 : ℝ)..1,
            (Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) -
              (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)) := by
        rw [htau_eq, hI_trunc]
        have hlin_eq : 2 * T +
              (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ =
            (2 * T) * ∫ u in (0 : ℝ)..1,
              (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2) := hsub_u.symm
        have hsub_assoc : (2 * T) * (∫ u in (0 : ℝ)..1,
              Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ)) -
            2 * T - (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ =
            (2 * T) * (∫ u in (0 : ℝ)..1,
              Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ)) -
            (2 * T + (1 / 2 : ℝ) * ∫ s in (-T)..T, longitudinalQuarticPt3D (C (x + s • θ)) θ) := by
          ring
        rw [hsub_assoc, hlin_eq, ← mul_sub, ← intervalIntegral.integral_sub hi_rt hi_lin]
      rw [hdiff_eq, abs_mul, abs_of_pos (by positivity)]
      calc (2 * T) * |∫ u in (0 : ℝ)..1,
              (Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) -
                (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2))|
          ≤ (2 * T) * ∫ u in (0 : ℝ)..1,
              |Real.sqrt (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ) -
                (1 + longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ / 2)| :=
            mul_le_mul_of_nonneg_left
              (intervalIntegral.abs_integral_le_integral_abs zero_le_one) (by positivity)
        _ ≤ (2 * T) * ∫ _u in (0 : ℝ)..1, (ε ^ 2 / 4) := by
            refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one ?_
              intervalIntegrable_const fun u _ => ?_) (by positivity)
            · exact ((Real.continuous_sqrt.comp (continuous_const.add (hQs_cont.comp haff))).sub
                (continuous_const.add ((hQs_cont.comp haff).div_const 2))).abs.intervalIntegrable
                  0 1
            · set qu := longitudinalQuarticPt3D (C (x + ((2 * u - 1) * T) • θ)) θ
              have hqu : |qu| ≤ ε := hQb _ θ hθ
              have h1 := abs_sqrt_one_add_sub_linear (hqu.trans (by linarith : ε ≤ 1 / 2))
              have h2 : qu ^ 2 ≤ ε ^ 2 := by
                rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg qu) hqu 2
              linarith
        _ = (T / 2) * ε ^ 2 := by rw [intervalIntegral.integral_const, sub_zero, one_smul]; ring
        _ ≤ (R_Ω / 2) * ε ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith [hT_le]) (sq_nonneg ε)
    have hc1 := hcal_one C₁ hC₁_cont hsupp₁ hQ₁_bd
    have hc2 := hcal_one C₂ hC₂_cont hsupp₂ hQ₂_bd
    have hpd := hpatch_qP p hp_cap q hq_cap
    rw [hray_real C₁, hray_real C₂, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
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
    have : 0 ≤ 2 * δ_qP + 2 * R_Ω * ε ^ 2 := by
      have : 0 ≤ δ_qP := _hδ_nn
      positivity
    exact this

/-! ## Section 2: Coordinate-Free Ungauged `Sym⁴ / d^s(Sym³)` × `Sym² / d^s(T¹)` 21-Moduli Quotient
    Recovery, Exact Gauge Equivalence & Finite Discrete Sensor-Array (`Fin M_- × Fin M_+`)
    Squared-Logarithmic Stability -/

/-- When the magnetic / drift 1-form vanishes (`A = 0`), `randersBoundaryDist3D Ω g 0 p q` reduces
identically to the Riemannian boundary distance `riemDist Ω g p q`. -/
lemma randersBoundaryDist3D_zero_eq_riemDist (Ω : Set R3) (g : AnisoMatR 3) (p q : R3) :
    randersBoundaryDist3D Ω g 0 p q = riemDist Ω g p q := by
  have hact : ∀ γ : ℝ → R3, randersCurveAction3D g 0 γ 0 1 = riemCurveLen g γ 0 1 := fun γ => by
    unfold randersCurveAction3D riemCurveLen randersSpeed3D
    simp
  unfold randersBoundaryDist3D riemDist
  congr 1
  ext L
  simp only [Set.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, (hact γ).symm⟩
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨γ, hγ, (hact γ).symm⟩

/-- **One-Way Discrete-Array to Continuous Disjoint-Patch Transfer for `riemDist`:**
Given any finite source array `P_minus : Fin M_minus → R3` (`⊂ closedBall 0 R_Ω`) covering `Γ_-` at
mesh radius `h_minus` and finite receiver array `Q_plus : Fin M_plus → R3` (`⊂ closedBall 0 R_Ω`)
covering `Γ_+` at mesh radius `h_plus`, one-way discrete Riemannian travel-time discrepancy
`≤ δ_clock_K` at `(P_minus i, Q_plus j)` transfers to every continuous pair `(p, q) ∈ Γ_- × Γ_+`
with discrepancy `≤ δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)`! -/
theorem discrete_array_to_disjoint_patch_riemDist_3D
    {M_minus M_plus : ℕ} {R_Ω η_cap ε h_minus h_plus δ_clock_K : ℝ}
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    {θ₀ : R3}
    {K₁ K₂ : AnisoMatR 3}
    (hK₁_cont : ∀ i j : Fin 3, Continuous (fun z => K₁ z i j))
    (hK₂_cont : ∀ i j : Fin 3, Continuous (fun z => K₂ z i j))
    (hK₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((K₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hK₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((K₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω)
    (hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hK_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) (P_minus i) (Q_plus j)| ≤ δ_clock_K) :
    let Ω := Metric.closedBall (0 : R3) R_Ω
    ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap,
      |riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) p q -
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) p q| ≤
        δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus) := by
  intro Ω p hp q hq
  have hΩ_conv : Convex ℝ Ω := convex_closedBall (0 : R3) R_Ω
  have hpΩ : p ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hp.1
  have hqΩ : q ∈ Ω := by rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq hq.1
  have h0_cont : ∀ k : Fin 3, Continuous (fun z : R3 => (0 : R3 → R3) z k) :=
    fun _ => continuous_const
  have h0_bd : ∀ z : R3, ‖(0 : R3 → R3) z‖ ≤ ε := fun _ => by simpa using hε_nn
  obtain ⟨i, hi⟩ := hP_mesh p hp
  obtain ⟨j, hj⟩ := hQ_mesh q hq
  have hlip1 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
    hK₁_cont h0_cont hK₁_op h0_bd hpΩ (hP_in i) hqΩ (hQ_in j)
  have hlip2 := abs_randersBoundaryDist3D_sub_le_endpoints hΩ_conv hε_nn hε_le
    hK₂_cont h0_cont hK₂_op h0_bd hpΩ (hP_in i) hqΩ (hQ_in j)
  simp only [randersBoundaryDist3D_zero_eq_riemDist] at hlip1 hlip2
  have hmid := hK_disc i j
  have hL_nn : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
  have hmesh : (Real.sqrt (1 + ε) + ε) * (‖p - P_minus i‖ + ‖q - Q_plus j‖) ≤
      (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus) :=
    mul_le_mul_of_nonneg_left (add_le_add hi hj) hL_nn
  set d1 := riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) p q
  set d1_ij := riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₁ z) (P_minus i) (Q_plus j)
  set d2 := riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) p q
  set d2_ij := riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + K₂ z) (P_minus i) (Q_plus j)
  have htri : |d1 - d2| ≤ |d1 - d1_ij| + |d1_ij - d2_ij| + |d2 - d2_ij| := by
    have hdecomp : d1 - d2 = (d1 - d1_ij) + (d1_ij - d2_ij) - (d2 - d2_ij) := by ring
    rw [hdecomp]
    exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

/-- **Headline Finite Discrete Seismic Sensor-Array (`Fin M_- × Fin M_+`) 21-Moduli 3D Triclinic
Hooke Disjoint-Patch Squared-Logarithmic `L²(ℝ³)` Stability Theorem (`κ ≠ 1`):**
Given any finite source array `P_minus : Fin M_minus → R3` on `Γ_- = bdryCap3D R_Ω (-θ₀) η_cap`
(mesh radius `h_minus`) and finite receiver array `Q_plus : Fin M_plus → R3` on
`Γ_+ = bdryCap3D R_Ω θ₀ η_cap` (mesh radius `h_plus`, `Γ_- ∩ Γ_+ = ∅`), discrete noisy arrival-time
measurements of `qPStraightTravelTime3D C_m` (`≤ δ_clock_qP`) and `riemDist Ω (I + K(C_m))`
(`≤ δ_clock_K`) at the `M_minus × M_plus` finite transceiver pairs simultaneously bound **all 81
(`21` independent) 3D triclinic Hooke stiffness moduli in `L²(ℝ³)`** at the squared-logarithmic rate
`O(1 / (log(1 / η_4_disc))² + 1 / (log(1 / η_0_disc))²)`! -/
theorem discrete_sensor_array_21moduli_hooke_disjoint_patch_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε M_C L_Q L_h M_S0 M_S1 M_SV0 M_SV1 κ
      h_minus h_plus δ_clock_qP δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqP_nn : 0 ≤ δ_clock_qP) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMC_nn : 0 ≤ M_C) (hLQ_nn : 0 ≤ L_Q) (hLh_nn : 0 ≤ L_h)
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
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ M_C)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ M_C)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ L_Q * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ L_Q * ‖w‖)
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
      |qPStraightTravelTime3D C₁ (P_minus i) (Q_plus j) -
        qPStraightTravelTime3D C₂ (P_minus i) (Q_plus j)| ≤ δ_clock_qP)
    (hK_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (P_minus i) (Q_plus j)| ≤ δ_clock_K)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2) < 1)
    (hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let L_lip_qP := Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C
    let δ_qP := δ_clock_qP + 2 * L_lip_qP * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qP + 2 * R_Ω * ε ^ 2
    let δ_K := δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_disc := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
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
      73 * (C_stab4 / (Real.log (1 / η_4_disc)) ^ 2) +
      157464 * R_0 ^ 8 * (2 + (6 * κ ^ 2) / (1 - κ) ^ 2) *
        (C_SV / (Real.log (1 / η_0_disc)) ^ 2) := by
  intro L L_lip_qP δ_qP δ_ray4 δ_K α4 θ_α4 η_4_disc A_4 C_stab4 α2 θ_α2 η_0_disc A_base C_SV
  have hR_pos : 0 < R_Ω := by linarith
  have hdisj_cap := bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  have hPQ_ne : ∀ (i : Fin M_minus) (j : Fin M_plus), P_minus i ≠ Q_plus j :=
    fun i j heq => Set.disjoint_left.mp hdisj_cap (hP_cap i) (heq ▸ hQ_cap j)
  have hpatch_qP := discrete_array_to_disjoint_patch_qPStraightTravelTime3D
    hR_pos hcap_le hε_nn hε_le hMC_nn hLQ_nn hθ₀
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    hQ₁_bd hQ₂_bd hC₁_bd hC₂_bd hQ₁_lip hQ₂_lip
    hP_in hQ_in hPQ_ne hP_mesh hQ_mesh hqP_disc
  have hδqP_cont_nn : 0 ≤ δ_qP := by
    have hL_nn : 0 ≤ L_lip_qP := by dsimp only [L_lip_qP]; positivity
    dsimp only [δ_qP]; positivity
  obtain ⟨_, hcap_I4⟩ := disjoint_patch_qPStraightTravelTime3D_to_rayTransform4_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδqP_cont_nn hε_nn hε_le hθ₀
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    hsupp₁ hsupp₂ hQ₁_bd hQ₂_bd hpatch_qP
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
  have hδ4_nn : 0 ≤ δ_ray4 := by dsimp only [δ_ray4]; positivity
  have hδK_cont_nn : 0 ≤ δ_K := by
    have h1 : 0 ≤ Real.sqrt (1 + ε) + ε := add_nonneg (Real.sqrt_nonneg _) hε_nn
    dsimp only [δ_K]; positivity
  exact end_to_end_21moduli_hooke_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
    hδ4_nn hδK_cont_nn hε_nn hε_le hLh_nn hMw_le
    hMS0_nn hMS1_nn hMSV0_nn hMSV1_nn hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hsupp₁ hsupp₂ hdiv_S₁ hdiv_S₂ hgauge_K₁ hgauge_K₂
    hS₁_bd hS₂_bd hS₁_d hS₂_d hK₁_op hK₂_op hQK₁_lip hQK₂_lip
    hSV₁_bd hSV₂_bd hSV₁_d1 hSV₂_d1 hcap_I4 hpatch_K hη4_pos hη4_lt1 hη0_pos hη0_lt1

/-- **Exact Order-4 X-Ray Projection Identity (`I₄(C) = I₄(S_sol)` for Any Ungauged Hooke Field):**
Whenever `symHooke4Pt3D (C z) = S_sol z + symGrad3To4_3D T z` with `S_sol` continuous and `T` `C¹`
both supported in `closedBall 0 R_0` (`0 < R_0`), both the 6-parameter skew-Hooke complement
`W(C)` AND the Order-4 potential `symGrad3To4_3D T` lie in `ker I₄`, so
`rayTransform4 (realHookeToSymTensor4 C) x θ = rayTransform4 (realHookeToSymTensor4 S_sol) x θ`
for every `(x, θ)` with `‖θ‖ = 1`! -/
theorem rayTransform4_hooke_eq_solenoidal_projection_3D {R_0 : ℝ} (hR0_pos : 0 < R_0)
    {C S_sol : HookeField3D} {T : SymTensor3Field3D}
    (hS_cont : ∀ i j k l : Fin 3, Continuous (fun z => S_sol z i j k l))
    (hT_cd : ∀ i j k : Fin 3, ContDiff ℝ (1 : ℕ∞) (fun z => T z i j k))
    (hS_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, S_sol z i j k l = 0)
    (hT_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k : Fin 3, T z i j k = 0)
    (hdecomp_S : ∀ (z : R3) (i j k l : Fin 3),
      symHooke4Pt3D (C z) i j k l = S_sol z i j k l + symGrad3To4_3D T z i j k l)
    (x θ : R3) (hθ : ‖θ‖ = 1) :
    rayTransform4 (realHookeToSymTensor4 C) x θ =
      rayTransform4 (realHookeToSymTensor4 S_sol) x θ := by
  rw [(rayTransform4_skewHooke4_eq_zero C x θ).2]
  have hline_int : ∀ (F : HookeField3D),
      (∀ i j k l : Fin 3, Continuous (fun z => F z i j k l)) →
      (∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, F z i j k l = 0) →
      Integrable
        (fun s : ℝ => quarticFormC3D (realHookeToSymTensor4 F (x + s • θ)) θ θ θ θ) volume :=
    fun F hFc hFs => by
      have hpt_c : Continuous (fun s : ℝ => x + s • θ) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hc : Continuous
          (fun s : ℝ => quarticFormC3D (realHookeToSymTensor4 F (x + s • θ)) θ θ θ θ) :=
        continuous_finsetSumC3D Finset.univ fun r₁ _ =>
          continuous_finsetSumC3D Finset.univ fun r₂ _ =>
            continuous_finsetSumC3D Finset.univ fun r₃ _ =>
              continuous_finsetSumC3D Finset.univ fun r₄ _ =>
                (((((Complex.continuous_ofReal.comp ((hFc r₁ r₂ r₃ r₄).comp hpt_c)).mul
                  continuous_const).mul continuous_const).mul continuous_const).mul
                  continuous_const)
      let B : ℝ := ‖x‖ + R_0 + 1
      have hB_pos : 0 < B := by dsimp only [B]; positivity
      have hcs : HasCompactSupport
          (fun s : ℝ => quarticFormC3D (realHookeToSymTensor4 F (x + s • θ)) θ θ θ θ) :=
        HasCompactSupport.of_support_subset_isCompact isCompact_Icc (K := Set.Icc (-B) B)
          fun s hs => by
            rw [Set.mem_Icc]; by_contra hout
            have hgt_s : B < |s| := by
              simp only [not_and_or, not_le] at hout
              rcases hout with h1 | h2
              · have hs_neg : s < 0 := by linarith
                rw [abs_of_neg hs_neg]; linarith
              · have hs_pos : 0 < s := by linarith
                rw [abs_of_pos hs_pos]; linarith
            have hnorm : R_0 < ‖x + s • θ‖ := by
              have h1 : ‖s • θ‖ ≤ ‖x + s • θ‖ + ‖x‖ := by
                simpa using norm_add_le (x + s • θ) (-x)
              rw [norm_smul, Real.norm_eq_abs, hθ, mul_one] at h1
              dsimp only [B] at hgt_s; linarith
            exact hs (by
              unfold quarticFormC3D realHookeToSymTensor4
              refine Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₂ _ =>
                Finset.sum_eq_zero fun r₃ _ => Finset.sum_eq_zero fun r₄ _ => by
                  rw [hFs _ hnorm r₁ r₂ r₃ r₄]; simp)
      exact hc.integrable_of_hasCompactSupport hcs
  have hSG_cont : ∀ i j k l : Fin 3, Continuous (fun z => symGrad3To4_3D T z i j k l) :=
    fun i j k l => by
      unfold symGrad3To4_3D
      have hd : ∀ m a b c : Fin 3, Continuous (dR3 m (fun y => T y a b c)) := fun m a b c =>
        (contDiff_nat_dR3 (m := 0) m
          ((hT_cd a b c) : ContDiff ℝ ((0 + 1 : ℕ) : ℕ∞) _)).continuous
      exact ((((hd i j k l).add (hd j i k l)).add (hd k i j l)).add (hd l i j k)).div_const 4
  have hSG_supp : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, symGrad3To4_3D T z i j k l = 0 :=
    fun z hz i j k l => by
      unfold symGrad3To4_3D
      rw [dR3_eq_zero_of_outside (fun y hy => hT_supp y hy j k l) i hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i k l) j hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i j l) k hz,
        dR3_eq_zero_of_outside (fun y hy => hT_supp y hy i j k) l hz]
      norm_num
  have hi_S := hline_int S_sol hS_cont hS_supp
  have hi_T := hline_int (symGrad3To4_3D T) hSG_cont hSG_supp
  have hpt : (fun s : ℝ =>
      quarticFormC3D (realHookeToSymTensor4 (fun z => symHooke4Pt3D (C z)) (x + s • θ))
        θ θ θ θ) =
      fun s =>
        quarticFormC3D (realHookeToSymTensor4 S_sol (x + s • θ)) θ θ θ θ +
        quarticFormC3D (realHookeToSymTensor4 (symGrad3To4_3D T) (x + s • θ)) θ θ θ θ :=
    funext fun s => by
      unfold quarticFormC3D realHookeToSymTensor4
      simp_rw [hdecomp_S (x + s • θ), Complex.ofReal_add, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hsplit : rayTransform4 (realHookeToSymTensor4 (fun z => symHooke4Pt3D (C z))) x θ =
      rayTransform4 (realHookeToSymTensor4 S_sol) x θ +
        rayTransform4 (realHookeToSymTensor4 (symGrad3To4_3D T)) x θ := by
    unfold rayTransform4
    have hi_add : Integrable (fun s : ℝ =>
        quarticFormC3D (realHookeToSymTensor4 S_sol (x + s • θ)) θ θ θ θ) volume := hi_S
    rw [hpt, integral_add hi_add hi_T]
  rw [hsplit, rayTransform4_symGrad3To4_eq_zero_3D hR0_pos hT_cd hT_supp x θ hθ, add_zero]

/-- **Coordinate-Free Ungauged 21-Moduli Hooke Finite Discrete-Array Quotient Squared-Logarithmic
Stability & Minimum-`L²`-Norm Theorem (`κ ≠ 1`, Zero Gauge Assumption on `C₁, C₂`):**
For **arbitrary ungauged** `C⁵` Hooke stiffness fields `C₁, C₂ : HookeField3D` admitting
Sharafutdinov–harmonic decompositions `S⁴(C_m) = S_{sol,m} + d^s T_m` (`IsDivFreeSym4_3D S_{sol,m}`)
and `K(C_m) = K_{harm,m} + symGrad3D v_m` (`IsKappaHarmonicGauge3D κ K_{harm,m}`, `κ ≠ 1`), noisy
finite-array qP and Christoffel-trace travel times at `P_minus × Q_plus ⊂ Γ_- × Γ_+` simultaneously:
1. Bound the minimum-`L²`-norm Order-4 solenoidal difference `‖S_{sol,1} - S_{sol,2}‖²_{L²}` (with
   exact Pythagorean minimum-norm `‖S_{sol,1} - S_{sol,2}‖²_{L²} ≤ ‖S⁴(C₁ - C₂)‖²_{L²}`), AND
2. Bound the **entire 5-level `H⁴(ℝ³)` Sobolev jet** of `K_{harm,1} - K_{harm,2}` at the
   squared-log rate `O(1 / (log(1 / η))²)`! -/
theorem ungauged_21moduli_hooke_discrete_array_quotient_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε M_C L_Q L_h M_S0 M_S1 M_SV0 M_SV1 κ
      h_minus h_plus δ_clock_qP δ_clock_K : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqP_nn : 0 ≤ δ_clock_qP) (hδK_nn : 0 ≤ δ_clock_K)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMC_nn : 0 ≤ M_C) (hLQ_nn : 0 ≤ L_Q) (hLh_nn : 0 ≤ L_h)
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
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ M_C)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ M_C)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ L_Q * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ L_Q * ‖w‖)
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
      |qPStraightTravelTime3D C₁ (P_minus i) (Q_plus j) -
        qPStraightTravelTime3D C₂ (P_minus i) (Q_plus j)| ≤ δ_clock_qP)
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
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2) < 1)
    (hηK_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2))
    (hηK_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * L_h + 1) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let L_lip_qP := Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C
    let δ_qP := δ_clock_qP + 2 * L_lip_qP * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qP + 2 * R_Ω * ε ^ 2
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_disc := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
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
      C_stab4 / (Real.log (1 / η_4_disc)) ^ 2) ∧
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
  intro L L_lip_qP δ_qP δ_ray4 α4 θ_α4 η_4_disc A_4 C_stab4 α2 θ_α2 δ_K η_K_disc A_SV C_SV K_κ
  have hR_pos : 0 < R_Ω := by linarith
  have hdisj_cap := bdryCap3D_disjoint_antipodal hR_pos hcap_le hθ₀
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  have hPQ_ne : ∀ (i : Fin M_minus) (j : Fin M_plus), P_minus i ≠ Q_plus j :=
    fun i j heq => Set.disjoint_left.mp hdisj_cap (hP_cap i) (heq ▸ hQ_cap j)
  -- Channel 1: Order-4 qP array → I₄(C₁ - C₂) = I₄(S_sol₁ - S_sol₂) → L² log stability + Pythagoras
  have hpatch_qP := discrete_array_to_disjoint_patch_qPStraightTravelTime3D
    hR_pos hcap_le hε_nn hε_le hMC_nn hLQ_nn hθ₀
    (fun i j k l => (hC₁_cd i j k l).of_le (by norm_num))
    (fun i j k l => (hC₂_cd i j k l).of_le (by norm_num))
    hQ₁_bd hQ₂_bd hC₁_bd hC₂_bd hQ₁_lip hQ₂_lip
    hP_in hQ_in hPQ_ne hP_mesh hQ_mesh hqP_disc
  have hδqP_nn' : 0 ≤ δ_qP := by
    have hL_nn : 0 ≤ L_lip_qP := by dsimp only [L_lip_qP]; positivity
    dsimp only [δ_qP]; positivity
  obtain ⟨_, hcap_I4⟩ := disjoint_patch_qPStraightTravelTime3D_to_rayTransform4_cap_3D
    hR0_pos hR0_core hcap_ap hcap_le hδqP_nn' hε_nn hε_le hθ₀
    (fun i j k l => (hC₁_cd i j k l).continuous)
    (fun i j k l => (hC₂_cd i j k l).continuous)
    hsupp₁ hsupp₂ hQ₁_bd hQ₂_bd hpatch_qP
  have hcap_S : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      ‖rayTransform4 (realHookeToSymTensor4 S_sol₁) x θ -
        rayTransform4 (realHookeToSymTensor4 S_sol₂) x θ‖ ≤ δ_ray4 := fun θ x hθ hdir hx => by
    rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₁_cd i j k l).continuous) hT₁_cd hsupp_S₁ hsupp_T₁ hdecomp_S₁ x θ hθ,
      ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₂_cd i j k l).continuous) hT₂_cd hsupp_S₂ hsupp_T₂ hdecomp_S₂ x θ hθ]
    exact hcap_I4 θ x hθ hdir hx
  have hδ4_nn : 0 ≤ δ_ray4 := by dsimp only [δ_ray4]; positivity
  have hS_L2 := solenoidal_sym4_open_cap_rayTransform4_log_stability_3D
    hR0_pos hη_dir_pos hMS0_nn hMS1_nn hδ4_nn hθ₀
    hS₁_sym hS₂_sym hS₁_cd hS₂_cd hdiv_S₁ hdiv_S₂ hsupp_S₁ hsupp_S₂
    hS₁_bd hS₂_bd hS₁_d hS₂_d hcap_S hη4_pos hη4_lt1
  -- Minimum-L²-norm Pythagoras on S_d = (S_sol₁ - S_sol₂) + symGrad3To4_3D (T₁ - T₂):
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

/-- **Exact Coordinate-Free Ungauged 21-Moduli Hooke Open-Cap Potential Gauge Equivalence
(`S⁴(C₁ - C₂) = symGrad3To4_3D (T₁ - T₂)` & `K(C₁ - C₂) = symGrad3D (v₁ - v₂)` Everywhere):**
With **zero gauge assumption on `C₁, C₂`**, matching open-cap longitudinal X-ray data
`I₄(C₁) = I₄(C₂)` and Christoffel-trace X-ray data `I₂(K(C₁)) = I₂(K(C₂))` on `‖θ - θ₀‖ < η_dir`
force `S_{sol,1} = S_{sol,2}` and `K_{harm,1} = K_{harm,2}` identically everywhere on `ℝ³`, so the
two 21-component Hooke fields differ exclusively by exact Sharafutdinov potentials! -/
theorem ungauged_21moduli_hooke_open_cap_exact_gauge_equivalence_3D
    {R_0 η_dir κ : ℝ} (hR0_pos : 0 < R_0) (hη_dir_pos : 0 < η_dir) (hκ : κ ≠ 1)
    {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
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
    (hcap_I4_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform4 (realHookeToSymTensor4 C₁) x θ =
        rayTransform4 (realHookeToSymTensor4 C₂) x θ)
    (hcap_I2_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₁ z))) x θ =
        rayTransform2 (realAnisoToSymTensor2 (fun z => christoffelTracePt3D (C₂ z))) x θ) :
    (∀ (z : R3) (i j k l : Fin 3),
      S_sol₁ z i j k l = S_sol₂ z i j k l ∧
      symHooke4Pt3D (C₁ z) i j k l - symHooke4Pt3D (C₂ z) i j k l =
        symGrad3To4_3D (fun y a b c => T₁ y a b c - T₂ y a b c) z i j k l) ∧
    (∀ (z : R3) (i j : Fin 3),
      K_harm₁ z i j = K_harm₂ z i j ∧
      christoffelTracePt3D (C₁ z) i j - christoffelTracePt3D (C₂ z) i j =
        symGrad3D (fun y => v₁ y - v₂ y) z i j) := by
  have hcap_S_eq : ∀ (θ x : R3), ‖θ‖ = 1 → ‖θ - θ₀‖ < η_dir → ⟪θ, x⟫ = 0 →
      rayTransform4 (realHookeToSymTensor4 S_sol₁) x θ =
        rayTransform4 (realHookeToSymTensor4 S_sol₂) x θ := fun θ x hθ hdir hx => by
    rw [← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₁_cd i j k l).continuous) hT₁_cd hsupp_S₁ hsupp_T₁ hdecomp_S₁ x θ hθ,
      ← rayTransform4_hooke_eq_solenoidal_projection_3D hR0_pos
        (fun i j k l => (hS₂_cd i j k l).continuous) hT₂_cd hsupp_S₂ hsupp_T₂ hdecomp_S₂ x θ hθ]
    exact hcap_I4_eq θ x hθ hdir hx
  have hS_eq := solenoidal_sym4_open_cap_rayTransform4_exact_uniqueness_3D
    hR0_pos hη_dir_pos hθ₀ hS₁_sym hS₂_sym hS₁_cd hS₂_cd hdiv_S₁ hdiv_S₂
    hsupp_S₁ hsupp_S₂ hcap_S_eq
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
  obtain ⟨hK_equiv, _⟩ := ungauged_randers_disjoint_patch_exact_gauge_equivalence_3D
    (A₁ := 0) (A₂ := 0) (A₁_coul := 0) (A₂_coul := 0)
    (φ₁ := fun _ => 0) (φ₂ := fun _ => 0)
    hR0_pos hη_dir_pos hκ hθ₀
    hK₁_cd hK₂_cd hK₁_symm hK₂_symm hK₁_supp hK₂_supp
    h0_cd2 h0_cd2 h0_supp h0_supp
    hKh₁_cd hKh₂_cd hsupp_Kh₁ hsupp_Kh₂
    h0_cd2 h0_cd2 h0_supp h0_supp
    hv₁_cd hv₂_cd contDiff_const contDiff_const
    hdecomp_K₁ hdecomp_K₂ h0_decomp h0_decomp
    ⟨hgauge_Kh₁, h0_div⟩ ⟨hgauge_Kh₂, h0_div⟩
    hcap_I2_eq (fun _ _ _ _ _ => rfl)
  refine ⟨fun z i j k l => ⟨hS_eq z i j k l, ?_⟩, hK_equiv⟩
  rw [hdecomp_S₁ z i j k l, hdecomp_S₂ z i j k l, hS_eq z i j k l]
  unfold symGrad3To4_3D
  rw [dR3_sub_apply ((hT₁_cd j k l).differentiable one_ne_zero)
      ((hT₂_cd j k l).differentiable one_ne_zero) i z,
    dR3_sub_apply ((hT₁_cd i k l).differentiable one_ne_zero)
      ((hT₂_cd i k l).differentiable one_ne_zero) j z,
    dR3_sub_apply ((hT₁_cd i j l).differentiable one_ne_zero)
      ((hT₂_cd i j l).differentiable one_ne_zero) k z,
    dR3_sub_apply ((hT₁_cd i j k).differentiable one_ne_zero)
      ((hT₂_cd i j k).differentiable one_ne_zero) l z]
  ring

/-! ## Section 3: Unified 30-Parameter (`21` Triclinic Hooke Elastic + `6` Riemannian/Gravitational
    + `3` Magnetic/Frame-Dragging) Discrete-Array Grand Closure & 5-Fold Obstruction Suite -/

/-- **Unified 30-Parameter (`21` Hooke Elastic + `6` Metric/Gravitational + `3` Magnetic/Spacetime
Drift) Finite Discrete Sensor-Array Disjoint-Patch Squared-Logarithmic Stability Theorem:**
Across a **single finite disjoint-patch transceiver array** `P_minus : Fin M_minus → R3` (`⊂ Γ_-`)
and `Q_plus : Fin M_plus → R3` (`⊂ Γ_+`, `Γ_- ∩ Γ_+ = ∅`), discrete travel-time measurements
simultaneously bound:
1. **All 81 (`21` independent) 3D triclinic Hooke elastic stiffness components** `C₁ - C₂` in
   `L²(ℝ³)`,
2. **The full 5-level `H⁴(ℝ³)` Sobolev jet** (`L²` through `∇⁴`) of all `6` symmetric background
   metric / gravitational potentials `h₁_harm - h₂_harm`, AND
3. **The full `H¹(ℝ³)` Sobolev jet** (`L²` + `∇`) of all `3` magnetic / frame-dragging vector
   potentials `A₁_coul - A₂_coul` — **30 independent 3D field components** in total! -/
theorem unified_30param_hooke_randers_discrete_array_disjoint_patch_log_stability_3D
    {M_minus M_plus : ℕ}
    {R_0 R_Ω η_dir η_cap ε M_C L_Q L_h L_grad L_A
      M_S0 M_S1 M_SVK0 M_SVK1 M_SV0 M_SV1 M_F0 M_F1 κ
      h_minus h_plus δ_clock_qP δ_clock_K δ_clock_rand : ℝ}
    (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω) (hη_dir_pos : 0 < η_dir)
    (hcap_ap : 2 * R_0 + R_Ω * η_dir ≤ η_cap) (hcap_le : η_cap ≤ R_Ω)
    (hhm_nn : 0 ≤ h_minus) (hhp_nn : 0 ≤ h_plus)
    (hδqP_nn : 0 ≤ δ_clock_qP) (hδK_nn : 0 ≤ δ_clock_K) (hδR_nn : 0 ≤ δ_clock_rand)
    (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1 / 4)
    (hMC_nn : 0 ≤ M_C) (hLQ_nn : 0 ≤ L_Q) (hLh_nn : 0 ≤ L_h)
    (hLg_nn : 0 ≤ L_grad) (hLA_nn : 0 ≤ L_A)
    (hMwK_le : (R_Ω * L_h) * ε ≤ 1 / 2)
    (hMwR_le : (R_Ω * (L_grad + 2 * L_A) + 1) * ε ≤ 1 / 2)
    (hMS0_nn : 0 ≤ M_S0) (hMS1_nn : 0 ≤ M_S1)
    (hMSVK0_nn : 0 ≤ M_SVK0) (hMSVK1_nn : 0 ≤ M_SVK1)
    (hMSV0_nn : 0 ≤ M_SV0) (hMSV1_nn : 0 ≤ M_SV1)
    (hMF0_nn : 0 ≤ M_F0) (hMF1_nn : 0 ≤ M_F1)
    (hκ : κ ≠ 1) {θ₀ : R3} (hθ₀ : ‖θ₀‖ = 1)
    {C₁ C₂ : HookeField3D}
    {h₁ h₂ h₁_harm h₂_harm : AnisoMatR 3}
    {A₁ A₂ A₁_coul A₂_coul v₁ v₂ : R3 → R3} {φ₁ φ₂ : R3 → ℝ}
    (hH₁ : ∀ z : R3, IsHookeTensorPt3D (C₁ z))
    (hH₂ : ∀ z : R3, IsHookeTensorPt3D (C₂ z))
    (hC₁_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₁ z i j k l))
    (hC₂_cd : ∀ i j k l : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => C₂ z i j k l))
    (hsupp_C₁ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₁ z i j k l = 0)
    (hsupp_C₂ : ∀ (z : R3), R_0 < ‖z‖ → ∀ i j k l : Fin 3, C₂ z i j k l = 0)
    (hdiv_S₁ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₁ z)))
    (hdiv_S₂ : IsDivFreeSym4_3D (fun z => symHooke4Pt3D (C₂ z)))
    (hgauge_K₁ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₁ z)))
    (hgauge_K₂ : IsKappaHarmonicGauge3D κ (fun z => christoffelTracePt3D (C₂ z)))
    (hQ₁_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₁ z) θ| ≤ ε)
    (hQ₂_bd : ∀ (z θ : R3), ‖θ‖ = 1 → |longitudinalQuarticPt3D (C₂ z) θ| ≤ ε)
    (hC₁_bd : ∀ (z : R3) (i j k l : Fin 3), |C₁ z i j k l| ≤ M_C)
    (hC₂_bd : ∀ (z : R3) (i j k l : Fin 3), |C₂ z i j k l| ≤ M_C)
    (hQ₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₁ y) θ) z w| ≤ L_Q * ‖w‖)
    (hQ₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => longitudinalQuarticPt3D (C₂ y) θ) z w| ≤ L_Q * ‖w‖)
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
    (hSVK₁_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₁ y)) z i j| ≤ M_SVK0)
    (hSVK₂_bd : ∀ (z : R3) (i j : Fin 3),
      |saintVenantSol3D (fun y => christoffelTracePt3D (C₂ y)) z i j| ≤ M_SVK0)
    (hSVK₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₁ u)) y i j) z| ≤ M_SVK1)
    (hSVK₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D (fun u => christoffelTracePt3D (C₂ u)) y i j) z| ≤ M_SVK1)
    (hh₁_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁ z i j))
    (hh₂_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂ z i j))
    (hh₁_symm : ∀ z : R3, (h₁ z).IsSymm) (hh₂_symm : ∀ z : R3, (h₂ z).IsSymm)
    (hsupp_h₁ : ∀ z : R3, R_0 < ‖z‖ → h₁ z = 0)
    (hsupp_h₂ : ∀ z : R3, R_0 < ‖z‖ → h₂ z = 0)
    (hA₁_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁ z k))
    (hA₂_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂ z k))
    (hsupp_A₁ : ∀ z : R3, R_0 < ‖z‖ → A₁ z = 0)
    (hsupp_A₂ : ∀ z : R3, R_0 < ‖z‖ → A₂ z = 0)
    (hh₁h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₁_harm z i j))
    (hh₂h_cd : ∀ i j : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => h₂_harm z i j))
    (hsupp_h₁h : ∀ z : R3, R_0 < ‖z‖ → h₁_harm z = 0)
    (hsupp_h₂h : ∀ z : R3, R_0 < ‖z‖ → h₂_harm z = 0)
    (hA₁c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₁_coul z k))
    (hA₂c_cd : ∀ k : Fin 3, ContDiff ℝ (2 : ℕ∞) (fun z => A₂_coul z k))
    (hsupp_A₁c : ∀ z : R3, R_0 < ‖z‖ → A₁_coul z = 0)
    (hsupp_A₂c : ∀ z : R3, R_0 < ‖z‖ → A₂_coul z = 0)
    (hv₁_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₁ z k))
    (hv₂_cd : ∀ k : Fin 3, ContDiff ℝ (5 : ℕ∞) (fun z => v₂ z k))
    (hφ₁_cd : ContDiff ℝ (2 : ℕ∞) φ₁) (hφ₂_cd : ContDiff ℝ (2 : ℕ∞) φ₂)
    (hdecomp_h₁ : ∀ z : R3, h₁ z = h₁_harm z + symGrad3D v₁ z)
    (hdecomp_h₂ : ∀ z : R3, h₂ z = h₂_harm z + symGrad3D v₂ z)
    (hdecomp_A₁ : ∀ z : R3, A₁ z = A₁_coul z + grad3D φ₁ z)
    (hdecomp_A₂ : ∀ z : R3, A₂ z = A₂_coul z + grad3D φ₂ z)
    (hgauge_R₁ : IsKappaHarmonicCoulombGauge3D κ h₁_harm A₁_coul)
    (hgauge_R₂ : IsKappaHarmonicCoulombGauge3D κ h₂_harm A₂_coul)
    (hh₁_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₁ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hh₂_op : ∀ (z u₁ u₂ : R3), |dotProduct u₁.ofLp ((h₂ z).mulVec u₂.ofLp)| ≤ ε * ‖u₁‖ * ‖u₂‖)
    (hQh₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₁) z w| ≤ (L_grad * ε) * ‖w‖)
    (hQh₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (rayDirQuad θ h₂) z w| ≤ (L_grad * ε) * ‖w‖)
    (hSV₁_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₁ z i j| ≤ M_SV0)
    (hSV₂_bd : ∀ (z : R3) (i j : Fin 3), |saintVenantSol3D h₂ z i j| ≤ M_SV0)
    (hSV₁_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₁ y i j) z| ≤ M_SV1)
    (hSV₂_d : ∀ (z : R3) (i j k : Fin 3),
      |dR3 k (fun y => saintVenantSol3D h₂ y i j) z| ≤ M_SV1)
    (hA₁_bd : ∀ z : R3, ‖A₁ z‖ ≤ ε) (hA₂_bd : ∀ z : R3, ‖A₂ z‖ ≤ ε)
    (hA₁_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₁ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hA₂_lip : ∀ (θ z w : R3), ‖θ‖ = 1 →
      |fderiv ℝ (fun y => ⟪θ, A₂ y⟫) z w| ≤ (L_A * ε) * ‖w‖)
    (hF₁_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₁ z i j| ≤ M_F0)
    (hF₂_bd : ∀ (z : R3) (i j : Fin 3), |curl3D A₂ z i j| ≤ M_F0)
    (hF₁_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₁ y i j) z| ≤ M_F1)
    (hF₂_d : ∀ (z : R3) (i j k : Fin 3), |dR3 k (fun y => curl3D A₂ y i j) z| ≤ M_F1)
    {P_minus : Fin M_minus → R3} {Q_plus : Fin M_plus → R3}
    (hP_cap : ∀ i : Fin M_minus, P_minus i ∈ bdryCap3D R_Ω (-θ₀) η_cap)
    (hQ_cap : ∀ j : Fin M_plus, Q_plus j ∈ bdryCap3D R_Ω θ₀ η_cap)
    (hP_mesh : ∀ p ∈ bdryCap3D R_Ω (-θ₀) η_cap, ∃ i : Fin M_minus, ‖p - P_minus i‖ ≤ h_minus)
    (hQ_mesh : ∀ q ∈ bdryCap3D R_Ω θ₀ η_cap, ∃ j : Fin M_plus, ‖q - Q_plus j‖ ≤ h_plus)
    (hqP_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |qPStraightTravelTime3D C₁ (P_minus i) (Q_plus j) -
        qPStraightTravelTime3D C₂ (P_minus i) (Q_plus j)| ≤ δ_clock_qP)
    (hK_disc : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₁ z))
          (P_minus i) (Q_plus j) -
        riemDist (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + christoffelTracePt3D (C₂ z))
          (P_minus i) (Q_plus j)| ≤ δ_clock_K)
    (hfwd_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (P_minus i) (Q_plus j) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (P_minus i) (Q_plus j)| ≤
        δ_clock_rand)
    (hrev_rand : ∀ (i : Fin M_minus) (j : Fin M_plus),
      |randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₁ z) A₁ (Q_plus j) (P_minus i) -
        randersBoundaryDist3D (Metric.closedBall (0 : R3) R_Ω)
          (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + h₂ z) A₂ (Q_plus j) (P_minus i)| ≤
        δ_clock_rand)
    (hη4_pos : 0 < (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2))
    (hη4_lt1 : (1024 * R_0 ^ 2 / (min (1 / 4 : ℝ) (η_dir / 6)) ^ 6) *
        (2 * (δ_clock_qP +
            2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)) +
          2 * R_Ω * ε ^ 2) < 1)
    (hη0_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2))
    (hη0_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2) < 1)
    (hηR_pos : 0 < (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_rand + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2))
    (hηR_lt1 : (2048 * R_0 ^ 2 / (min (1 / 2 : ℝ) (η_dir / 4)) ^ 2) *
        (2 * (δ_clock_rand + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)) +
          24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2) < 1) :
    let L := 3 * R_0
    let δ_qP := δ_clock_qP +
      2 * (Real.sqrt (1 + ε) + 2 * R_Ω * L_Q + 648 * M_C) * (h_minus + h_plus)
    let δ_ray4 := 2 * δ_qP + 2 * R_Ω * ε ^ 2
    let δ_K := δ_clock_K + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let δ_R := δ_clock_rand + 2 * (Real.sqrt (1 + ε) + ε) * (h_minus + h_plus)
    let α4 := min (1 / 4 : ℝ) (η_dir / 6)
    let θ_α4 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α4)
    let η_4_disc := (1024 * R_0 ^ 2 / α4 ^ 6) * δ_ray4
    let A_4 := 1 + (2 * M_S0 + 1) * L ^ 3
    let C_stab4 := 81 * (((A_4 ^ 2 * θ_α4 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (10 / (3 * θ_α4)) ^ 5 + (192 * L ^ 5 * M_S1 ^ 2) / θ_α4 ^ 2)
    let α2 := min (1 / 2 : ℝ) (η_dir / 4)
    let θ_α2 := (1 / (2 : ℝ)) ^ Nat.ceil (32 / α2)
    let η_0_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_K + 12 * R_Ω * (5 + 9 * (R_Ω * L_h) ^ 2) * ε ^ 2)
    let A_SVK := (1 + (2 * M_SVK0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SVK := 9 * (((A_SVK ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SVK1 ^ 2) / θ_α2 ^ 2)
    let η_R_disc := (2048 * R_0 ^ 2 / α2 ^ 2) *
      (2 * δ_R + 24 * R_Ω * (5 + 9 * (R_Ω * (L_grad + 2 * L_A) + 1) ^ 2) * ε ^ 2)
    let A_SV := (1 + (2 * M_SV0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)) ^ 4)
    let C_SV := 9 * (((A_SV ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (26 / (3 * θ_α2)) ^ 13) +
      (192 * L ^ 5 * M_SV1 ^ 2) / θ_α2 ^ 2)
    let A_F := (1 + (2 * M_F0 + 1) * L ^ 3) * (1 + (θ_α2 / (4 * L)))
    let C_F := 9 * (((A_F ^ 2 * θ_α2 ^ 3) / (64 * L ^ 3 * Real.pi ^ 3)) *
      (2 * (10 / (3 * θ_α2)) ^ 5 + 2 * (14 / (3 * θ_α2)) ^ 7) +
      (192 * L ^ 5 * M_F1 ^ 2) / θ_α2 ^ 2)
    let K_κ := 2 + (6 * κ ^ 2) / (1 - κ) ^ 2
    Disjoint (bdryCap3D R_Ω (-θ₀) η_cap) (bdryCap3D R_Ω θ₀ η_cap) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
        ∫ z : R3, (C₁ z i j k l - C₂ z i j k l) ^ 2) ≤
      73 * (C_stab4 / (Real.log (1 / η_4_disc)) ^ 2) +
      157464 * R_0 ^ 8 * K_κ * (C_SVK / (Real.log (1 / η_0_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∫ z : R3, (h₁_harm z i j - h₂_harm z i j) ^ 2) ≤
      6561 * R_0 ^ 8 * K_κ * (C_SV / (Real.log (1 / η_R_disc)) ^ 2)) ∧
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ d : Fin 3,
        ∫ z : R3,
          (dR3 a (dR3 b (dR3 c (dR3 d (fun y => h₁_harm y i j - h₂_harm y i j)))) z) ^ 2) ≤
      K_κ * (C_SV / (Real.log (1 / η_R_disc)) ^ 2)) ∧
    ((∑ k : Fin 3, ∫ z : R3, (A₁_coul z k - A₂_coul z k) ^ 2) ≤
      ((9 / 2 : ℝ) * R_0 ^ 2 * C_F) / (Real.log (1 / η_R_disc)) ^ 2) ∧
    ((∑ a : Fin 3, ∑ k : Fin 3, ∫ z : R3, (dR3 a (fun y => A₁_coul y k - A₂_coul y k) z) ^ 2) ≤
      ((1 / 2 : ℝ) * C_F) / (Real.log (1 / η_R_disc)) ^ 2) := by
  intro L δ_qP δ_ray4 δ_K δ_R α4 θ_α4 η_4_disc A_4 C_stab4 α2 θ_α2 η_0_disc A_SVK C_SVK
    η_R_disc A_SV C_SV A_F C_F K_κ
  have hP_in : ∀ i : Fin M_minus, P_minus i ∈ Metric.closedBall (0 : R3) R_Ω := fun i => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hP_cap i).1
  have hQ_in : ∀ j : Fin M_plus, Q_plus j ∈ Metric.closedBall (0 : R3) R_Ω := fun j => by
    rw [Metric.mem_closedBall, dist_zero_right]; exact le_of_eq (hQ_cap j).1
  obtain ⟨hdisj, hHooke21⟩ := discrete_sensor_array_21moduli_hooke_disjoint_patch_log_stability_3D
    hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
    hhm_nn hhp_nn hδqP_nn hδK_nn hε_nn hε_le
    hMC_nn hLQ_nn hLh_nn hMwK_le hMS0_nn hMS1_nn hMSVK0_nn hMSVK1_nn hκ hθ₀
    hH₁ hH₂ hC₁_cd hC₂_cd hsupp_C₁ hsupp_C₂ hdiv_S₁ hdiv_S₂ hgauge_K₁ hgauge_K₂
    hQ₁_bd hQ₂_bd hC₁_bd hC₂_bd hQ₁_lip hQ₂_lip
    hS₁_bd hS₂_bd hS₁_d hS₂_d hK₁_op hK₂_op hQK₁_lip hQK₂_lip
    hSVK₁_bd hSVK₂_bd hSVK₁_d hSVK₂_d
    hP_cap hQ_cap hP_mesh hQ_mesh hqP_disc hK_disc
    hη4_pos hη4_lt1 hη0_pos hη0_lt1
  obtain ⟨_, hm0, _, _, _, hm4, hA0, hA1⟩ :=
    ungauged_discrete_array_quotient_H4_H1_disjoint_patch_log_stability_3D
      hR0_pos hR0_core hη_dir_pos hcap_ap hcap_le
      hδR_nn hhm_nn hhp_nn hε_nn hε_le
      hLg_nn hLA_nn hMwR_le hMSV0_nn hMSV1_nn hMF0_nn hMF1_nn hκ hθ₀
      hh₁_cd hh₂_cd hh₁_symm hh₂_symm hsupp_h₁ hsupp_h₂
      hA₁_cd hA₂_cd hsupp_A₁ hsupp_A₂
      hh₁h_cd hh₂h_cd hsupp_h₁h hsupp_h₂h
      hA₁c_cd hA₂c_cd hsupp_A₁c hsupp_A₂c
      hv₁_cd hv₂_cd hφ₁_cd hφ₂_cd
      hdecomp_h₁ hdecomp_h₂ hdecomp_A₁ hdecomp_A₂
      hgauge_R₁ hgauge_R₂
      hh₁_op hh₂_op hQh₁_lip hQh₂_lip hSV₁_bd hSV₂_bd hSV₁_d hSV₂_d
      hA₁_bd hA₂_bd hA₁_lip hA₂_lip hF₁_bd hF₂_bd hF₁_d hF₂_d
      hP_in hQ_in hP_mesh hQ_mesh hfwd_rand hrev_rand hηR_pos hηR_lt1
  exact ⟨hdisj, hHooke21, hm0, hm4, hA0, hA1⟩

/-- **Complete 5-Fold 3D Triclinic Hooke + Randers–Finsler Boundary Rigidity Sharpness &
Obstruction Suite:**
Unifies all five fundamental breakdown / gauge-invisibility mechanisms across our 17-rung 3D
boundary rigidity & elastic tomography program into a single theorem:
1. **Order-4 Longitudinal Potential Hooke Kernel (`d^s T ∈ ker I₄`):** smooth compactly supported
   totally symmetric Cauchy Hooke field `S_pot = symGrad3To4_3D T ≠ 0` with `I₄(S_pot) ≡ 0`;
2. **6-Parameter Non-Cauchy Transverse-Traceless qP Invisibility (`W_wit ∈ ker I₄` & Exact
   `qPStraightTravelTime3D` Invariance):** smooth compactly supported Hooke field `W_wit ≠ 0`
   (Frobenius ratio `12`) with `symHooke4Pt3D (W_wit z) ≡ 0`, `I₄(W_wit) ≡ 0`, AND
   `qPStraightTravelTime3D (C + W_wit) p q = qPStraightTravelTime3D C p q` for **every** baseline
   `C : HookeField3D` and **every** transceiver pair `(p, q) ∈ ℝ³ × ℝ³`;
3. **Non-Simple Trapping-Shell Full-Boundary Invisibility:** `c₁ ≠ c₂` (`0 < ∫ (c₁ - c₂)²`) with
   identical `riemDist` across the **entire** sphere `∂Ω × ∂Ω`;
4. **Critical `κ = 1` Diffeomorphism Hessian & Longitudinal `U(1)` Potential Obstructions:**
   `(h_pot, A_pot) ≠ (0, 0)` satisfying `IsKappaHarmonicGauge3D 1 h_pot` with `D_SV(h_pot) = 0`,
   `curl(A_pot) = 0`, `I₂(h_pot) = 0`, `I₁(A_pot) = 0`;
5. **Universal Finite-Sensor Under-Sampling (`δ = 0`) Exact Invisibility:** for **every** fixed
   finite transceiver set `S : Finset (R3 × R3)` on `closedBall 0 R_Ω`, `c_alias ≠ 0`
   (`D_SV(c_alias I₃) ≠ 0`) has exact flat Euclidean `riemDist` and `randersBoundaryDist3D` at
   every `e ∈ S`! -/
theorem triclinic_hooke_randers_fivefold_obstruction_suite_3D
    {R_0 R_Ω ε : ℝ} (hR0_pos : 0 < R_0) (hR0_core : 3 * R_0 ≤ R_Ω)
    (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 4)
    (S : Finset (R3 × R3))
    (hS_in : ∀ e ∈ S,
      e.1 ∈ Metric.closedBall (0 : R3) R_Ω ∧ e.2 ∈ Metric.closedBall (0 : R3) R_Ω) :
    (∃ (T : SymTensor3Field3D),
      let S_pot := symGrad3To4_3D T
      (∀ z : R3, IsHookeTensorPt3D (S_pot z) ∧ IsTotallySym4PtR3D (S_pot z)) ∧
      (∀ (x θ : R3), ‖θ‖ = 1 → rayTransform4 (realHookeToSymTensor4 S_pot) x θ = 0) ∧
      (∃ z : R3, S_pot z 0 0 0 0 ≠ 0)) ∧
    (∃ (W_wit : HookeField3D),
      (∀ z : R3, IsHookeTensorPt3D (W_wit z)) ∧
      (∀ (z : R3) (i j k l : Fin 3), symHooke4Pt3D (W_wit z) i j k l = 0) ∧
      (∀ (x θ : R3), rayTransform4 (realHookeToSymTensor4 W_wit) x θ = 0) ∧
      (∀ (C : HookeField3D) (p q : R3),
        qPStraightTravelTime3D (fun z i j k l => C z i j k l + W_wit z i j k l) p q =
          qPStraightTravelTime3D C p q) ∧
      (∃ (z : R3) (i j k l : Fin 3), W_wit z i j k l ≠ 0)) ∧
    (∃ c₁ c₂ : R3 → ℝ,
      0 < (∫ z : R3, (c₁ z - c₂ z) ^ 2) ∧
      (∀ p ∈ Metric.sphere (0 : R3) R_Ω, ∀ q ∈ Metric.sphere (0 : R3) R_Ω,
        riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₁ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q =
          riemDist (Metric.closedBall (0 : R3) R_Ω)
            (fun z => (1 + c₂ z) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) p q)) ∧
    (∃ (h_pot : AnisoMatR 3) (A_pot : R3 → R3),
      IsKappaHarmonicGauge3D 1 h_pot ∧
      (∃ (z : R3) (i : Fin 3), h_pot z i i ≠ 0) ∧
      A_pot 0 0 = 1 ∧
      (∀ z : R3, saintVenantSol3D h_pot z = 0 ∧ curl3D A_pot z = 0) ∧
      (∀ (θ x : R3), ‖θ‖ = 1 → ⟪θ, x⟫ = 0 →
        rayTransform2 (realAnisoToSymTensor2 h_pot) x θ = 0 ∧
        rayTransform1 A_pot x θ = 0)) ∧
    (∃ (c_alias : R3 → ℝ) (z_star : R3),
      c_alias z_star = ε / 2 ∧
      (∃ y : R3, saintVenantSol3D (conformalAniso3D c_alias) y ≠ 0) ∧
      (∀ e ∈ S,
        let Ω := Metric.closedBall (0 : R3) R_Ω
        riemDist Ω (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z)
            e.1 e.2 = ‖e.2 - e.1‖ ∧
        randersBoundaryDist3D Ω
            (fun z => (1 : Matrix (Fin 3) (Fin 3) ℝ) + conformalAniso3D c_alias z) 0 e.1 e.2 =
          ‖e.2 - e.1‖)) := by
  obtain ⟨T, hSpot_sym, _, _, hSpot_ray0, hSpot_ne⟩ :=
    concrete_order4_potential_symGrad3To4_kernel_obstruction_3D hR0_pos hR0_core hε_pos hε_le
  obtain ⟨W_wit, hW_hooke, _, _, hW_sym0, _, _, _, hW_ne⟩ :=
    concrete_non_cauchy_transverse_traceless_hooke_witness_3D hR0_pos hR0_core hε_pos hε_le
  have hW_skew_eq : ∀ (z : R3) (i j k l : Fin 3),
      W_wit z i j k l = skewHooke4Pt3D (W_wit z) i j k l := fun z i j k l => by
    unfold skewHooke4Pt3D; rw [hW_sym0 z i j k l, sub_zero]
  have hW_ray0 : ∀ (x θ : R3), rayTransform4 (realHookeToSymTensor4 W_wit) x θ = 0 :=
    fun x θ => by
      have hfn : W_wit = fun z => skewHooke4Pt3D (W_wit z) :=
        funext fun z => funext fun i => funext fun j => funext fun k => funext fun l =>
          hW_skew_eq z i j k l
      rw [hfn]
      exact (rayTransform4_skewHooke4_eq_zero W_wit x θ).1
  have hW_qP_inv : ∀ (C : HookeField3D) (p q : R3),
      qPStraightTravelTime3D (fun z i j k l => C z i j k l + W_wit z i j k l) p q =
        qPStraightTravelTime3D C p q := fun C p q => by
    have hfn : (fun z i j k l => C z i j k l + W_wit z i j k l) =
        fun z i j k l => C z i j k l + skewHooke4Pt3D (W_wit z) i j k l :=
      funext fun z => funext fun i => funext fun j => funext fun k => funext fun l => by
        rw [← hW_skew_eq z i j k l]
    rw [hfn]
    exact qPStraightTravelTime3D_skewHooke4_invariance C W_wit p q
  obtain ⟨⟨c₁, c₂, _, _, hL2_pos, hfull_eq⟩,
      ⟨h_pot, A_pot, hgauge1, hh_ne, hA00, _, hcurv0, hray0⟩,
      ⟨c_alias, z_star, _, hc_zs, hSV_ne, hexact⟩⟩ :=
    anisotropic_randers_boundary_rigidity_3D_fourfold_obstruction_suite
      hR0_pos hR0_core hε_pos hε_le S hS_in
  exact ⟨⟨T, hSpot_sym, hSpot_ray0, hSpot_ne⟩,
    ⟨W_wit, hW_hooke, hW_sym0, hW_ray0, hW_qP_inv, hW_ne⟩,
    ⟨c₁, c₂, hL2_pos, hfull_eq⟩,
    ⟨h_pot, A_pot, hgauge1, hh_ne, hA00, hcurv0, hray0⟩,
    ⟨c_alias, z_star, hc_zs, hSV_ne, hexact⟩⟩

end MathlibExt.Analysis.Scattering.UngaugedDiscreteArrayTriclinicHookeClosure3D
