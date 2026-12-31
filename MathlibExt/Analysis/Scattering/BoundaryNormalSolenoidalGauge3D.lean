/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

/-!
# Boundary-Normal & Outer-Shell Radial-Gauge Diffeomorphisms in 3D (`NC-2`)

Stacked on `NonConformalMetricFlowShooting3D` (`#1513` / `NC-1`), this module constructs explicit,
global `C¹` boundary-fixing and core-fixing diffeomorphisms `ψ` of `Metric.closedBall 0 R ⊂ ℝ³`
(`ψ|_{S²_R} = id`, `ψ|_{‖z‖ ≤ r_cut} = id`) via global Banach contraction and Neumann inversion,
discharging the boundary-normal gauge hypothesis of `NC-1` and executing the nonlinear outer-shell
radial-gauge pushforward step via `#1483`'s `radialGaugePotential`:

1. **Section 1 — Global Boundary-Fixing & Core-Fixing `C¹` Ball Diffeomorphism Engine:**
   - `zeroExtBall`, `zeroExtBall_lipschitz`: extending any `C¹` vector field `F` on `closedBall 0 R`
     vanishing on `S²_R` (`‖DF‖ ≤ θ`) by `0` outside `B_R` preserves the global Lipschitz constant
     `θ` on all of `V`.
   - `closedBall_banach_diffeo_3D`: for any `θ ∈ [0, 1)`, constructs the unique global `C¹` inverse
     `(ψInv, DψInv)` of `ψ z = z + F z` on `closedBall 0 R` via `ContractingWith.fixedPoint`,
     `Units.oneSub`, `HasFDerivWithinAt.of_local_left_inverse`, and
     `NormedRing.inverse_continuousAt`, fixing `S²_R` and any zero-locus core pointwise, and proves
     exact boundary-distance invariance via `#1503`'s `riemBdryDist_diffeo_invariant`.

2. **Section 2 — Globally `C¹` Cubic Collar Cutoff, Riesz Metric Inverse & Boundary-Normal Frame:**
   - `cubicCollarCutoff`, `cubicCollarCutoff_hasDerivAt`: globally `C¹` cubic boundary collar with
     `φ(R) = 0`, `φ'(R) = 1`, `φ ≡ 0` on `(-∞, R - δ]`, `|φ(r)| ≤ δ`, and `|φ'(r)| ≤ 1` for `r ≤ R`.
   - `metricOp3D`, `metricOp3D_isUnit`, `metricOp3DInv`: finite-dimensional Riesz SPD operator and
     analytic `Ring.inverse` with explicit `C¹` Fréchet derivative via `hasFDerivAt_ringInverse`.
   - `boundaryNormalTarget3D`, `boundaryNormalTarget3D_matches_metric`: exact closed-form normal
     target vector `p(x)` achieving full 6-component equality `g₁ x (L u) (L w) = g₂ x u w` on all
     of `ℝ³ × ℝ³` whenever `g₁` and `g₂` agree tangentially on `T_x S²_R`.

3. **Section 3 — Boundary-Normal Gauge Construction under a Displacement Bound & Fusion with
   `NC-1`:**
   - `exists_boundary_normal_gauge_diffeo_3D`: for any two `C¹` symmetric SPD metrics `(g₁, Dg₁)`
     and `(g₂, Dg₂)` agreeing tangentially on `S²_R` with `‖p(x) - R⁻¹ • x‖ ≤ 1 / 2` (and
     arbitrarily large `Dg₁, Dg₂`!), chooses a thin collar width `δ` to build a global `C¹`
     boundary-fixing and core-fixing diffeomorphism `(ψ, Dψ)` with `pullbackMetric ψ Dψ g₁ x = g₂ x`
     on ALL 6 components at every `x ∈ S²_R` and `riemBdryDist (pullbackMetric ψ Dψ g₁) =
     riemBdryDist g₁`.
   - `nonconformal_equal_bdryDist_implies_boundary_normal_gauge_3D` &
     `nonconformal_equal_bdryDist_implies_gauged_equal_initial_velocity_3D`: fuses with `NC-1`
     (`michel_nonconformal_boundary_tangential_determination_3D`, Fermat–Gauss covector rigidity,
     and initial-velocity rigidity) to discharge `NC-1`'s boundary-normal gauge hypothesis directly
     from equal boundary distances.

4. **Section 4 — Outer-Shell Nonlinear Radial-Gauge Pushforward & `quadIndex 1 10` Witness:**
   - `smoothRadialStepCutoff`, `pullbackMetric_sub_conformal_taylor_3D`: globally `C¹` cubic Hermite
     shell cutoff (`0` on `‖z‖ ≤ r₀ / 2`, `1` on `outerShell3D r₀ R`) and exact nonlinear pullback
     Taylor expansion around `conformalMetric n`.
   - `exists_outer_shell_radial_gauge_diffeo_3D`: constructs the global boundary-fixing and
     core-fixing `C¹` diffeomorphism `ψ_rad(z) = z - η(‖z‖) • radialGaugePotential n h Dh R z`,
     eliminating the entire linear radial component on `outerShell3D r₀ R` up to an explicit
     quadratic residual `O(‖v‖² + ‖Dv‖² + ‖h‖ (‖v‖ + ‖Dv‖) + M_Dh ‖v‖)`.
   - `quadIndex_boundary_normal_gauge_witness_3D`: concrete spatially varying non-conformal,
     non-diagonal perturbation `g_ε(z)(u, w) = (1 + 10 ‖z‖²)² ⟨u, w⟩ + ε ⟨z, u⟩ ⟨z, w⟩` on `B_1`
     (`|ε| < 1 / 2`) pulled into exact 6-component boundary-normal gauge on all of `S²_1`.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzWaveguideRayData
open MathlibExt.Analysis.Scattering.HerglotzBenndorfTravelTime
open MathlibExt.Analysis.Scattering.HerglotzRadialLengthLowerBound
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzSymmetric2TensorXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
open MathlibExt.Analysis.Scattering.NonRadialConformalHerglotzBackground3D
open MathlibExt.Analysis.Scattering.NonRadialConformalSantaloAssembly3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D

namespace MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D

@[expose] public section

/-! ## Section 1: Global Boundary-Fixing & Core-Fixing `C¹` Ball Diffeomorphism Engine -/

section BanachBallDiffeo

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Zero extension of a vector field `F : V → V` outside `Metric.closedBall 0 R`. -/
noncomputable def zeroExtBall (R : ℝ) (F : V → V) (z : V) : V :=
  if ‖z‖ ≤ R then F z else 0

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem zeroExtBall_of_le {R : ℝ} {F : V → V} {z : V} (hz : ‖z‖ ≤ R) :
    zeroExtBall R F z = F z := by
  simp [zeroExtBall, hz]

omit [InnerProductSpace ℝ V] [CompleteSpace V] in
theorem zeroExtBall_of_gt {R : ℝ} {F : V → V} {z : V} (hz : R < ‖z‖) :
    zeroExtBall R F z = 0 := by
  simp [zeroExtBall, not_le.2 hz]

omit [CompleteSpace V] in
/-- **Global Lipschitz Preservation of Zero Extension outside `closedBall 0 R`:**
If `F` is `C¹` on `closedBall 0 R` with `‖DF z‖ ≤ θ` and `F x = 0` on `sphere 0 R`, then
`zeroExtBall R F` is globally `θ`-Lipschitz on ALL of `V`. -/
theorem zeroExtBall_lipschitz {R θ : ℝ} {F : V → V} {DF : V → V →L[ℝ] V}
    (hθ : 0 ≤ θ)
    (hF_d : ∀ z ∈ Metric.closedBall (0 : V) R, HasFDerivWithinAt F (DF z) (Metric.closedBall 0 R) z)
    (hDF_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖DF z‖ ≤ θ)
    (hF_bdry : ∀ x ∈ Metric.sphere (0 : V) R, F x = 0) :
    ∀ z₁ z₂ : V, ‖zeroExtBall R F z₁ - zeroExtBall R F z₂‖ ≤ θ * ‖z₁ - z₂‖ := by
  have hlip_ball : ∀ x ∈ Metric.closedBall (0 : V) R, ∀ y ∈ Metric.closedBall (0 : V) R,
      ‖F x - F y‖ ≤ θ * ‖x - y‖ := fun x hx y hy => by
    simpa [norm_sub_rev] using
      Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le hF_d hDF_bd (convex_closedBall 0 R) hy hx
  have hcross : ∀ x y : V, ‖x‖ ≤ R → R < ‖y‖ → ‖F x‖ ≤ θ * ‖x - y‖ := by
    intro x y hx hy
    let φ : ℝ → ℝ := fun t => ‖(1 - t) • x + t • y‖
    have hφ_c : ContinuousOn φ (Icc 0 1) :=
      (continuous_norm.comp (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))).continuousOn
    have hR_mem : R ∈ Icc (φ 0) (φ 1) := by
      simp only [φ, sub_zero, one_smul, zero_smul, add_zero, sub_self, zero_add]
      exact ⟨hx, hy.le⟩
    obtain ⟨t, htI, htR⟩ := intermediate_value_Icc zero_le_one hφ_c hR_mem
    let b : V := (1 - t) • x + t • y
    have hb_norm : ‖b‖ = R := htR
    have hb_ball : b ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hb_norm.le
    have hx_ball : x ∈ Metric.closedBall (0 : V) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hb_sp : b ∈ Metric.sphere (0 : V) R := by
      simpa [Metric.mem_sphere, dist_zero_right] using hb_norm
    have hFb : F b = 0 := hF_bdry b hb_sp
    have hsub : x - b = t • (x - y) := by
      dsimp only [b]; rw [sub_smul, one_smul, smul_sub]; abel
    have hxb_le : ‖x - b‖ ≤ ‖x - y‖ := by
      rw [hsub, norm_smul, Real.norm_of_nonneg htI.1]
      exact mul_le_of_le_one_left (norm_nonneg _) htI.2
    calc ‖F x‖ = ‖F x - F b‖ := by rw [hFb, sub_zero]
      _ ≤ θ * ‖x - b‖ := hlip_ball x hx_ball b hb_ball
      _ ≤ θ * ‖x - y‖ := mul_le_mul_of_nonneg_left hxb_le hθ
  intro z₁ z₂
  by_cases h1 : ‖z₁‖ ≤ R
  · by_cases h2 : ‖z₂‖ ≤ R
    · rw [zeroExtBall_of_le h1, zeroExtBall_of_le h2]
      exact hlip_ball z₁ (by simpa [Metric.mem_closedBall, dist_zero_right] using h1)
        z₂ (by simpa [Metric.mem_closedBall, dist_zero_right] using h2)
    · rw [zeroExtBall_of_le h1, zeroExtBall_of_gt (not_le.1 h2), sub_zero]
      exact hcross z₁ z₂ h1 (not_le.1 h2)
  · by_cases h2 : ‖z₂‖ ≤ R
    · rw [zeroExtBall_of_gt (not_le.1 h1), zeroExtBall_of_le h2, zero_sub, norm_neg, norm_sub_rev]
      exact hcross z₂ z₁ h2 (not_le.1 h1)
    · rw [zeroExtBall_of_gt (not_le.1 h1), zeroExtBall_of_gt (not_le.1 h2), sub_self, norm_zero]
      exact mul_nonneg hθ (norm_nonneg _)

/-- **CROWN JEWEL 1 — Global Boundary-Fixing & Core-Fixing `C¹` Ball Diffeomorphism Engine:**
If `F : V → V` is `C¹` on `Metric.closedBall 0 R` (`0 < R`), vanishes on `Metric.sphere 0 R`, and
satisfies `‖DF z‖ ≤ θ < 1` on `Metric.closedBall 0 R`, then `ψ z = z + F z` (`Dψ z = I + DF z`) is
a global `C¹` diffeomorphism of `Metric.closedBall 0 R` onto itself fixing `Metric.sphere 0 R`
pointwise and fixing every point of `{z ∈ closedBall 0 R | F z = 0}` pointwise, with explicit `C¹`
inverse `(ψInv, DψInv)` satisfying every hypothesis of `#1503`'s `riemBdryDist_diffeo_invariant`! -/
theorem closedBall_banach_diffeo_3D {R θ : ℝ} {F : V → V} {DF : V → V →L[ℝ] V}
    (hR : 0 < R) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hF_d : ∀ z ∈ Metric.closedBall (0 : V) R, HasFDerivWithinAt F (DF z) (Metric.closedBall 0 R) z)
    (hDF_c : ContinuousOn DF (Metric.closedBall 0 R))
    (hDF_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖DF z‖ ≤ θ)
    (hF_bdry : ∀ x ∈ Metric.sphere (0 : V) R, F x = 0) :
    let ψ : V → V := fun z => z + F z
    let Dψ : V → V →L[ℝ] V := fun z => ContinuousLinearMap.id ℝ V + DF z
    ∃ (ψInv : V → V) (DψInv : V → V →L[ℝ] V),
      (∀ z ∈ Metric.closedBall (0 : V) R, ψ z ∈ Metric.closedBall (0 : V) R) ∧
      (∀ y ∈ Metric.closedBall (0 : V) R, ψInv y ∈ Metric.closedBall (0 : V) R) ∧
      (∀ z ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) ∧
      (∀ y ∈ Metric.closedBall (0 : V) R,
        HasFDerivWithinAt ψInv (DψInv y) (Metric.closedBall 0 R) y) ∧
      ContinuousOn Dψ (Metric.closedBall 0 R) ∧
      ContinuousOn DψInv (Metric.closedBall 0 R) ∧
      (∀ y ∈ Metric.closedBall (0 : V) R, ψ (ψInv y) = y) ∧
      (∀ z ∈ Metric.closedBall (0 : V) R, ψInv (ψ z) = z) ∧
      (∀ y ∈ Metric.closedBall (0 : V) R,
        (Dψ (ψInv y)).comp (DψInv y) = ContinuousLinearMap.id ℝ V) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ψ x = x) ∧
      (∀ x ∈ Metric.sphere (0 : V) R, ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : V) R, F z = 0 → ψ z = z ∧ ψInv z = z) := by
  dsimp only
  let ψ : V → V := fun z => z + F z
  let Dψ : V → V →L[ℝ] V := fun z => ContinuousLinearMap.id ℝ V + DF z
  let Fext : V → V := zeroExtBall R F
  have hFext_lip : ∀ z₁ z₂ : V, ‖Fext z₁ - Fext z₂‖ ≤ θ * ‖z₁ - z₂‖ :=
    zeroExtBall_lipschitz hθ_nn hF_d hDF_bd hF_bdry
  let Knn : NNReal := ⟨θ, hθ_nn⟩
  have hK_lt : Knn < 1 := by exact_mod_cast hθ_lt
  have hcontr : ∀ y : V, ContractingWith Knn (fun z : V => y - Fext z) := fun y =>
    ⟨hK_lt, LipschitzWith.of_dist_le_mul fun z₁ z₂ => by
      have h1 : dist (y - Fext z₁) (y - Fext z₂) = ‖Fext z₂ - Fext z₁‖ := by
        rw [dist_eq_norm]; congr 1; abel
      rw [h1, dist_eq_norm, norm_sub_rev (Fext z₂) (Fext z₁)]
      change ‖Fext z₁ - Fext z₂‖ ≤ θ * ‖z₁ - z₂‖
      exact hFext_lip z₁ z₂⟩
  let ψInv : V → V := fun y => (hcontr y).fixedPoint (fun z => y - Fext z)
  have hfix : ∀ y : V, ψInv y + Fext (ψInv y) = y := fun y => by
    have hfp : y - Fext (ψInv y) = ψInv y := (hcontr y).fixedPoint_isFixedPt
    exact (eq_add_of_sub_eq hfp).symm
  have huniq : ∀ y z : V, z + Fext z = y → z = ψInv y := fun y z hz =>
    (hcontr y).fixedPoint_unique (eq_sub_of_add_eq hz).symm
  have hmaps : ∀ z ∈ Metric.closedBall (0 : V) R, ψ z ∈ Metric.closedBall (0 : V) R := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    simp only [Metric.mem_closedBall, dist_zero_right, ψ]
    by_cases hz0 : z = 0
    · subst hz0
      by_cases hnt : Nontrivial V
      · obtain ⟨v, hv⟩ := exists_ne (0 : V)
        let b : V := (R / ‖v‖) • v
        have hb : ‖b‖ = R := by
          dsimp only [b]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le (norm_pos_iff.2 hv).le)]
          field_simp [(norm_pos_iff.2 hv).ne']
        have hb_sp : b ∈ Metric.sphere (0 : V) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hb
        have hFb : F b = 0 := hF_bdry b hb_sp
        have h0 : ‖F 0‖ ≤ θ * R := by
          have h1 := hFext_lip 0 b
          dsimp only [Fext] at h1
          rw [zeroExtBall_of_le (by simpa using hR.le), zeroExtBall_of_le hb.le, hFb, sub_zero,
            zero_sub, norm_neg, hb] at h1
          exact h1
        rw [zero_add]
        nlinarith
      · rw [not_nontrivial_iff_subsingleton] at hnt
        have h0 : 0 + F 0 = 0 := Subsingleton.elim _ _
        rw [h0, norm_zero]
        exact hR.le
    · let b : V := (R / ‖z‖) • z
      have hz_pos : 0 < ‖z‖ := norm_pos_iff.2 hz0
      have hb_norm : ‖b‖ = R := by
        dsimp only [b]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hz_pos.le)]
        field_simp [hz_pos.ne']
      have hb_sp : b ∈ Metric.sphere (0 : V) R := by
        simpa [Metric.mem_sphere, dist_zero_right] using hb_norm
      have hFb : F b = 0 := hF_bdry b hb_sp
      have hzb : ‖z - b‖ = R - ‖z‖ := by
        have hrew : z - b = (1 - R / ‖z‖) • z := by dsimp only [b]; rw [sub_smul, one_smul]
        rw [hrew, norm_smul, Real.norm_eq_abs]
        have hle1 : 1 ≤ R / ‖z‖ := (one_le_div hz_pos).2 hzR
        rw [abs_of_nonpos (by linarith)]
        field_simp [hz_pos.ne']; ring
      have hFz : ‖F z‖ ≤ θ * (R - ‖z‖) := by
        have h1 := hFext_lip z b
        dsimp only [Fext] at h1
        rw [zeroExtBall_of_le hzR, zeroExtBall_of_le hb_norm.le, hFb, sub_zero, hzb] at h1
        exact h1
      calc ‖z + F z‖ ≤ ‖z‖ + ‖F z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + θ * (R - ‖z‖) := by linarith
        _ ≤ R := by nlinarith
  have hmapsInv : ∀ y ∈ Metric.closedBall (0 : V) R, ψInv y ∈ Metric.closedBall (0 : V) R := by
    intro y hy
    have hyR : ‖y‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_contra hgt
    push Not at hgt
    have hfp := hfix y
    dsimp only [Fext] at hfp
    rw [zeroExtBall_of_gt hgt, add_zero] at hfp
    rw [hfp] at hgt
    linarith
  have hcomp : ∀ y ∈ Metric.closedBall (0 : V) R, ψ (ψInv y) = y := fun y hy => by
    have hzR : ‖ψInv y‖ ≤ R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hmapsInv y hy
    have hfp := hfix y
    dsimp only [Fext] at hfp
    rwa [zeroExtBall_of_le hzR] at hfp
  have hcompL : ∀ z ∈ Metric.closedBall (0 : V) R, ψInv (ψ z) = z := fun z hz => by
    have hzR : ‖z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact (huniq (ψ z) z (by simp only [ψ, Fext, zeroExtBall_of_le hzR])).symm
  have hψInv_lip : ∀ y₁ y₂ : V, ‖ψInv y₁ - ψInv y₂‖ ≤ (1 - θ)⁻¹ * ‖y₁ - y₂‖ := fun y₁ y₂ => by
    have h := (hcontr y₁).fixedPoint_lipschitz_in_map (hcontr y₂) (C := ‖y₁ - y₂‖) fun z => by
      rw [dist_eq_norm]; convert le_rfl using 2; abel
    rw [dist_eq_norm, div_eq_inv_mul] at h
    exact h
  have hψInv_c : Continuous ψInv :=
    (LipschitzWith.of_dist_le_mul (K := ⟨(1 - θ)⁻¹, inv_nonneg.2 (by linarith)⟩) fun y₁ y₂ => by
      rw [dist_eq_norm, dist_eq_norm]
      exact hψInv_lip y₁ y₂).continuous
  have hDψ_unit : ∀ z ∈ Metric.closedBall (0 : V) R, IsUnit (Dψ z) := fun z hz => by
    have hlt : ‖-DF z‖ < 1 := by rw [norm_neg]; exact (hDF_bd z hz).trans_lt hθ_lt
    have heq : Dψ z = 1 - (-DF z) := by
      change (1 : V →L[ℝ] V) + DF z = 1 - (-DF z); abel
    rw [heq]
    exact isUnit_one_sub_of_norm_lt_one hlt
  let DψInv : V → V →L[ℝ] V := fun y => Ring.inverse (Dψ (ψInv y))
  have hψ_d : ∀ z ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z := fun z hz =>
    (hasFDerivWithinAt_id z (Metric.closedBall 0 R)).add (hF_d z hz)
  have hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R) :=
    continuousOn_const.add hDF_c
  have hψInv_d : ∀ y ∈ Metric.closedBall (0 : V) R,
      HasFDerivWithinAt ψInv (DψInv y) (Metric.closedBall 0 R) y := by
    intro y hy
    let u : (V →L[ℝ] V)ˣ := (hDψ_unit (ψInv y) (hmapsInv y hy)).unit
    let e : V ≃L[ℝ] V := ContinuousLinearEquiv.ofUnit u
    have he_val : (e : V →L[ℝ] V) = Dψ (ψInv y) :=
      (hDψ_unit (ψInv y) (hmapsInv y hy)).unit_spec
    have he_symm : (e.symm : V →L[ℝ] V) = DψInv y := by
      change (↑u⁻¹ : V →L[ℝ] V) = Ring.inverse (Dψ (ψInv y))
      rw [← Ring.inverse_unit u, (hDψ_unit (ψInv y) (hmapsInv y hy)).unit_spec]
    have htend : Tendsto ψInv (𝓝[Metric.closedBall 0 R] y)
        (𝓝[Metric.closedBall 0 R] (ψInv y)) :=
      (hψInv_c.continuousWithinAt).tendsto_nhdsWithin hmapsInv
    have hf : HasFDerivWithinAt ψ (e : V →L[ℝ] V) (Metric.closedBall 0 R) (ψInv y) := by
      rw [he_val]; exact hψ_d (ψInv y) (hmapsInv y hy)
    have hfg : ∀ᶠ x in 𝓝[Metric.closedBall 0 R] y, ψ (ψInv x) = x :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => hcomp x hx
    rw [← he_symm]
    exact HasFDerivWithinAt.of_local_left_inverse htend hf hy hfg
  have hDψInv_c : ContinuousOn DψInv (Metric.closedBall 0 R) := by
    intro y hy
    let u : (V →L[ℝ] V)ˣ := (hDψ_unit (ψInv y) (hmapsInv y hy)).unit
    have hinv_c : ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) (Dψ (ψInv y)) := by
      rw [← (hDψ_unit (ψInv y) (hmapsInv y hy)).unit_spec]
      exact NormedRing.inverse_continuousAt u
    have hcomp_c : ContinuousWithinAt (fun x => Dψ (ψInv x)) (Metric.closedBall 0 R) y :=
      (hDψ_c (ψInv y) (hmapsInv y hy)).comp hψInv_c.continuousWithinAt hmapsInv
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) (f := fun x => Dψ (ψInv x))
      hinv_c hcomp_c
  have hDcomp : ∀ y ∈ Metric.closedBall (0 : V) R,
      (Dψ (ψInv y)).comp (DψInv y) = ContinuousLinearMap.id ℝ V := fun y hy => by
    have hmul : Dψ (ψInv y) * Ring.inverse (Dψ (ψInv y)) = 1 :=
      Ring.mul_inverse_cancel _ (hDψ_unit (ψInv y) (hmapsInv y hy))
    exact hmul
  have hbdry : ∀ x ∈ Metric.sphere (0 : V) R, ψ x = x := fun x hx => by
    simp only [ψ, hF_bdry x hx, add_zero]
  have hbdryInv : ∀ x ∈ Metric.sphere (0 : V) R, ψInv x = x := fun x hx => by
    have hx_ball : x ∈ Metric.closedBall (0 : V) R := Metric.sphere_subset_closedBall hx
    have := hcompL x hx_ball
    rwa [hbdry x hx] at this
  have hcore : ∀ z ∈ Metric.closedBall (0 : V) R, F z = 0 → ψ z = z ∧ ψInv z = z :=
    fun z hz hFz => by
      have h1 : ψ z = z := by simp only [ψ, hFz, add_zero]
      have h2 : ψInv z = z := by have := hcompL z hz; rwa [h1] at this
      exact ⟨h1, h2⟩
  exact ⟨ψInv, DψInv, hmaps, hmapsInv, hψ_d, hψInv_d, hDψ_c, hDψInv_c, hcomp, hcompL,
    hDcomp, hbdry, hbdryInv, hcore⟩

/-- **Exact Boundary-Distance Invariance for Banach Ball Diffeomorphisms:**
Direct specialization of `#1503`'s `riemBdryDist_diffeo_invariant` to `closedBall_banach_diffeo_3D`.
-/
theorem closedBall_banach_diffeo_bdryDist_invariant {R θ : ℝ} {F : V → V} {DF : V → V →L[ℝ] V}
    (g : V → V →L[ℝ] V →L[ℝ] ℝ)
    (hR : 0 < R) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hF_d : ∀ z ∈ Metric.closedBall (0 : V) R, HasFDerivWithinAt F (DF z) (Metric.closedBall 0 R) z)
    (hDF_c : ContinuousOn DF (Metric.closedBall 0 R))
    (hDF_bd : ∀ z ∈ Metric.closedBall (0 : V) R, ‖DF z‖ ≤ θ)
    (hF_bdry : ∀ x ∈ Metric.sphere (0 : V) R, F x = 0)
    {x y : V} (hx : x ∈ Metric.sphere (0 : V) R) (hy : y ∈ Metric.sphere (0 : V) R) :
    riemBdryDist (pullbackMetric (fun z => z + F z) (fun z => ContinuousLinearMap.id ℝ V + DF z) g)
      R x y = riemBdryDist g R x y := by
  obtain ⟨ψInv, DψInv, hmaps, hmapsInv, hψ_d, hψInv_d, hDψ_c, hDψInv_c, hcomp, _, hDcomp,
    hbdry, hbdryInv, _⟩ :=
    closedBall_banach_diffeo_3D hR hθ_nn hθ_lt hF_d hDF_c hDF_bd hF_bdry
  exact riemBdryDist_diffeo_invariant (fun z => z + F z) ψInv
    (fun z => ContinuousLinearMap.id ℝ V + DF z) DψInv g
    hmaps hmapsInv hψ_d hψInv_d hDψ_c hDψInv_c hcomp
    (fun z hz v => by simpa using congrArg (fun L => L v) (hDcomp z hz))
    hbdry hbdryInv hx hy

private lemma clm_ringInverse_continuousAt {T : V →L[ℝ] V} (hT : IsUnit T) :
    ContinuousAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V)) T := by
  rw [← hT.unit_spec]
  exact NormedRing.inverse_continuousAt hT.unit

private lemma clm_ringInverse_hasFDerivAt {T : V →L[ℝ] V} (hT : IsUnit T) :
    HasFDerivAt (Ring.inverse : (V →L[ℝ] V) → (V →L[ℝ] V))
      (-((ContinuousLinearMap.compL ℝ V V V (Ring.inverse T)).comp
        ((ContinuousLinearMap.compL ℝ V V V).flip (Ring.inverse T)))) T := by
  have h0 := hasFDerivAt_ringInverse (𝕜 := ℝ) hT.unit
  have hval : (↑hT.unit : V →L[ℝ] V) = T := hT.unit_spec
  have hinv_eq : (↑hT.unit⁻¹ : V →L[ℝ] V) = Ring.inverse T := by
    rw [← Ring.inverse_unit hT.unit, hval]
  rw [hval, hinv_eq] at h0
  convert h0 using 1
  ext S v
  simp [ContinuousLinearMap.mulLeftRight_apply]

omit [CompleteSpace V] in
private lemma clm_invDeriv_continuousOn {s : Set V}
    {A : V → V →L[ℝ] V} {D : V → V →L[ℝ] (V →L[ℝ] V)}
    (hA : ContinuousOn A s) (hD : ContinuousOn D s) :
    ContinuousOn (fun z => -((((ContinuousLinearMap.compL ℝ V V V (A z)).comp
      ((ContinuousLinearMap.compL ℝ V V V).flip (A z))).comp (D z)))) s := by
  let L1 : V → (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := fun z =>
    ContinuousLinearMap.compL ℝ V V V (A z)
  let L2 : V → (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) := fun z =>
    (ContinuousLinearMap.compL ℝ V V V).flip (A z)
  have hL1 : ContinuousOn L1 s :=
    (ContinuousLinearMap.compL ℝ V V V).continuous.comp_continuousOn hA
  have hL2 : ContinuousOn L2 s :=
    (ContinuousLinearMap.compL ℝ V V V).flip.continuous.comp_continuousOn hA
  exact ((hL1.clm_comp hL2).clm_comp hD).neg

end BanachBallDiffeo

private lemma clm_continuousOn_add {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f₁ f₂ : W → E →L[ℝ] F} (h₁ : ContinuousOn f₁ s) (h₂ : ContinuousOn f₂ s) :
    ContinuousOn (fun z => f₁ z + f₂ z) s :=
  h₁.add h₂

private lemma clm_continuousOn_neg {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f : W → E →L[ℝ] F} (h : ContinuousOn f s) :
    ContinuousOn (fun z => -f z) s :=
  h.neg

private lemma clm_continuousOn_smul {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {c : W → ℝ} {f : W → E →L[ℝ] F}
    (hc : ContinuousOn c s) (hf : ContinuousOn f s) :
    ContinuousOn (fun z => c z • f z) s :=
  hc.smul hf

private lemma clm_continuousOn_smulRight_const {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f : W → E →L[ℝ] ℝ} (hf : ContinuousOn f s) (c : F) :
    ContinuousOn (fun z => (f z).smulRight c) s :=
  ((ContinuousLinearMap.smulRightL ℝ E F).flip c).continuous.comp_continuousOn hf

private lemma clm_continuousOn_smulRight {W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} {f : W → E →L[ℝ] ℝ} {g : W → F}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun z => (f z).smulRight (g z)) s :=
  ((ContinuousLinearMap.smulRightL ℝ E F).continuous.comp_continuousOn hf).clm_apply hg

private lemma clm_continuousOn_flip_apply {W E F G : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {s : Set W} {A : W → E →L[ℝ] (F →L[ℝ] G)} {v : W → F}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun z => (A z).flip (v z)) s :=
  ((ContinuousLinearMap.flipₗᵢ ℝ E F G).continuous.comp_continuousOn hA).clm_apply hv

private lemma clm_continuousOn_finset_sum {ι W E F : Type*} [TopologicalSpace W]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s : Set W} (t : Finset ι) {f : ι → W → E →L[ℝ] F}
    (hf : ∀ i ∈ t, ContinuousOn (f i) s) :
    ContinuousOn (fun z => ∑ i ∈ t, f i z) s := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | insert a t ha ih =>
      have heq : (fun z => ∑ i ∈ insert a t, f i z) = fun z => f a z + ∑ i ∈ t, f i z := by
        funext z; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma innerSL_smulRight_innerSL_continuous {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] (ε : ℝ) :
    Continuous (fun z : V => ε • (innerSL ℝ z).smulRight (innerSL ℝ z)) := by
  have h1 : Continuous (fun z : V => (innerSL ℝ z).smulRight (innerSL ℝ z)) := by
    refine (Metric.continuous_iff (α := V) (β := V →L[ℝ] V →L[ℝ] ℝ)).2 fun z η hη => ?_
    refine ⟨min 1 (η / (2 * ‖z‖ + 2)), lt_min one_pos (div_pos hη (by positivity)), fun w hw => ?_⟩
    have hdw1 : ‖w - z‖ < 1 := by simpa [dist_eq_norm] using hw.trans_le (min_le_left _ _)
    have hdw2 : ‖w - z‖ < η / (2 * ‖z‖ + 2) := by
      simpa [dist_eq_norm] using hw.trans_le (min_le_right _ _)
    have hw_le : ‖w‖ ≤ ‖z‖ + 1 := by have := norm_sub_norm_le w z; linarith
    rw [dist_eq_norm (E := V →L[ℝ] V →L[ℝ] ℝ)]
    have hop : ‖(innerSL ℝ w).smulRight (innerSL ℝ w) - (innerSL ℝ z).smulRight (innerSL ℝ z)‖ ≤
        (‖w‖ + ‖z‖) * ‖w - z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [sub_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
        innerSL_apply_apply, smul_eq_mul, Real.norm_eq_abs]
      have hdecomp : inner ℝ w u * inner ℝ w v - inner ℝ z u * inner ℝ z v =
          inner ℝ (w - z) u * inner ℝ w v + inner ℝ z u * inner ℝ (w - z) v := by
        rw [inner_sub_left, inner_sub_left]; ring
      rw [hdecomp]
      have hA : |inner ℝ (w - z) u * inner ℝ w v| ≤ ‖w - z‖ * ‖u‖ * (‖w‖ * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      have hB : |inner ℝ z u * inner ℝ (w - z) v| ≤ ‖z‖ * ‖u‖ * (‖w - z‖ * ‖v‖) := by
        rw [abs_mul]
        exact mul_le_mul (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (by positivity)
      have hring : ‖w - z‖ * ‖u‖ * (‖w‖ * ‖v‖) + ‖z‖ * ‖u‖ * (‖w - z‖ * ‖v‖) =
          (‖w‖ + ‖z‖) * ‖w - z‖ * ‖u‖ * ‖v‖ := by ring
      exact (abs_add_le _ _).trans (by linarith)
    calc ‖(innerSL ℝ w).smulRight (innerSL ℝ w) - (innerSL ℝ z).smulRight (innerSL ℝ z)‖
        ≤ (‖w‖ + ‖z‖) * ‖w - z‖ := hop
      _ ≤ (2 * ‖z‖ + 2) * ‖w - z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (2 * ‖z‖ + 2) * (η / (2 * ‖z‖ + 2)) := mul_lt_mul_of_pos_left hdw2 (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  exact (continuous_const_smul ε).comp h1

/-! ## Section 2: Globally `C¹` Cubic Collar Cutoff, Riesz Metric Inverse & Boundary-Normal Frame -/

/-- Globally `C¹` cubic boundary collar cutoff supported on `[R - δ, ∞)` with
`φ(R) = 0`, `φ'(R) = 1`, `φ(r) = 0` for `r ≤ R - δ`, `|φ(r)| ≤ δ`, and `|φ'(r)| ≤ 1` on `(-∞, R]`.
-/
noncomputable def cubicCollarCutoff (R δ r : ℝ) : ℝ :=
  if r ≤ R - δ then 0 else (r - R) * ((r - (R - δ)) / δ) ^ 2

/-- Exact derivative of `cubicCollarCutoff R δ`: vanishes for `r ≤ R - δ`, equals `1` at `r = R`,
and satisfies `-1 / 3 ≤ φ'(r) ≤ 1` on `(-∞, R]`. -/
noncomputable def cubicCollarCutoffDeriv (R δ r : ℝ) : ℝ :=
  if r ≤ R - δ then 0 else
    ((r - (R - δ)) / δ) ^ 2 + 2 * (r - R) * (r - (R - δ)) / δ ^ 2

theorem cubicCollarCutoff_zero_of_le {R δ r : ℝ} (hr : r ≤ R - δ) :
    cubicCollarCutoff R δ r = 0 := by
  simp [cubicCollarCutoff, hr]

theorem cubicCollarCutoffDeriv_zero_of_le {R δ r : ℝ} (hr : r ≤ R - δ) :
    cubicCollarCutoffDeriv R δ r = 0 := by
  simp [cubicCollarCutoffDeriv, hr]

theorem cubicCollarCutoff_at_R {R δ : ℝ} (hδ : 0 < δ) :
    cubicCollarCutoff R δ R = 0 := by
  simp [cubicCollarCutoff, show ¬ (R ≤ R - δ) by linarith]

theorem cubicCollarCutoffDeriv_at_R {R δ : ℝ} (hδ : 0 < δ) :
    cubicCollarCutoffDeriv R δ R = 1 := by
  simp only [cubicCollarCutoffDeriv, show ¬ (R ≤ R - δ) by linarith, ↓reduceIte, sub_self,
    mul_zero, zero_mul, zero_div, add_zero]
  have h1 : R - (R - δ) = δ := by ring
  rw [h1, div_self hδ.ne', one_pow]

theorem abs_cubicCollarCutoff_le {R δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ R) :
    |cubicCollarCutoff R δ r| ≤ δ := by
  by_cases hle : r ≤ R - δ
  · rw [cubicCollarCutoff_zero_of_le hle, abs_zero]; exact hδ.le
  · push Not at hle
    simp only [cubicCollarCutoff, show ¬ (r ≤ R - δ) by linarith, ↓reduceIte]
    set u : ℝ := (r - (R - δ)) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).2 (by linarith)
    have hrew : (r - R) * u ^ 2 = -(δ * ((1 - u) * u ^ 2)) := by
      dsimp only [u]; field_simp [hδ.ne']; ring
    rw [hrew, abs_neg, abs_of_nonneg (by nlinarith [sq_nonneg u])]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hcu : (1 - u) * u ^ 2 ≤ 1 := by nlinarith [sq_nonneg u]
    nlinarith

theorem abs_cubicCollarCutoffDeriv_le_one {R δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ R) :
    |cubicCollarCutoffDeriv R δ r| ≤ 1 := by
  by_cases hle : r ≤ R - δ
  · rw [cubicCollarCutoffDeriv_zero_of_le hle, abs_zero]; exact zero_le_one
  · push Not at hle
    simp only [cubicCollarCutoffDeriv, show ¬ (r ≤ R - δ) by linarith, ↓reduceIte]
    set u : ℝ := (r - (R - δ)) / δ
    have hu0 : 0 ≤ u := div_nonneg (by linarith) hδ.le
    have hu1 : u ≤ 1 := (div_le_one hδ).2 (by linarith)
    have hrew : ((r - (R - δ)) / δ) ^ 2 + 2 * (r - R) * (r - (R - δ)) / δ ^ 2 =
        3 * u ^ 2 - 2 * u := by
      dsimp only [u]; field_simp [hδ.ne']; ring
    rw [hrew, abs_le]
    constructor
    · nlinarith [sq_nonneg (3 * u - 1)]
    · nlinarith [sq_nonneg (u - 1)]

theorem cubicCollarCutoff_hasDerivAt {R δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    HasDerivAt (cubicCollarCutoff R δ) (cubicCollarCutoffDeriv R δ r) r := by
  let poly : ℝ → ℝ := fun s => (s - R) * ((s - (R - δ)) / δ) ^ 2
  let poly' : ℝ → ℝ := fun s =>
    ((s - (R - δ)) / δ) ^ 2 + 2 * (s - R) * (s - (R - δ)) / δ ^ 2
  have hpoly_d : ∀ s : ℝ, HasDerivAt poly (poly' s) s := fun s => by
    have h1 : HasDerivAt (fun x : ℝ => x - R) 1 s := (hasDerivAt_id s).sub_const R
    have h2 : HasDerivAt (fun x : ℝ => (x - (R - δ)) / δ) (1 / δ) s :=
      ((hasDerivAt_id s).sub_const (R - δ)).div_const δ
    have h3 : HasDerivAt (fun x : ℝ => ((x - (R - δ)) / δ) ^ 2)
        (2 * ((s - (R - δ)) / δ) ^ (2 - 1) * (1 / δ)) s := h2.pow 2
    have hprod := h1.mul h3
    convert hprod using 1
    simp only [Nat.reduceSub, pow_one, poly']
    field_simp [hδ.ne']
  rcases lt_trichotomy r (R - δ) with hlt | heq | hgt
  · have hzero : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 r := hasDerivAt_const r 0
    have hev : cubicCollarCutoff R δ =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs =>
        cubicCollarCutoff_zero_of_le (le_of_lt hs)
    rw [cubicCollarCutoffDeriv_zero_of_le hlt.le]
    exact hzero.congr_of_eventuallyEq hev
  · subst r
    rw [cubicCollarCutoffDeriv_zero_of_le le_rfl]
    have hleft : HasDerivWithinAt (cubicCollarCutoff R δ) 0 (Iic (R - δ)) (R - δ) :=
      (hasDerivWithinAt_const (R - δ) (Iic (R - δ)) (0 : ℝ)).congr
        (fun s hs => cubicCollarCutoff_zero_of_le hs)
        (cubicCollarCutoff_zero_of_le le_rfl)
    have hright : HasDerivWithinAt (cubicCollarCutoff R δ) 0 (Ici (R - δ)) (R - δ) := by
      have hp0 : poly' (R - δ) = 0 := by simp [poly']
      have hp : HasDerivWithinAt poly 0 (Ici (R - δ)) (R - δ) := by
        rw [← hp0]; exact (hpoly_d (R - δ)).hasDerivWithinAt
      exact hp.congr (fun s hs => by
        by_cases hse : s = R - δ
        · subst s; simp [cubicCollarCutoff, poly]
        · have hgt' : R - δ < s := lt_of_le_of_ne hs (Ne.symm hse)
          simp only [cubicCollarCutoff, show ¬ (s ≤ R - δ) by linarith, ↓reduceIte, poly])
        (by simp [cubicCollarCutoff, poly])
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · have hev : cubicCollarCutoff R δ =ᶠ[𝓝 r] poly :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
        simp only [cubicCollarCutoff, not_le.2 (mem_Ioi.1 hs), ↓reduceIte, poly]
    simp only [cubicCollarCutoffDeriv, show ¬ (r ≤ R - δ) by linarith, ↓reduceIte]
    exact (hpoly_d r).congr_of_eventuallyEq hev

theorem cubicCollarCutoffDeriv_continuous {R δ : ℝ} (_hδ : 0 < δ) :
    Continuous (cubicCollarCutoffDeriv R δ) := by
  let poly' : ℝ → ℝ := fun s =>
    ((s - (R - δ)) / δ) ^ 2 + 2 * (s - R) * (s - (R - δ)) / δ ^ 2
  have hpoly'_c : Continuous poly' := by
    dsimp only [poly']
    fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r (R - δ) with hlt | heq | hgt
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs =>
        (cubicCollarCutoffDeriv_zero_of_le (le_of_lt hs)).symm)
  · subst r
    have hp0 : poly' (R - δ) = 0 := by simp [poly']
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hpoly'_c.continuousAt ε hε
    refine ⟨η, hη, fun s hs => ?_⟩
    rw [cubicCollarCutoffDeriv_zero_of_le le_rfl]
    by_cases hle : s ≤ R - δ
    · rw [cubicCollarCutoffDeriv_zero_of_le hle, dist_self]; exact hε
    · push Not at hle
      have hval : cubicCollarCutoffDeriv R δ s = poly' s := by
        simp only [cubicCollarCutoffDeriv, show ¬ (s ≤ R - δ) by linarith, ↓reduceIte, poly']
      rw [hval, ← hp0]
      exact h hs
  · exact hpoly'_c.continuousAt.congr
      (Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs => by
        simp only [cubicCollarCutoffDeriv, not_le.2 (mem_Ioi.1 hs), ↓reduceIte, poly'])

/-- Explicit finite-dimensional Riesz SPD operator `metricOp3D g z : ℝ³ →L[ℝ] ℝ³` representing a
metric tensor `g z : ℝ³ →L[ℝ] ℝ³ →L[ℝ] ℝ` via `⟨metricOp3D g z u, w⟩ = g z u w`. -/
noncomputable def metricOp3D
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
      ((coordProj3 j).smulRight (EuclideanSpace.single i 1))

private lemma e3_basis_expand (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ i : Fin 3, v i • EuclideanSpace.single i 1 := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

theorem metricOp3D_apply
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (z u : EuclideanSpace ℝ (Fin 3)) :
    metricOp3D g z u =
      ∑ i : Fin 3, (g z (EuclideanSpace.single i 1) u) • EuclideanSpace.single i 1 := by
  dsimp only [metricOp3D]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    coordProj3_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : g z (EuclideanSpace.single i 1) u =
      ∑ j : Fin 3, u j * g z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
    conv_lhs => rw [e3_basis_expand u]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hu, Finset.sum_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_smul]; ring_nf

theorem inner_metricOp3D_eq
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (metricOp3D g z u) w = g z u w := by
  rw [metricOp3D_apply, sum_inner]
  have hw : g z u w =
      ∑ i : Fin 3, w i * g z u (EuclideanSpace.single i 1) := by
    conv_lhs => rw [e3_basis_expand w]
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [hw]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_left, EuclideanSpace.inner_single_left, hsymm (EuclideanSpace.single i 1) u]
  simp [mul_comm]

theorem metricOp3D_isUnit
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v) :
    IsUnit (metricOp3D g z) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hinj : Function.Injective (metricOp3D g z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : g z v v = 0 := by rw [← inner_metricOp3D_eq hsymm, hv, inner_zero_left]
    have hle : c₀ * ‖v‖ ^ 2 ≤ 0 := (hlo v).trans_eq h0
    have hsq : ‖v‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hle hc₀
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩

/-- Pointwise operator inverse `(metricOp3D g z)⁻¹` via `Ring.inverse`. -/
noncomputable def metricOp3DInv
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  Ring.inverse (metricOp3D g z)

theorem metricOp3D_mul_inv_apply
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (v : EuclideanSpace ℝ (Fin 3)) :
    metricOp3D g z (metricOp3DInv g z v) = v := by
  have hu := metricOp3D_isUnit hc₀ hsymm hlo
  have h1 : metricOp3D g z * metricOp3DInv g z = 1 := Ring.mul_inverse_cancel _ hu
  simpa using congrArg (fun L => L v) h1

theorem metricOp3D_inv_mul_apply
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (v : EuclideanSpace ℝ (Fin 3)) :
    metricOp3DInv g z (metricOp3D g z v) = v := by
  have hu := metricOp3D_isUnit hc₀ hsymm hlo
  have h1 : metricOp3DInv g z * metricOp3D g z = 1 := Ring.inverse_mul_cancel _ hu
  simpa using congrArg (fun L => L v) h1

theorem metric_apply_inv_eq_inner
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    g z (metricOp3DInv g z u) w = inner ℝ u w := by
  rw [← inner_metricOp3D_eq hsymm, metricOp3D_mul_inv_apply hc₀ hsymm hlo]

theorem inner_metricOp3DInv_pos
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)} {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hlo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < inner ℝ v (metricOp3DInv g z v) := by
  have heq : inner ℝ v (metricOp3DInv g z v) = g z (metricOp3DInv g z v) (metricOp3DInv g z v) :=
    (metric_apply_inv_eq_inner hc₀ hsymm hlo v (metricOp3DInv g z v)).symm
  rw [heq]
  have hne : metricOp3DInv g z v ≠ 0 := by
    intro h0
    have h1 := metricOp3D_mul_inv_apply hc₀ hsymm hlo v
    rw [h0, map_zero] at h1
    exact hv h1.symm
  exact lt_of_lt_of_le (mul_pos hc₀ (sq_pos_of_pos (norm_pos_iff.2 hne)))
    (hlo (metricOp3DInv g z v))

/-- Explicit Fréchet derivative of `metricOp3D g` from `#1503`'s `Dg`. -/
noncomputable def metricOp3DDeriv
    (Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    (Dg z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).smulRight
      ((coordProj3 j).smulRight (EuclideanSpace.single i (1 : ℝ)))

theorem metricOp3D_hasFDerivWithinAt {R : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hg_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g p a b) (Dg z a b) (Metric.closedBall 0 R) z)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    HasFDerivWithinAt (metricOp3D g) (metricOp3DDeriv Dg z) (Metric.closedBall 0 R) z := by
  dsimp only [metricOp3D, metricOp3DDeriv]
  refine HasFDerivWithinAt.fun_sum fun i _ => HasFDerivWithinAt.fun_sum fun j _ => ?_
  exact (hg_d z hz (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).smul_const
    ((coordProj3 j).smulRight (EuclideanSpace.single i (1 : ℝ)))

theorem metricOp3DDeriv_continuousOn {R : ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hDg_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R)) :
    ContinuousOn (metricOp3DDeriv Dg) (Metric.closedBall 0 R) := by
  change ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) =>
    ∑ i : Fin 3, ∑ j : Fin 3,
      (Dg z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))).smulRight
        ((coordProj3 j).smulRight (EuclideanSpace.single i (1 : ℝ)))) (Metric.closedBall 0 R)
  refine clm_continuousOn_finset_sum Finset.univ fun i _ =>
    clm_continuousOn_finset_sum Finset.univ fun j _ =>
      clm_continuousOn_smulRight_const (hDg_c i j)
        ((coordProj3 j).smulRight (EuclideanSpace.single i (1 : ℝ)))

/-- Explicit Fréchet derivative of `metricOp3DInv g` via `hasFDerivAt_ringInverse`:
`D(G⁻¹)(z)(δz) = -(G⁻¹(z) ∘ DG(z)(δz) ∘ G⁻¹(z))`. -/
noncomputable def metricOp3DInvDeriv
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] (EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :=
  -((((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)) (metricOp3DInv g z)).comp
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))).flip (metricOp3DInv g z))).comp (metricOp3DDeriv Dg z)))

theorem metricOp3DInv_hasFDerivWithinAt {R c₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hc₀ : 0 < c₀)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g p a b) (Dg z a b) (Metric.closedBall 0 R) z)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) :
    HasFDerivWithinAt (metricOp3DInv g) (metricOp3DInvDeriv g Dg z) (Metric.closedBall 0 R) z := by
  have hu := metricOp3D_isUnit hc₀ (hg_symm z hz) (hg_lo z hz)
  have hinv := clm_ringInverse_hasFDerivAt (V := EuclideanSpace ℝ (Fin 3)) hu
  have hcomp := hinv.comp_hasFDerivWithinAt z (metricOp3D_hasFDerivWithinAt hg_d hz)
  have hfun : (Ring.inverse ∘ metricOp3D g) = metricOp3DInv g := rfl
  have hder :
      (-((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3)) (Ring.inverse (metricOp3D g z))).comp
        ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).flip (Ring.inverse (metricOp3D g z))))).comp
        (metricOp3DDeriv Dg z) = metricOp3DInvDeriv g Dg z := by
    simp only [metricOp3DInvDeriv, metricOp3DInv, ContinuousLinearMap.neg_comp]
  rw [hfun, hder] at hcomp
  exact hcomp

theorem metricOp3DInv_continuousOn {R c₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hc₀ : 0 < c₀)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R)) :
    ContinuousOn (metricOp3DInv g) (Metric.closedBall 0 R) := by
  have hG_c : ContinuousOn (metricOp3D g) (Metric.closedBall 0 R) := by
    change ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) =>
      ∑ i : Fin 3, ∑ j : Fin 3,
        (g z (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))) •
          ((coordProj3 j).smulRight (EuclideanSpace.single i (1 : ℝ)))) (Metric.closedBall 0 R)
    refine clm_continuousOn_finset_sum Finset.univ fun i _ =>
      clm_continuousOn_finset_sum Finset.univ fun j _ => ?_
    exact ((hg_c.clm_apply continuousOn_const).clm_apply continuousOn_const).smul
      continuousOn_const
  intro z hz
  have hu := metricOp3D_isUnit hc₀ (hg_symm z hz) (hg_lo z hz)
  have hinv_c := clm_ringInverse_continuousAt (V := EuclideanSpace ℝ (Fin 3)) hu
  exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse) (f := metricOp3D g)
    hinv_c (hG_c z hz)

theorem metricOp3DInvDeriv_continuousOn {R c₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hc₀ : 0 < c₀)
    (hg_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g z a b = g z b a)
    (hg_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g z v v)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hDg_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R)) :
    ContinuousOn (metricOp3DInvDeriv g Dg) (Metric.closedBall 0 R) :=
  clm_invDeriv_continuousOn (V := EuclideanSpace ℝ (Fin 3))
    (metricOp3DInv_continuousOn hc₀ hg_symm hg_lo hg_c)
    (metricOp3DDeriv_continuousOn hDg_c)

/-- **Closed-Form Boundary-Normal Target Vector `p(x)` for Arbitrary SPD Metrics `g₁, g₂`:**
At `x ∈ S²_R` (with unit outward normal `ν = R⁻¹ • x`),
`p(x) = ν - α₂⁻¹ • G₂(x)⁻¹ ν + (√(α₁ * α₂))⁻¹ • G₁(x)⁻¹ ν`,
where `α_i = ⟨ν, G_i(x)⁻¹ ν⟩ > 0`. Whenever `g₁ x = g₂ x` tangentially on `T_x S²_R`, the
boundary Jacobian `L(v) = v + ⟨ν, v⟩ • (p(x) - ν)` pulls `g₁ x` back to `g₂ x` on ALL 6
components of `ℝ³ × ℝ³`! -/
noncomputable def boundaryNormalTarget3D
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let ν : EuclideanSpace ℝ (Fin 3) := R⁻¹ • x
  let q₁ : EuclideanSpace ℝ (Fin 3) := metricOp3DInv g₁ x ν
  let q₂ : EuclideanSpace ℝ (Fin 3) := metricOp3DInv g₂ x ν
  let α₁ : ℝ := inner ℝ ν q₁
  let α₂ : ℝ := inner ℝ ν q₂
  ν - α₂⁻¹ • q₂ + (√(α₁ * α₂))⁻¹ • q₁

/-- Boundary-normal displacement vector `w(x) = p(x) - R⁻¹ • x` at `x ∈ S²_R`. -/
noncomputable def boundaryNormalDisp3D
    (g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  boundaryNormalTarget3D g₁ g₂ R x - R⁻¹ • x

/-- **Exact 6-Component Algebraic Boundary-Normal Matching Theorem:**
For ANY two symmetric uniformly coercive metrics `g₁, g₂` at `x ∈ S²_R` agreeing tangentially on
`T_x S²_R`, the rank-one normal adjustment `L v = v + ⟨R⁻¹ • x, v⟩ • boundaryNormalDisp3D g₁ g₂ R x`
satisfies `g₁ x (L u) (L w) = g₂ x u w` for ALL `u, w ∈ ℝ³`! -/
theorem boundaryNormalTarget3D_matches_metric
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hR : 0 < R) (hc₀ : 0 < c₀) (hx : ‖x‖ = R)
    (hg₁_symm : ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ x a b = g₁ x b a)
    (hg₂_symm : ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ x a b = g₂ x b a)
    (hg₁_lo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ x v v)
    (hg₂_lo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ x v v)
    (htan : ∀ u w : EuclideanSpace ℝ (Fin 3),
      inner ℝ u x = 0 → inner ℝ w x = 0 → g₁ x u w = g₂ x u w)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    let ν := R⁻¹ • x
    let L : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun v => v + inner ℝ ν v • boundaryNormalDisp3D g₁ g₂ R x
    g₁ x (L u) (L w) = g₂ x u w := by
  dsimp only
  set ν : EuclideanSpace ℝ (Fin 3) := R⁻¹ • x
  have hν_norm : ‖ν‖ = 1 := by
    dsimp only [ν]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), hx, inv_mul_cancel₀ hR.ne']
  have hν_ne : ν ≠ 0 := norm_ne_zero_iff.1 (by rw [hν_norm]; exact one_ne_zero)
  have hν_inner : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν_norm, one_pow]
  set q₁ := metricOp3DInv g₁ x ν
  set q₂ := metricOp3DInv g₂ x ν
  set α₁ := inner ℝ ν q₁
  set α₂ := inner ℝ ν q₂
  have hα₁_pos : 0 < α₁ := inner_metricOp3DInv_pos hc₀ hg₁_symm hg₁_lo hν_ne
  have hα₂_pos : 0 < α₂ := inner_metricOp3DInv_pos hc₀ hg₂_symm hg₂_lo hν_ne
  set τ₂ : EuclideanSpace ℝ (Fin 3) := ν - α₂⁻¹ • q₂
  set p : EuclideanSpace ℝ (Fin 3) := τ₂ + (√(α₁ * α₂))⁻¹ • q₁
  have hp_eq : boundaryNormalTarget3D g₁ g₂ R x = p := rfl
  have hτ₂_orth_ν : inner ℝ τ₂ ν = 0 := by
    rw [show τ₂ = ν - α₂⁻¹ • q₂ from rfl, inner_sub_left, hν_inner,
      real_inner_smul_left q₂ ν α₂⁻¹, real_inner_comm ν q₂]
    change 1 - α₂⁻¹ * α₂ = 0
    rw [inv_mul_cancel₀ hα₂_pos.ne', sub_self]
  have hτ₂_orth_x : inner ℝ τ₂ x = 0 := by
    have hx_eq : x = R • ν := by dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    rw [hx_eq, real_inner_smul_right, hτ₂_orth_ν, mul_zero]
  have htan_ν : ∀ a b : EuclideanSpace ℝ (Fin 3),
      inner ℝ a ν = 0 → inner ℝ b ν = 0 → g₁ x a b = g₂ x a b := fun a b ha hb => by
    have hx_eq : x = R • ν := by dsimp only [ν]; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    exact htan a b (by rw [hx_eq, real_inner_smul_right, ha, mul_zero])
      (by rw [hx_eq, real_inner_smul_right, hb, mul_zero])
  have hq₁_orth : ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z ν = 0 → g₁ x q₁ z = 0 := fun z hz => by
    rw [metric_apply_inv_eq_inner hc₀ hg₁_symm hg₁_lo, real_inner_comm, hz]
  have hq₂_orth : ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z ν = 0 → g₂ x q₂ z = 0 := fun z hz => by
    rw [metric_apply_inv_eq_inner hc₀ hg₂_symm hg₂_lo, real_inner_comm, hz]
  have hp_tan : ∀ z : EuclideanSpace ℝ (Fin 3), inner ℝ z ν = 0 → g₁ x p z = g₂ x ν z :=
    fun z hz => by
      dsimp only [p]
      rw [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hq₁_orth z hz, mul_zero, add_zero,
        htan_ν τ₂ z hτ₂_orth_ν hz]
      have hsub : g₂ x τ₂ z = g₂ x ν z - α₂⁻¹ * g₂ x q₂ z := by
        rw [show τ₂ = ν - α₂⁻¹ • q₂ from rfl, map_sub, sub_apply,
          map_smul (g₂ x) α₂⁻¹ q₂, smul_apply, smul_eq_mul]
      rw [hsub, hq₂_orth z hz, mul_zero, sub_zero]
  have hp_self : g₁ x p p = g₂ x ν ν := by
    have h1 : g₁ x p p = g₁ x τ₂ τ₂ + (√(α₁ * α₂))⁻¹ ^ 2 * g₁ x q₁ q₁ := by
      dsimp only [p]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [hg₁_symm τ₂ q₁, hq₁_orth τ₂ hτ₂_orth_ν]
      ring
    have hq₁_sq : g₁ x q₁ q₁ = α₁ := metric_apply_inv_eq_inner hc₀ hg₁_symm hg₁_lo ν q₁
    have hq₂_sq : g₂ x q₂ q₂ = α₂ := metric_apply_inv_eq_inner hc₀ hg₂_symm hg₂_lo ν q₂
    have h2 : g₂ x ν ν = g₂ x τ₂ τ₂ + α₂⁻¹ := by
      have hν_decomp : ν = τ₂ + α₂⁻¹ • q₂ := by dsimp only [τ₂]; abel
      conv_lhs => rw [hν_decomp]
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
      rw [hg₂_symm τ₂ q₂, hq₂_orth τ₂ hτ₂_orth_ν, hq₂_sq]
      field_simp [hα₂_pos.ne']; ring
    rw [h1, h2, htan_ν τ₂ τ₂ hτ₂_orth_ν hτ₂_orth_ν, hq₁_sq, inv_pow,
      Real.sq_sqrt (mul_pos hα₁_pos hα₂_pos).le]
    field_simp [hα₁_pos.ne', hα₂_pos.ne']
  -- Orthogonal decomposition `u = c₁ • ν + uT`, `w = c₂ • ν + wT`
  set c₁ := inner ℝ ν u
  set c₂ := inner ℝ ν w
  set uT := u - c₁ • ν
  set wT := w - c₂ • ν
  have huT : inner ℝ uT ν = 0 := by
    dsimp only [uT, c₁]
    rw [inner_sub_left, real_inner_smul_left, hν_inner, mul_one, real_inner_comm, sub_self]
  have hwT : inner ℝ wT ν = 0 := by
    dsimp only [wT, c₂]
    rw [inner_sub_left, real_inner_smul_left, hν_inner, mul_one, real_inner_comm, sub_self]
  have hLu : u + c₁ • boundaryNormalDisp3D g₁ g₂ R x = uT + c₁ • p := by
    rw [show boundaryNormalDisp3D g₁ g₂ R x = p - ν from rfl,
      show uT = u - c₁ • ν from rfl, smul_sub]
    abel
  have hLw : w + c₂ • boundaryNormalDisp3D g₁ g₂ R x = wT + c₂ • p := by
    rw [show boundaryNormalDisp3D g₁ g₂ R x = p - ν from rfl,
      show wT = w - c₂ • ν from rfl, smul_sub]
    abel
  have hu_dec : u = uT + c₁ • ν := by dsimp only [uT]; abel
  have hw_dec : w = wT + c₂ • ν := by dsimp only [wT]; abel
  rw [hLu, hLw]
  conv_rhs => rw [hu_dec, hw_dec]
  simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul]
  rw [htan_ν uT wT huT hwT, hp_tan wT hwT, hg₁_symm uT p, hp_tan uT huT, hg₂_symm ν uT, hp_self]

/-! ## Section 3: Boundary-Normal Gauge Construction under `hdisp` & Fusion with `NC-1` -/

private lemma radialProjSphere_hasFDerivAt {R : ℝ} {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => R • (‖p‖⁻¹ • p))
      (R • (‖z‖⁻¹ • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
        (innerSL ℝ (‖z‖⁻¹ • z)).smulRight (‖z‖⁻¹ • z)))) z :=
  (hasFDerivAt_unitDir hz).const_smul R

private lemma boundaryNormalDisp3D_shell_c1
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ Dg₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ z v v)
    (hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) (Metric.closedBall 0 R) z)
    (hg₂_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₂ p a b) (Dg₂ z a b) (Metric.closedBall 0 R) z)
    (hDg₁_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₁ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R))
    (hDg₂_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R)) :
    let wExt : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
      fun z => boundaryNormalDisp3D g₁ g₂ R (R • (‖z‖⁻¹ • z))
    ∃ DwExt : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ outerShell3D (R / 2) R,
        HasFDerivWithinAt wExt (DwExt z) (Metric.closedBall 0 R) z) ∧
      ContinuousOn DwExt (outerShell3D (R / 2) R) := by
  dsimp only
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B := Metric.closedBall (0 : E3) R
  let Ω := outerShell3D (R / 2) R
  let ω : E3 → E3 := fun z => ‖z‖⁻¹ • z
  let dω : E3 → E3 →L[ℝ] E3 := fun z =>
    ‖z‖⁻¹ • (ContinuousLinearMap.id ℝ E3 - (innerSL ℝ (ω z)).smulRight (ω z))
  let projS : E3 → E3 := fun z => R • ω z
  let dprojS : E3 → E3 →L[ℝ] E3 := fun z => R • dω z
  have hω_ne : ∀ z ∈ Ω, z ≠ 0 := fun z hz =>
    norm_pos_iff.1 (lt_of_lt_of_le (half_pos hR) hz.1)
  have hω_norm : ∀ z ∈ Ω, ‖ω z‖ = 1 := fun z hz => by
    have hp : 0 < ‖z‖ := norm_pos_iff.2 (hω_ne z hz)
    simp only [ω, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hp.le), inv_mul_cancel₀ hp.ne']
  have hproj_maps : MapsTo projS Ω B := fun z hz => by
    simp only [B, Metric.mem_closedBall, dist_zero_right, projS, norm_smul,
      Real.norm_of_nonneg hR.le, hω_norm z hz, mul_one, le_rfl]
  have hproj_ball_maps : MapsTo projS (B \ {0}) B := fun z hz => by
    have hp : 0 < ‖z‖ := norm_pos_iff.2 hz.2
    simp only [B, Metric.mem_closedBall, dist_zero_right, projS, ω, norm_smul,
      Real.norm_of_nonneg hR.le, Real.norm_of_nonneg (inv_nonneg.2 hp.le),
      inv_mul_cancel₀ hp.ne', mul_one, le_rfl]
  have hω_c : ContinuousOn ω Ω :=
    (continuous_norm.continuousOn.inv₀
      fun z hz => (norm_pos_iff.2 (hω_ne z hz)).ne').smul continuousOn_id
  have hproj_c : ContinuousOn projS Ω := (continuousOn_const (c := R)).smul hω_c
  have hdω_c : ContinuousOn dω Ω := by
    let invN : E3 → ℝ := fun z => ‖z‖⁻¹
    have hinvN : ContinuousOn invN Ω :=
      continuous_norm.continuousOn.inv₀ fun z hz => (norm_pos_iff.2 (hω_ne z hz)).ne'
    have hproj : ContinuousOn (fun z => (innerSL ℝ (ω z)).smulRight (ω z)) Ω :=
      (((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp_continuousOn
        ((innerSL ℝ).continuous.comp_continuousOn hω_c)).clm_apply hω_c)
    exact hinvN.smul (continuousOn_const.sub hproj)
  have hdproj_c : ContinuousOn dprojS Ω := (continuousOn_const (c := R)).smul hdω_c
  -- Differentiability & continuity of `Gᵢ⁻¹ ∘ projS` on `Ω` within `B`
  let Gi1 : E3 → E3 →L[ℝ] E3 := fun z => metricOp3DInv g₁ (projS z)
  let Gi2 : E3 → E3 →L[ℝ] E3 := fun z => metricOp3DInv g₂ (projS z)
  let DGi1 : E3 → E3 →L[ℝ] (E3 →L[ℝ] E3) := fun z =>
    (metricOp3DInvDeriv g₁ Dg₁ (projS z)).comp (dprojS z)
  let DGi2 : E3 → E3 →L[ℝ] (E3 →L[ℝ] E3) := fun z =>
    (metricOp3DInvDeriv g₂ Dg₂ (projS z)).comp (dprojS z)
  have hB_sdiff : ∀ z ∈ Ω, B \ {0} ∈ 𝓝[B] z := fun z hz =>
    Filter.mem_of_superset
      (Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_ne.mem_nhds (hω_ne z hz))))
      fun p hp => ⟨hp.1, hp.2⟩
  have hGi1_d : ∀ z ∈ Ω, HasFDerivWithinAt Gi1 (DGi1 z) B z := fun z hz =>
    ((metricOp3DInv_hasFDerivWithinAt hc₀ hg₁_symm hg₁_lo hg₁_d (hproj_maps hz)).comp
      z ((radialProjSphere_hasFDerivAt (hω_ne z hz)).hasFDerivWithinAt (s := B \ {0}))
      hproj_ball_maps).mono_of_mem_nhdsWithin (hB_sdiff z hz)
  have hGi2_d : ∀ z ∈ Ω, HasFDerivWithinAt Gi2 (DGi2 z) B z := fun z hz =>
    ((metricOp3DInv_hasFDerivWithinAt hc₀ hg₂_symm hg₂_lo hg₂_d (hproj_maps hz)).comp
      z ((radialProjSphere_hasFDerivAt (hω_ne z hz)).hasFDerivWithinAt (s := B \ {0}))
      hproj_ball_maps).mono_of_mem_nhdsWithin (hB_sdiff z hz)
  have hGi1_c : ContinuousOn Gi1 Ω :=
    (metricOp3DInv_continuousOn hc₀ hg₁_symm hg₁_lo hg₁_c).comp hproj_c hproj_maps
  have hGi2_c : ContinuousOn Gi2 Ω :=
    (metricOp3DInv_continuousOn hc₀ hg₂_symm hg₂_lo hg₂_c).comp hproj_c hproj_maps
  have hDGi1_c : ContinuousOn DGi1 Ω :=
    ((metricOp3DInvDeriv_continuousOn hc₀ hg₁_symm hg₁_lo hg₁_c hDg₁_c).comp hproj_c
      hproj_maps).clm_comp hdproj_c
  have hDGi2_c : ContinuousOn DGi2 Ω :=
    ((metricOp3DInvDeriv_continuousOn hc₀ hg₂_symm hg₂_lo hg₂_c hDg₂_c).comp hproj_c
      hproj_maps).clm_comp hdproj_c
  -- `qᵢ(z) = Gᵢ(projS z)⁻¹ (ω z)` and `αᵢ(z) = ⟨ω z, qᵢ(z)⟩`
  let q₁ : E3 → E3 := fun z => Gi1 z (ω z)
  let q₂ : E3 → E3 := fun z => Gi2 z (ω z)
  let Dq₁ : E3 → E3 →L[ℝ] E3 := fun z => (Gi1 z).comp (dω z) + (DGi1 z).flip (ω z)
  let Dq₂ : E3 → E3 →L[ℝ] E3 := fun z => (Gi2 z).comp (dω z) + (DGi2 z).flip (ω z)
  have hq₁_d : ∀ z ∈ Ω, HasFDerivWithinAt q₁ (Dq₁ z) B z := fun z hz =>
    (hGi1_d z hz).clm_apply (hasFDerivAt_unitDir (hω_ne z hz)).hasFDerivWithinAt
  have hq₂_d : ∀ z ∈ Ω, HasFDerivWithinAt q₂ (Dq₂ z) B z := fun z hz =>
    (hGi2_d z hz).clm_apply (hasFDerivAt_unitDir (hω_ne z hz)).hasFDerivWithinAt
  have hq₁_c : ContinuousOn q₁ Ω := hGi1_c.clm_apply hω_c
  have hq₂_c : ContinuousOn q₂ Ω := hGi2_c.clm_apply hω_c
  have hDq₁_c : ContinuousOn Dq₁ Ω :=
    clm_continuousOn_add (hGi1_c.clm_comp hdω_c) (clm_continuousOn_flip_apply hDGi1_c hω_c)
  have hDq₂_c : ContinuousOn Dq₂ Ω :=
    clm_continuousOn_add (hGi2_c.clm_comp hdω_c) (clm_continuousOn_flip_apply hDGi2_c hω_c)
  let α₁ : E3 → ℝ := fun z => inner ℝ (ω z) (q₁ z)
  let α₂ : E3 → ℝ := fun z => inner ℝ (ω z) (q₂ z)
  let Dα₁ : E3 → E3 →L[ℝ] ℝ := fun z =>
    (innerSL ℝ (q₁ z)).comp (dω z) + (innerSL ℝ (ω z)).comp (Dq₁ z)
  let Dα₂ : E3 → E3 →L[ℝ] ℝ := fun z =>
    (innerSL ℝ (q₂ z)).comp (dω z) + (innerSL ℝ (ω z)).comp (Dq₂ z)
  have hα₁_pos : ∀ z ∈ Ω, 0 < α₁ z := fun z hz =>
    inner_metricOp3DInv_pos hc₀ (hg₁_symm _ (hproj_maps hz)) (hg₁_lo _ (hproj_maps hz))
      (norm_ne_zero_iff.1 (by rw [hω_norm z hz]; exact one_ne_zero))
  have hα₂_pos : ∀ z ∈ Ω, 0 < α₂ z := fun z hz =>
    inner_metricOp3DInv_pos hc₀ (hg₂_symm _ (hproj_maps hz)) (hg₂_lo _ (hproj_maps hz))
      (norm_ne_zero_iff.1 (by rw [hω_norm z hz]; exact one_ne_zero))
  have hα₁_d : ∀ z ∈ Ω, HasFDerivWithinAt α₁ (Dα₁ z) B z := fun z hz => by
    have h := (hasFDerivAt_unitDir (hω_ne z hz)).hasFDerivWithinAt.inner ℝ (hq₁_d z hz)
    convert h using 1
    ext v
    simp only [Dα₁, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, dω, ω]
    rw [real_inner_comm _ (q₁ z)]
    ring
  have hα₂_d : ∀ z ∈ Ω, HasFDerivWithinAt α₂ (Dα₂ z) B z := fun z hz => by
    have h := (hasFDerivAt_unitDir (hω_ne z hz)).hasFDerivWithinAt.inner ℝ (hq₂_d z hz)
    convert h using 1
    ext v
    simp only [Dα₂, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, dω, ω]
    rw [real_inner_comm _ (q₂ z)]
    ring
  have hα₁_c : ContinuousOn α₁ Ω := hω_c.inner hq₁_c
  have hα₂_c : ContinuousOn α₂ Ω := hω_c.inner hq₂_c
  have hDα₁_c : ContinuousOn Dα₁ Ω :=
    clm_continuousOn_add
      (((innerSL ℝ).continuous.comp_continuousOn hq₁_c).clm_comp hdω_c)
      (((innerSL ℝ).continuous.comp_continuousOn hω_c).clm_comp hDq₁_c)
  have hDα₂_c : ContinuousOn Dα₂ Ω :=
    clm_continuousOn_add
      (((innerSL ℝ).continuous.comp_continuousOn hq₂_c).clm_comp hdω_c)
      (((innerSL ℝ).continuous.comp_continuousOn hω_c).clm_comp hDq₂_c)
  -- Scalar coefficients `s₂ = -(α₂⁻¹)` and `s₁ = (√(α₁ * α₂))⁻¹`
  let s₂ : E3 → ℝ := fun z => -(α₂ z)⁻¹
  let Ds₂ : E3 → E3 →L[ℝ] ℝ := fun z => ((α₂ z) ^ 2)⁻¹ • Dα₂ z
  have hs₂_d : ∀ z ∈ Ω, HasFDerivWithinAt s₂ (Ds₂ z) B z := fun z hz => by
    have h := ((hasDerivAt_inv (hα₂_pos z hz).ne').comp_hasFDerivWithinAt z (hα₂_d z hz)).neg
    have hd : -((-(α₂ z ^ 2)⁻¹) • Dα₂ z) = Ds₂ z := by
      ext v; simp only [Ds₂, neg_apply, smul_apply, smul_eq_mul]; ring
    rwa [hd] at h
  have hs₂_c : ContinuousOn s₂ Ω := (hα₂_c.inv₀ fun z hz => (hα₂_pos z hz).ne').neg
  have hDs₂_c : ContinuousOn Ds₂ Ω :=
    clm_continuousOn_smul
      ((hα₂_c.pow 2).inv₀ fun z hz => (sq_pos_of_pos (hα₂_pos z hz)).ne') hDα₂_c
  let pα : E3 → ℝ := fun z => α₁ z * α₂ z
  let Dpα : E3 → E3 →L[ℝ] ℝ := fun z => α₁ z • Dα₂ z + α₂ z • Dα₁ z
  have hpα_pos : ∀ z ∈ Ω, 0 < pα z := fun z hz => mul_pos (hα₁_pos z hz) (hα₂_pos z hz)
  have hpα_d : ∀ z ∈ Ω, HasFDerivWithinAt pα (Dpα z) B z := fun z hz =>
    (hα₁_d z hz).mul (hα₂_d z hz)
  have hpα_c : ContinuousOn pα Ω := hα₁_c.mul hα₂_c
  have hDpα_c : ContinuousOn Dpα Ω :=
    clm_continuousOn_add (clm_continuousOn_smul hα₁_c hDα₂_c) (clm_continuousOn_smul hα₂_c hDα₁_c)
  let s₁ : E3 → ℝ := fun z => (√(pα z))⁻¹
  let Ds₁ : E3 → E3 →L[ℝ] ℝ := fun z => (-(1 / (2 * pα z * √(pα z)))) • Dpα z
  have hs₁_d : ∀ z ∈ Ω, HasFDerivWithinAt s₁ (Ds₁ z) B z := fun z hz => by
    have hpos := hpα_pos z hz
    have hrt : HasDerivAt (fun t : ℝ => (√t)⁻¹) (-(1 / (2 * pα z * √(pα z)))) (pα z) := by
      have h0 := (Real.hasDerivAt_sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne'
      convert h0 using 1
      have hsq : √(pα z) ^ 2 = pα z := Real.sq_sqrt hpos.le
      have hrt_ne : √(pα z) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
      field_simp [hpos.ne', hrt_ne]; rw [hsq]
    exact hrt.comp_hasFDerivWithinAt z (hpα_d z hz)
  have hs₁_c : ContinuousOn s₁ Ω :=
    (Real.continuous_sqrt.comp_continuousOn hpα_c).inv₀
      fun z hz => (Real.sqrt_pos.2 (hpα_pos z hz)).ne'
  have hDs₁_c : ContinuousOn Ds₁ Ω := by
    have hden_c : ContinuousOn (fun z => 2 * pα z * √(pα z)) Ω :=
      (continuousOn_const.mul hpα_c).mul (Real.continuous_sqrt.comp_continuousOn hpα_c)
    have hcoef_c : ContinuousOn (fun z => -(1 / (2 * pα z * √(pα z)))) Ω :=
      (continuousOn_const.div hden_c fun z hz =>
        mul_ne_zero (mul_ne_zero two_ne_zero (hpα_pos z hz).ne')
          (Real.sqrt_pos.2 (hpα_pos z hz)).ne').neg
    exact clm_continuousOn_smul hcoef_c hDpα_c
  -- Assemble `wExt(z) = s₂(z) • q₂(z) + s₁(z) • q₁(z)`
  let DwExt : E3 → E3 →L[ℝ] E3 := fun z =>
    (s₂ z • Dq₂ z + (Ds₂ z).smulRight (q₂ z)) + (s₁ z • Dq₁ z + (Ds₁ z).smulRight (q₁ z))
  have hw_eq : (fun z => boundaryNormalDisp3D g₁ g₂ R (projS z)) =
      fun z => s₂ z • q₂ z + s₁ z • q₁ z := by
    funext z
    have hν : R⁻¹ • projS z = ω z := by
      dsimp only [projS]; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    simp only [boundaryNormalDisp3D, boundaryNormalTarget3D, hν, s₂, s₁, pα, α₁, α₂, q₁, q₂,
      Gi1, Gi2, neg_smul]
    abel
  refine ⟨DwExt, fun z hz => ?_, ?_⟩
  · rw [hw_eq]
    exact ((hs₂_d z hz).smul (hq₂_d z hz)).add ((hs₁_d z hz).smul (hq₁_d z hz))
  · exact clm_continuousOn_add
      (clm_continuousOn_add (clm_continuousOn_smul hs₂_c hDq₂_c)
        (clm_continuousOn_smulRight hDs₂_c hq₂_c))
      (clm_continuousOn_add (clm_continuousOn_smul hs₁_c hDq₁_c)
        (clm_continuousOn_smulRight hDs₁_c hq₁_c))

/-- **CROWN JEWEL 2A — Boundary-Normal Gauge Diffeomorphism under the Displacement Bound `hdisp`:**
For ANY two `C¹` symmetric uniformly coercive 6-component SPD metrics `(g₁, Dg₁)` and `(g₂, Dg₂)`
on `Metric.closedBall 0 R` agreeing tangentially on `S²_R` (`g₁ x u w = g₂ x u w` on `T_x S²_R`)
with moderate boundary-normal displacement `‖boundaryNormalDisp3D g₁ g₂ R x‖ ≤ 1 / 2` (and
**ARBITRARILY LARGE** derivatives `Dg₁, Dg₂`!):
There exists an explicit collar width `0 < δ ≤ R / 2` and a global `C¹` diffeomorphism `(ψ, Dψ)`
of `Metric.closedBall 0 R` fixing `Metric.sphere 0 R` AND fixing the entire interior core
`Metric.closedBall 0 (R - δ)` pointwise such that:
1. `riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = riemBdryDist g₁ R x y` for ALL `x, y ∈ S²_R`,
2. **`pullbackMetric ψ Dψ g₁ x u w = g₂ x u w` for ALL `x ∈ S²_R` and ALL `u, w ∈ ℝ³`** (full
   6-component boundary metric equality, discharging boundary-normal gauge)! -/
theorem exists_boundary_normal_gauge_diffeo_3D
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ Dg₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ z v v)
    (hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) (Metric.closedBall 0 R) z)
    (hg₂_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₂ p a b) (Dg₂ z a b) (Metric.closedBall 0 R) z)
    (hDg₁_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₁ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R))
    (hDg₂_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R))
    (htan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        inner ℝ u x = 0 → inner ℝ w x = 0 → g₁ x u w = g₂ x u w)
    (hdisp : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖boundaryNormalDisp3D g₁ g₂ R x‖ ≤ 1 / 2) :
    ∃ (δ : ℝ) (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ DψInv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ R / 2 ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        ψInv y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z) ∧
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        HasFDerivWithinAt ψInv (DψInv y) (Metric.closedBall 0 R) y) ∧
      ContinuousOn Dψ (Metric.closedBall 0 R) ∧
      ContinuousOn DψInv (Metric.closedBall 0 R) ∧
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ψ (ψInv y) = y) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ψInv (ψ z) = z) ∧
      (∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
        (Dψ (ψInv y)).comp (DψInv y) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R - δ), ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = riemBdryDist g₁ R x y) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          pullbackMetric ψ Dψ g₁ x u w = g₂ x u w) := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B := Metric.closedBall (0 : E3) R
  let Ω := outerShell3D (R / 2) R
  let wExt : E3 → E3 := fun z => boundaryNormalDisp3D g₁ g₂ R (R • (‖z‖⁻¹ • z))
  obtain ⟨DwExt, hw_d, hDw_c⟩ := boundaryNormalDisp3D_shell_c1 hR hc₀ hg₁_symm hg₂_symm hg₁_lo
    hg₂_lo hg₁_c hg₂_c hg₁_d hg₂_d hDg₁_c hDg₂_c
  have hΩ_closed : IsClosed Ω :=
    (isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)
  have hΩ_cpt : IsCompact Ω :=
    (isCompact_closedBall (0 : E3) R).of_isClosed_subset hΩ_closed
      fun z hz => by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2
  obtain ⟨M_Dw, hM_Dw⟩ := hΩ_cpt.exists_bound_of_continuousOn hDw_c
  let M_pos : ℝ := max 0 M_Dw
  have hM_nn : 0 ≤ M_pos := le_max_left _ _
  have hDw_bd : ∀ z ∈ Ω, ‖DwExt z‖ ≤ M_pos := fun z hz => (hM_Dw z hz).trans (le_max_right _ _)
  let δ : ℝ := min (R / 2) (1 / (4 * (M_pos + 1)))
  have hδ_pos : 0 < δ := lt_min (half_pos hR) (by positivity)
  have hδ_le_half : δ ≤ R / 2 := min_le_left _ _
  have hδ_M : δ * M_pos ≤ 1 / 4 := by
    have h1 : δ ≤ 1 / (4 * (M_pos + 1)) := min_le_right _ _
    have h2 : δ * M_pos ≤ (1 / (4 * (M_pos + 1))) * M_pos :=
      mul_le_mul_of_nonneg_right h1 hM_nn
    have h3 : (1 / (4 * (M_pos + 1))) * M_pos ≤ 1 / 4 := by
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact h2.trans h3
  let φ : ℝ → ℝ := cubicCollarCutoff R δ
  let φ' : ℝ → ℝ := cubicCollarCutoffDeriv R δ
  let F : E3 → E3 := fun z => φ ‖z‖ • wExt z
  let DF : E3 → E3 →L[ℝ] E3 := fun z =>
    if ‖z‖ ≤ R - δ then 0 else
      (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z) + φ ‖z‖ • DwExt z
  have hF_zero_core : ∀ z : E3, ‖z‖ ≤ R - δ → F z = 0 := fun z hz => by
    simp only [F, φ, cubicCollarCutoff_zero_of_le hz, zero_smul]
  have hF_bdry : ∀ x ∈ Metric.sphere (0 : E3) R, F x = 0 := fun x hx => by
    have hxR : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    simp only [F, φ, hxR, cubicCollarCutoff_at_R hδ_pos, zero_smul]
  have hF_d : ∀ z ∈ B, HasFDerivWithinAt F (DF z) B z := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (R - δ) with hlt | heq | hgt
    · have hDF0 : DF z = 0 := by simp [DF, hlt.le]
      rw [hDF0]
      have hopen : {p : E3 | ‖p‖ < R - δ} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (hasFDerivWithinAt_const (0 : E3) z B).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => hF_zero_core p (le_of_lt hp))
        (hF_zero_core z hlt.le)
    · have hDF0 : DF z = 0 := by simp [DF, heq.le]
      have hz_Ω : z ∈ Ω := ⟨by linarith, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hφ_d : HasFDerivWithinAt (fun p : E3 => φ ‖p‖) (0 : E3 →L[ℝ] ℝ) B z := by
        have h1 := (cubicCollarCutoff_hasDerivAt (R := R) hδ_pos ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)
        rw [cubicCollarCutoffDeriv_zero_of_le heq.le, zero_smul] at h1
        exact h1.hasFDerivWithinAt
      have hsm := hφ_d.smul (hw_d z hz_Ω)
      dsimp only [φ] at hsm
      rw [cubicCollarCutoff_zero_of_le heq.le, zero_smul, ContinuousLinearMap.zero_smulRight,
        add_zero] at hsm
      rw [hDF0]; exact hsm
    · have hDF_eq : DF z =
          (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z) + φ ‖z‖ • DwExt z := by
        simp [DF, not_le.2 hgt]
      have hz_Ω : z ∈ Ω := ⟨by linarith, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hφ_d : HasFDerivWithinAt (fun p : E3 => φ ‖p‖)
          (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)) B z :=
        ((cubicCollarCutoff_hasDerivAt (R := R) hδ_pos ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)).hasFDerivWithinAt
      have hsm := hφ_d.smul (hw_d z hz_Ω)
      rw [hDF_eq, add_comm]
      exact hsm
  have hDF_c : ContinuousOn DF B := by
    have hw_c : ContinuousOn wExt Ω := fun z hz => (hw_d z hz).continuousWithinAt.mono
      fun p hp => by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.2
    have hω_c : ContinuousOn (fun z : E3 => ‖z‖⁻¹ • z) Ω :=
      (continuous_norm.continuousOn.inv₀
        fun z (hz : z ∈ Ω) => (lt_of_lt_of_le (half_pos hR) hz.1).ne').smul continuousOn_id
    have hφ_c : Continuous (fun z : E3 => φ ‖z‖) :=
      (continuous_iff_continuousAt.2 fun r =>
        (cubicCollarCutoff_hasDerivAt (R := R) hδ_pos r).continuousAt).comp continuous_norm
    have hφ'_c : Continuous (fun z : E3 => φ' ‖z‖) :=
      (cubicCollarCutoffDeriv_continuous (R := R) hδ_pos).comp continuous_norm
    let Dpos : E3 → E3 →L[ℝ] E3 := fun z =>
      (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z) + φ ‖z‖ • DwExt z
    have hDpos_c : ContinuousOn Dpos Ω := by
      have h1 : ContinuousOn (fun z : E3 => φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)) Ω :=
        hφ'_c.continuousOn.smul ((innerSL ℝ).continuous.comp_continuousOn hω_c)
      have h2 : ContinuousOn (fun z : E3 => (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z))
          Ω :=
        ((ContinuousLinearMap.smulRightL ℝ E3 E3).continuous.comp_continuousOn h1).clm_apply hw_c
      exact h2.add (hφ_c.continuousOn.smul hDw_c)
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (R - δ) with hlt | heq | hgt
    · have hopen : {p : E3 | ‖p‖ < R - δ} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (continuousWithinAt_const (b := (0 : E3 →L[ℝ] E3))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => by simp [DF, le_of_lt (show ‖p‖ < R - δ from hp)])
        (by simp [DF, hlt.le])
    · have hz_Ω : z ∈ Ω := ⟨by linarith, hzR⟩
      have hDpos0 : Dpos z = 0 := by
        ext v
        simp [Dpos, φ, φ', heq, cubicCollarCutoffDeriv_zero_of_le le_rfl,
          cubicCollarCutoff_zero_of_le le_rfl]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨η, hη, h⟩ := Metric.continuousWithinAt_iff.1 (hDpos_c z hz_Ω) ε hε
      refine ⟨min η (δ / 2), lt_min hη (half_pos hδ_pos), fun p hp hdp => ?_⟩
      have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
      have hDFz : DF z = 0 := by simp [DF, heq.le]
      rw [hDFz]
      by_cases hle : ‖p‖ ≤ R - δ
      · rw [show DF p = 0 by simp [DF, hle], dist_self]; exact hε
      · push Not at hle
        have hp_Ω : p ∈ Ω := ⟨by linarith, hpR⟩
        have hDFp : DF p = Dpos p := by simp [DF, Dpos, not_le.2 hle]
        rw [hDFp, ← hDpos0]
        exact h hp_Ω (hdp.trans_le (min_le_left _ _))
    · have hz_Ω : z ∈ Ω := ⟨by linarith, hzR⟩
      have hopen : {p : E3 | R - δ < ‖p‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      have hcont_at : ContinuousWithinAt Dpos B z := by
        have hsub : 𝓝[B] z ≤ 𝓝[Ω] z :=
          nhdsWithin_le_iff.2 (Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hopen)) fun p hp =>
              ⟨by linarith [show R - δ < ‖p‖ from hp.2, hδ_le_half],
                by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.1⟩)
        exact (hDpos_c z hz_Ω).mono_left hsub
      exact hcont_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => by simp [DF, Dpos, not_le.2 (show R - δ < ‖p‖ from hp)])
        (by simp [DF, Dpos, not_le.2 hgt])
  have hDF_bd : ∀ z ∈ B, ‖DF z‖ ≤ 3 / 4 := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    by_cases hle : ‖z‖ ≤ R - δ
    · rw [show DF z = 0 by simp [DF, hle], norm_zero]; norm_num
    · push Not at hle
      have hz_Ω : z ∈ Ω := ⟨by linarith, hzR⟩
      have hz_pos : 0 < ‖z‖ := by linarith
      rw [show DF z = (φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z) + φ ‖z‖ • DwExt z by
        simp [DF, not_le.2 hle]]
      have hω1 : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have hπ_sp : R • (‖z‖⁻¹ • z) ∈ Metric.sphere (0 : E3) R := by
        simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg hR.le,
          hω1, mul_one]
      have hw_le : ‖wExt z‖ ≤ 1 / 2 := hdisp _ hπ_sp
      have h1 : ‖(φ' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (wExt z)‖ ≤ 1 / 2 := by
        rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
        have hi_le : ‖innerSL ℝ (‖z‖⁻¹ • z)‖ ≤ 1 := by
          rw [innerSL_apply_norm, hω1]
        have hmul1 : |φ' ‖z‖| * ‖innerSL ℝ (‖z‖⁻¹ • z)‖ ≤ 1 :=
          (mul_le_mul (abs_cubicCollarCutoffDeriv_le_one hδ_pos hzR) hi_le
            (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
        calc |φ' ‖z‖| * ‖innerSL ℝ (‖z‖⁻¹ • z)‖ * ‖wExt z‖
            ≤ 1 * (1 / 2) := mul_le_mul hmul1 hw_le (norm_nonneg _) zero_le_one
          _ = 1 / 2 := one_mul _
      have h2 : ‖φ ‖z‖ • DwExt z‖ ≤ 1 / 4 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_cubicCollarCutoff_le hδ_pos hzR) (hDw_bd z hz_Ω)
          (norm_nonneg _) hδ_pos.le).trans hδ_M
      exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨ψInv, DψInv, hmaps, hmapsInv, hψ_d, hψInv_d, hDψ_c, hDψInv_c, hcomp, hcompL,
    hDcomp, hbdry, hbdryInv, hcore⟩ :=
    closedBall_banach_diffeo_3D hR (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1)
      hF_d hDF_c hDF_bd hF_bdry
  let ψ : E3 → E3 := fun z => z + F z
  let Dψ : E3 → E3 →L[ℝ] E3 := fun z => ContinuousLinearMap.id ℝ E3 + DF z
  refine ⟨δ, ψ, ψInv, Dψ, DψInv, hδ_pos, hδ_le_half, hmaps, hmapsInv, hψ_d, hψInv_d,
    hDψ_c, hDψInv_c, hcomp, hcompL, hDcomp, fun x hx => ⟨hbdry x hx, hbdryInv x hx⟩, ?_, ?_, ?_⟩
  · intro z hz
    have hz_le : ‖z‖ ≤ R - δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    exact hcore z (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith)
      (hF_zero_core z hz_le)
  · intro x hx y hy
    exact riemBdryDist_diffeo_invariant ψ ψInv Dψ DψInv g₁ hmaps hmapsInv hψ_d hψInv_d hDψ_c
      hDψInv_c hcomp (fun z hz v => by
        have h := congrArg (fun L => L v) (hDcomp z hz)
        simpa [Dψ] using h)
      hbdry hbdryInv hx hy
  · intro x hx u w
    have hxR : ‖x‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hx_ball : x ∈ B := Metric.sphere_subset_closedBall hx
    have hψx : ψ x = x := hbdry x hx
    have hDψ_apply : ∀ v : E3, Dψ x v = v + inner ℝ (R⁻¹ • x) v • boundaryNormalDisp3D g₁ g₂ R x :=
      fun v => by
        have hgt : ¬ (R ≤ R - δ) := by linarith
        have hπR : R • (R⁻¹ • x) = x := by rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
        simp only [Dψ, DF, hxR, hgt, ↓reduceIte, add_apply, ContinuousLinearMap.id_apply,
          smul_apply, φ, φ', cubicCollarCutoff_at_R hδ_pos,
          cubicCollarCutoffDeriv_at_R hδ_pos, one_smul, zero_smul, add_zero,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, wExt, hπR]
    rw [pullbackMetric_apply, hψx, hDψ_apply u, hDψ_apply w]
    exact boundaryNormalTarget3D_matches_metric hR hc₀ hxR (hg₁_symm x hx_ball)
      (hg₂_symm x hx_ball) (hg₁_lo x hx_ball) (hg₂_lo x hx_ball) (htan x hx) u w

/-- **CROWN JEWEL 2B — Full Fusion with `NC-1`: Equal Boundary Distances ⇒ Global Boundary-Normal
Gauge Diffeomorphism (`(ψ* g₁)|_{S²_R} = g₂|_{S²_R}` on ALL 6 Components!):**
Combines `NC-1`'s `michel_nonconformal_boundary_tangential_determination_3D` with
`exists_boundary_normal_gauge_diffeo_3D`: equal boundary distances and the displacement
bound `hdisp` (no tangential-matching assumption is needed) yield a global `C¹` boundary-fixing and
core-fixing diffeomorphism `(ψ, Dψ)` such that `pullbackMetric ψ Dψ g₁` preserves `riemBdryDist` identically and agrees with `g₂` on
ALL 6 components across `S²_R`! -/
theorem nonconformal_equal_bdryDist_implies_boundary_normal_gauge_3D
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₁ Dg₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hR : 0 < R) (hc₀ : 0 < c₀)
    (hg₁_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a)
    (hg₂_symm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a)
    (hg₁_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₁ z v v)
    (hg₂_lo : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ z v v)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₂_c : ContinuousOn g₂ (Metric.closedBall 0 R))
    (hg₁_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) (Metric.closedBall 0 R) z)
    (hg₂_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun p => g₂ p a b) (Dg₂ z a b) (Metric.closedBall 0 R) z)
    (hDg₁_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₁ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R))
    (hDg₂_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (Metric.closedBall 0 R))
    (hdist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₂ R x y)
    (hdisp : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ‖boundaryNormalDisp3D g₁ g₂ R x‖ ≤ 1 / 2) :
    ∃ (δ : ℝ) (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ R / 2 ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (R - δ), ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          riemBdryDist (pullbackMetric ψ Dψ g₁) R x y = riemBdryDist g₂ R x y) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          pullbackMetric ψ Dψ g₁ x u w = g₂ x u w) := by
  have htan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        inner ℝ u x = 0 → inner ℝ w x = 0 → g₁ x u w = g₂ x u w := fun x hx =>
    michel_nonconformal_boundary_tangential_determination_3D hR hc₀
      (by simpa [Metric.mem_sphere, dist_zero_right] using hx)
      hg₁_symm hg₂_symm hg₁_lo hg₂_lo hg₁_c hg₂_c ⟨1, one_pos, fun y hy _ => hdist x hx y hy⟩
  obtain ⟨δ, ψ, ψInv, Dψ, _, hδ_pos, hδ_le, _, _, _, _, _, _, _, _, _, hbdry, hcore,
    hdist_inv, hmatch⟩ :=
    exists_boundary_normal_gauge_diffeo_3D hR hc₀ hg₁_symm hg₂_symm hg₁_lo hg₂_lo hg₁_c hg₂_c
      hg₁_d hg₂_d hDg₁_c hDg₂_c htan hdisp
  exact ⟨δ, ψ, ψInv, Dψ, hδ_pos, hδ_le, hbdry, hcore,
    fun x hx y hy => (hdist_inv x hx y hy).trans (hdist x hx y hy), hmatch⟩

/-- **CROWN JEWEL 2C — Discharging `NC-1`'s Boundary-Normal Initial-Velocity Rigidity:**
For the boundary-normal pulled-back metric `g̃₁ = pullbackMetric ψ Dψ g₁` produced by
`nonconformal_equal_bdryDist_implies_boundary_normal_gauge_3D`, equality of tangential entry
covectors (from `NC-1`'s `general_metric_equal_bdryDist_implies_equal_tangential_covector_3D`) +
equal entry speed forces **EXACT initial-velocity equality `v₁ = v₂`** with ZERO extra gauge
hypothesis! -/
theorem nonconformal_gauged_equal_covector_implies_equal_velocity_3D
    {R c₀ : ℝ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dψ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {x v₁ v₂ : EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hg₂_symm : ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ x a b = g₂ x b a)
    (hg₂_lo : ∀ v : EuclideanSpace ℝ (Fin 3), c₀ * ‖v‖ ^ 2 ≤ g₂ x v v)
    (hmatch : ∀ u w : EuclideanSpace ℝ (Fin 3), pullbackMetric ψ Dψ g₁ x u w = g₂ x u w)
    (hin₁ : inner ℝ v₁ x < 0) (hin₂ : inner ℝ v₂ x < 0)
    (hspeed : pullbackMetric ψ Dψ g₁ x v₁ v₁ = g₂ x v₂ v₂)
    (htan : ∀ u : EuclideanSpace ℝ (Fin 3), inner ℝ u x = 0 →
      pullbackMetric ψ Dψ g₁ x v₁ u = g₂ x v₂ u) :
    v₁ = v₂ := by
  have _ := hx
  exact general_metric_boundary_normal_equal_initial_velocity_3D hc₀ hg₂_symm hg₂_lo hin₁ hin₂
    (by rwa [hmatch v₁ v₁] at hspeed)
    (fun u hu => by have h := htan u hu; rwa [hmatch v₁ u] at h)

/-! ## Section 4: Outer-Shell Nonlinear Radial-Gauge Pushforward & `quadIndex 1 10` Witness -/

/-- Globally `C¹` cubic Hermite radial step cutoff: `0` for `r ≤ a`, `1` for `r ≥ b`, and
`3 u² - 2 u³` on `[a, b]` with `u = (r - a) / (b - a)`. -/
noncomputable def smoothRadialStepCutoff (a b r : ℝ) : ℝ :=
  if r ≤ a then 0 else if b ≤ r then 1 else
    3 * ((r - a) / (b - a)) ^ 2 - 2 * ((r - a) / (b - a)) ^ 3

/-- Exact derivative of `smoothRadialStepCutoff a b`: vanishes outside `(a, b)` and equals
`6 u (1 - u) / (b - a)` on `(a, b)`. -/
noncomputable def smoothRadialStepCutoffDeriv (a b r : ℝ) : ℝ :=
  if r ≤ a then 0 else if b ≤ r then 0 else
    6 * ((r - a) / (b - a)) * (1 - (r - a) / (b - a)) / (b - a)

theorem smoothRadialStepCutoff_of_le {a b r : ℝ} (hr : r ≤ a) :
    smoothRadialStepCutoff a b r = 0 := by
  simp [smoothRadialStepCutoff, hr]

theorem smoothRadialStepCutoff_of_ge {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    smoothRadialStepCutoff a b r = 1 := by
  simp [smoothRadialStepCutoff, show ¬ (r ≤ a) by linarith, hr]

theorem smoothRadialStepCutoffDeriv_of_le {a b r : ℝ} (hr : r ≤ a) :
    smoothRadialStepCutoffDeriv a b r = 0 := by
  simp [smoothRadialStepCutoffDeriv, hr]

theorem smoothRadialStepCutoffDeriv_of_ge {a b r : ℝ} (hab : a < b) (hr : b ≤ r) :
    smoothRadialStepCutoffDeriv a b r = 0 := by
  simp [smoothRadialStepCutoffDeriv, show ¬ (r ≤ a) by linarith, hr]

theorem smoothRadialStepCutoff_bounds {a b : ℝ} (hab : a < b) (r : ℝ) :
    0 ≤ smoothRadialStepCutoff a b r ∧ smoothRadialStepCutoff a b r ≤ 1 := by
  by_cases h1 : r ≤ a
  · rw [smoothRadialStepCutoff_of_le h1]; exact ⟨le_rfl, zero_le_one⟩
  · by_cases h2 : b ≤ r
    · rw [smoothRadialStepCutoff_of_ge hab h2]; exact ⟨zero_le_one, le_rfl⟩
    · simp only [smoothRadialStepCutoff, h1, h2, ↓reduceIte]
      set u := (r - a) / (b - a)
      have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
      have hu1 : u ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
      constructor <;> nlinarith [sq_nonneg u, sq_nonneg (u - 1)]

theorem smoothRadialStepCutoff_hasDerivAt {a b : ℝ} (hab : a < b) (r : ℝ) :
    HasDerivAt (smoothRadialStepCutoff a b) (smoothRadialStepCutoffDeriv a b r) r := by
  let poly : ℝ → ℝ := fun s =>
    3 * ((s - a) / (b - a)) ^ 2 - 2 * ((s - a) / (b - a)) ^ 3
  let poly' : ℝ → ℝ := fun s =>
    6 * ((s - a) / (b - a)) * (1 - (s - a) / (b - a)) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hpoly_d : ∀ s : ℝ, HasDerivAt poly (poly' s) s := fun s => by
    have hu : HasDerivAt (fun x : ℝ => (x - a) / (b - a)) (1 / (b - a)) s :=
      ((hasDerivAt_id s).sub_const a).div_const (b - a)
    have h1 := (hu.pow 2).const_mul 3
    have h2 := (hu.pow 3).const_mul 2
    convert h1.sub h2 using 1
    simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat, poly']
    field_simp [hba.ne']; ring
  rcases lt_trichotomy r a with hlt_a | heq_a | hgt_a
  · rw [smoothRadialStepCutoffDeriv_of_le hlt_a.le]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Iio_mem_nhds hlt_a) fun s hs =>
        smoothRadialStepCutoff_of_le (le_of_lt hs))
  · subst r
    rw [smoothRadialStepCutoffDeriv_of_le le_rfl]
    have hleft : HasDerivWithinAt (smoothRadialStepCutoff a b) 0 (Iic a) a :=
      (hasDerivWithinAt_const a (Iic a) (0 : ℝ)).congr
        (fun s hs => smoothRadialStepCutoff_of_le hs) (smoothRadialStepCutoff_of_le le_rfl)
    have hright : HasDerivWithinAt (smoothRadialStepCutoff a b) 0 (Ici a) a := by
      have hp0 : poly' a = 0 := by simp [poly']
      have hp : HasDerivWithinAt poly 0 (Ici a) a := by
        rw [← hp0]; exact (hpoly_d a).hasDerivWithinAt
      exact hp.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds hab))) fun s hs => by
            by_cases hsa : s = a
            · subst s; simp [smoothRadialStepCutoff, poly]
            · simp only [smoothRadialStepCutoff,
                not_le.2 (lt_of_le_of_ne hs.1 (Ne.symm hsa)),
                not_le.2 (mem_Iio.1 hs.2), ↓reduceIte, poly])
        (by simp [smoothRadialStepCutoff, poly])
    have hunion := hleft.union hright
    rw [Iic_union_Ici] at hunion
    exact hunion.hasDerivAt Filter.univ_mem
  · rcases lt_trichotomy r b with hlt_b | heq_b | hgt_b
    · simp only [smoothRadialStepCutoffDeriv, show ¬ (r ≤ a) by linarith,
        show ¬ (b ≤ r) by linarith, ↓reduceIte]
      exact (hpoly_d r).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt_a hlt_b) fun s hs => by
          simp only [smoothRadialStepCutoff, not_le.2 hs.1, not_le.2 hs.2, ↓reduceIte, poly])
    · subst r
      rw [smoothRadialStepCutoffDeriv_of_ge hab le_rfl]
      have hright : HasDerivWithinAt (smoothRadialStepCutoff a b) 0 (Ici b) b :=
        (hasDerivWithinAt_const b (Ici b) (1 : ℝ)).congr
          (fun s hs => smoothRadialStepCutoff_of_ge hab hs)
          (smoothRadialStepCutoff_of_ge hab le_rfl)
      have hleft : HasDerivWithinAt (smoothRadialStepCutoff a b) 0 (Iic b) b := by
        have hp0 : poly' b = 0 := by dsimp only [poly']; rw [div_self hba.ne']; ring
        have hp : HasDerivWithinAt poly 0 (Iic b) b := by
          rw [← hp0]; exact (hpoly_d b).hasDerivWithinAt
        exact hp.congr_of_eventuallyEq
          (Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
            (nhdsWithin_le_nhds (Ioi_mem_nhds hab))) fun s hs => by
              by_cases hsb : s = b
              · subst s
                rw [smoothRadialStepCutoff_of_ge hab le_rfl]
                dsimp only [poly]; rw [div_self hba.ne']; ring
              · simp only [smoothRadialStepCutoff, not_le.2 (mem_Ioi.1 hs.2),
                  not_le.2 (lt_of_le_of_ne hs.1 hsb), ↓reduceIte, poly])
          (by
            rw [smoothRadialStepCutoff_of_ge hab le_rfl]
            dsimp only [poly]; rw [div_self hba.ne']; ring)
      have hunion := hleft.union hright
      rw [Iic_union_Ici] at hunion
      exact hunion.hasDerivAt Filter.univ_mem
    · rw [smoothRadialStepCutoffDeriv_of_ge hab hgt_b.le]
      exact (hasDerivAt_const r (1 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt_b) fun s hs =>
          smoothRadialStepCutoff_of_ge hab (le_of_lt hs))

theorem smoothRadialStepCutoffDeriv_continuous {a b : ℝ} (hab : a < b) :
    Continuous (smoothRadialStepCutoffDeriv a b) := by
  let poly' : ℝ → ℝ := fun s =>
    6 * ((s - a) / (b - a)) * (1 - (s - a) / (b - a)) / (b - a)
  have hba : 0 < b - a := sub_pos.2 hab
  have hpoly'_c : Continuous poly' := by dsimp only [poly']; fun_prop
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r a with hlt_a | heq_a | hgt_a
  · exact continuousAt_const.congr
      (Filter.eventually_of_mem (Iio_mem_nhds hlt_a) fun s hs =>
        (smoothRadialStepCutoffDeriv_of_le (le_of_lt hs)).symm)
  · subst r
    have hp0 : poly' a = 0 := by simp [poly']
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hpoly'_c.continuousAt ε hε
    refine ⟨min η (b - a), lt_min hη hba, fun s hs => ?_⟩
    rw [smoothRadialStepCutoffDeriv_of_le le_rfl]
    by_cases h1 : s ≤ a
    · rw [smoothRadialStepCutoffDeriv_of_le h1, dist_self]; exact hε
    · push Not at h1
      have hsb : s < b := by
        have hlt := (Real.dist_eq s a ▸ hs).trans_le (min_le_right _ _)
        rw [abs_lt] at hlt; linarith
      have hval : smoothRadialStepCutoffDeriv a b s = poly' s := by
        simp only [smoothRadialStepCutoffDeriv, show ¬ (s ≤ a) by linarith,
          show ¬ (b ≤ s) by linarith, ↓reduceIte, poly']
      rw [hval, ← hp0]
      exact h (hs.trans_le (min_le_left _ _))
  · rcases lt_trichotomy r b with hlt_b | heq_b | hgt_b
    · exact hpoly'_c.continuousAt.congr
        (Filter.eventually_of_mem (Ioo_mem_nhds hgt_a hlt_b) fun s hs => by
          simp only [smoothRadialStepCutoffDeriv, not_le.2 hs.1, not_le.2 hs.2, ↓reduceIte, poly'])
    · subst r
      have hp0 : poly' b = 0 := by dsimp only [poly']; rw [div_self hba.ne']; ring
      rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1 hpoly'_c.continuousAt ε hε
      refine ⟨min η (b - a), lt_min hη hba, fun s hs => ?_⟩
      rw [smoothRadialStepCutoffDeriv_of_ge hab le_rfl]
      by_cases h2 : b ≤ s
      · rw [smoothRadialStepCutoffDeriv_of_ge hab h2, dist_self]; exact hε
      · push Not at h2
        have hsa : a < s := by
          have hlt := (Real.dist_eq s b ▸ hs).trans_le (min_le_right _ _)
          rw [abs_lt] at hlt; linarith
        have hval : smoothRadialStepCutoffDeriv a b s = poly' s := by
          simp only [smoothRadialStepCutoffDeriv, show ¬ (s ≤ a) by linarith,
            show ¬ (b ≤ s) by linarith, ↓reduceIte, poly']
        rw [hval, ← hp0]
        exact h (hs.trans_le (min_le_left _ _))
    · exact continuousAt_const.congr
        (Filter.eventually_of_mem (Ioi_mem_nhds hgt_b) fun s hs =>
          (smoothRadialStepCutoffDeriv_of_ge hab (le_of_lt hs)).symm)

/-- **Exact Nonlinear Pullback Taylor Expansion around `conformalMetric n`:**
For any `ψ(z) = z - v(z)` (`Dψ(z) = I - Dv(z)`) with `‖z‖ ≥ r₀ > 0` and `‖v z‖ ≤ r₀ / 2`, bounds
the difference between the nonlinear pulled-back perturbation
`pullbackMetric ψ Dψ (g₀ + h) - g₀` and its exact linearization `h - conformalLieDeriv n n' v Dv`
explicitly in terms of quadratic error `‖v z‖², ‖Dv z‖², ‖h z‖ (‖v z‖ + ‖Dv z‖), M_Dh ‖v z‖`! -/
theorem pullbackMetric_sub_conformal_taylor_3D
    {n n' : ℝ → ℝ} {r₀ R M_n M_n' L_n' M_Dh : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {z : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hMn : 0 ≤ M_n) (hMn' : 0 ≤ M_n') (hLn' : 0 ≤ L_n') (_hMDh : 0 ≤ M_Dh)
    (hz : z ∈ outerShell3D r₀ R)
    (hv_small : ‖v z‖ ≤ r₀ / 2)
    (hψ_ball : ‖z - v z‖ ≤ R)
    (hn_d : ∀ r ∈ Icc (r₀ / 2) R, HasDerivWithinAt n (n' r) (Icc (r₀ / 2) R) r)
    (hn_bd : ∀ r ∈ Icc (r₀ / 2) R, |n r| ≤ M_n)
    (hn'_bd : ∀ r ∈ Icc (r₀ / 2) R, |n' r| ≤ M_n')
    (hn'_lip : ∀ r₁ ∈ Icc (r₀ / 2) R, ∀ r₂ ∈ Icc (r₀ / 2) R, |n' r₁ - n' r₂| ≤ L_n' * |r₁ - r₂|)
    (hh_lip : ∀ u w : EuclideanSpace ℝ (Fin 3),
      |h (z - v z) u w - h z u w| ≤ M_Dh * ‖v z‖ * ‖u‖ * ‖w‖)
    (u w : EuclideanSpace ℝ (Fin 3)) :
    let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => p - v p
    let Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      fun p => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - Dv p
    |(pullbackMetric ψ Dψ (fun p => conformalMetric n p + h p) z - conformalMetric n z) u w -
        (h z u w - conformalLieDeriv n n' v Dv z u w)| ≤
      ((M_n * M_n' / r₀ + M_n * L_n' + M_n' ^ 2) * ‖v z‖ ^ 2 +
        4 * M_n * M_n' * ‖v z‖ * ‖Dv z‖ +
        (2 * M_n * M_n' * ‖v z‖ + M_n ^ 2) * ‖Dv z‖ ^ 2 +
        (M_Dh * ‖v z‖ + ‖h (z - v z)‖ * (2 * ‖Dv z‖ + ‖Dv z‖ ^ 2))) * ‖u‖ * ‖w‖ := by
  dsimp only
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hr₀ hz.1
  have hψ_lo : r₀ / 2 ≤ ‖z - v z‖ := by
    have h1 := norm_sub_norm_le z (v z)
    linarith [hz.1, hv_small]
  have hz_I : ‖z‖ ∈ Icc (r₀ / 2) R := ⟨by linarith [hz.1], hz.2⟩
  have hψ_I : ‖z - v z‖ ∈ Icc (r₀ / 2) R := ⟨hψ_lo, hψ_ball⟩
  -- Step 1: Quadratic Taylor bound on `‖z - v z‖ - ‖z‖ + ⟨v z, z⟩ / ‖z‖`
  set Δr : ℝ := ‖z - v z‖ - ‖z‖
  have hΔr_le : |Δr| ≤ ‖v z‖ := by
    dsimp only [Δr]
    simpa [sub_sub_cancel_left, norm_neg] using abs_norm_sub_norm_le (z - v z) z
  -- Step 2: Sharp quadratic Taylor bound on `n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2 + 2 n n' ⟨v z, z⟩ / ‖z‖`
  have hn_diff : |n ‖z - v z‖ - n ‖z‖| ≤ M_n' * ‖v z‖ := by
    have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := n) (f' := n') (s := Icc (r₀ / 2) R) hn_d
      (fun r hr => by simpa [Real.norm_eq_abs] using hn'_bd r hr) (convex_Icc _ _) hz_I hψ_I
    simp only [Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hΔr_le hMn')
  set R_n2 : ℝ := n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2 +
    2 * n ‖z‖ * n' ‖z‖ * (inner ℝ (v z) z / ‖z‖)
  have hnorm_lin_sharp : |Δr + inner ℝ (v z) z / ‖z‖| ≤ ‖v z‖ ^ 2 / (2 * r₀) := by
    have hsq : ‖z - v z‖ ^ 2 - ‖z‖ ^ 2 = -2 * inner ℝ (v z) z + ‖v z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm z (v z)]; ring
    have hid : Δr + inner ℝ (v z) z / ‖z‖ = (‖v z‖ ^ 2 - Δr ^ 2) / (2 * ‖z‖) := by
      have h1 : Δr * (‖z - v z‖ + ‖z‖) = -2 * inner ℝ (v z) z + ‖v z‖ ^ 2 := by
        dsimp only [Δr]; linarith [hsq]
      have h2 : Δr * (2 * ‖z‖) + Δr ^ 2 = Δr * (‖z - v z‖ + ‖z‖) := by
        dsimp only [Δr]; ring
      field_simp [hz_pos.ne']; linarith
    rw [hid, abs_div, abs_of_pos (mul_pos two_pos hz_pos)]
    have hΔ2 : Δr ^ 2 ≤ ‖v z‖ ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg Δr) hΔr_le 2; rwa [sq_abs] at this
    have hnum : |‖v z‖ ^ 2 - Δr ^ 2| ≤ ‖v z‖ ^ 2 := by
      rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg Δr]
    calc |‖v z‖ ^ 2 - Δr ^ 2| / (2 * ‖z‖)
        ≤ ‖v z‖ ^ 2 / (2 * ‖z‖) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ ‖v z‖ ^ 2 / (2 * r₀) := div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (by linarith [hz.1])
  have hn_lin_sharp : |n ‖z - v z‖ - n ‖z‖ - n' ‖z‖ * Δr| ≤ (1 / 2) * L_n' * ‖v z‖ ^ 2 := by
    let γ : ℝ → ℝ := fun t => ‖z‖ + t * Δr
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Icc (r₀ / 2) R := fun t ht => by
      dsimp only [γ, Δr]
      exact ⟨by nlinarith [hz_I.1, hψ_I.1, ht.1, ht.2], by nlinarith [hz_I.2, hψ_I.2, ht.1, ht.2]⟩
    have hn'_c : ContinuousOn n' (Icc (r₀ / 2) R) := by
      intro r hr
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      refine ⟨ε / (L_n' + 1), div_pos hε (by positivity), fun s hs hds => ?_⟩
      rw [Real.dist_eq] at hds ⊢
      calc |n' s - n' r| ≤ L_n' * |s - r| := hn'_lip s hs r hr
        _ ≤ L_n' * (ε / (L_n' + 1)) := mul_le_mul_of_nonneg_left hds.le hLn'
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    have hγ_d : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => n (γ s)) (n' (γ t) * Δr) (Icc 0 1) t := fun t ht => by
      have h1 : HasDerivWithinAt γ Δr (Icc 0 1) t := by
        have h := ((hasDerivAt_id t).mul_const Δr).const_add ‖z‖
        simpa [γ, one_mul] using h.hasDerivWithinAt
      exact (hn_d (γ t) (hγ_mem t ht)).comp t h1 fun s hs => hγ_mem s hs
    have hint_f : IntervalIntegrable (fun t => (n' (γ t) - n' ‖z‖) * Δr) volume 0 1 := by
      have hγ_c : ContinuousOn γ (Icc 0 1) :=
        continuousOn_const.add (continuousOn_id.mul continuousOn_const)
      exact (((hn'_c.comp hγ_c hγ_mem).sub continuousOn_const).mul
        continuousOn_const).intervalIntegrable_of_Icc (μ := volume) zero_le_one
    have hftc : n ‖z - v z‖ - n ‖z‖ - n' ‖z‖ * Δr =
        ∫ t in (0 : ℝ)..1, (n' (γ t) - n' ‖z‖) * Δr := by
      have h1 : ∫ t in (0 : ℝ)..1, n' (γ t) * Δr = n ‖z - v z‖ - n ‖z‖ := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun s => n (γ s))
          zero_le_one (fun t ht => (hγ_d t ht).continuousWithinAt)
          (fun t ht => (hγ_d t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
          (by
            have hγ_c : ContinuousOn γ (Icc 0 1) :=
              continuousOn_const.add (continuousOn_id.mul continuousOn_const)
            exact ((hn'_c.comp hγ_c hγ_mem).mul continuousOn_const).intervalIntegrable_of_Icc
              (μ := volume) zero_le_one)
        simpa [γ, Δr] using h
      have h2 : ∫ _t in (0 : ℝ)..1, n' ‖z‖ * Δr = n' ‖z‖ * Δr := by simp
      have h3 : (fun t => (n' (γ t) - n' ‖z‖) * Δr) =
          fun t => n' (γ t) * Δr - n' ‖z‖ * Δr := by funext t; ring
      rw [h3, intervalIntegral.integral_sub
        (by
          have hγ_c : ContinuousOn γ (Icc 0 1) :=
            continuousOn_const.add (continuousOn_id.mul continuousOn_const)
          exact ((hn'_c.comp hγ_c hγ_mem).mul continuousOn_const).intervalIntegrable_of_Icc
            (μ := volume) zero_le_one)
        intervalIntegrable_const, h1, h2]
    rw [hftc]
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) zero_le_one
      (f := fun t => (n' (γ t) - n' ‖z‖) * Δr)
    rw [Real.norm_eq_abs] at hnorm
    refine hnorm.trans ?_
    have hint_t : IntervalIntegrable (fun t : ℝ => L_n' * ‖v z‖ ^ 2 * t) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint_f.norm hint_t fun t ht => by
      rw [Real.norm_eq_abs, abs_mul]
      have hlip := hn'_lip (γ t) (hγ_mem t ht) ‖z‖ hz_I
      have hγ_sub : |γ t - ‖z‖| = t * |Δr| := by
        dsimp only [γ]; rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
      rw [hγ_sub] at hlip
      have hΔ2 : |Δr| * |Δr| ≤ ‖v z‖ ^ 2 := by
        rw [sq]; exact mul_le_mul hΔr_le hΔr_le (abs_nonneg _) (norm_nonneg _)
      calc |n' (γ t) - n' ‖z‖| * |Δr|
          ≤ (L_n' * (t * |Δr|)) * |Δr| := mul_le_mul_of_nonneg_right hlip (abs_nonneg _)
        _ = L_n' * t * (|Δr| * |Δr|) := by ring
        _ ≤ L_n' * t * ‖v z‖ ^ 2 := mul_le_mul_of_nonneg_left hΔ2 (mul_nonneg hLn' ht.1)
        _ = L_n' * ‖v z‖ ^ 2 * t := by ring
    have heval : ∫ t in (0 : ℝ)..1, L_n' * ‖v z‖ ^ 2 * t = (1 / 2) * L_n' * ‖v z‖ ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    exact hmono.trans_eq heval
  have hRn2_sharp : |R_n2| ≤ (M_n * M_n' / r₀ + M_n * L_n' + M_n' ^ 2) * ‖v z‖ ^ 2 := by
    have hdecomp : R_n2 =
        2 * n ‖z‖ * (n ‖z - v z‖ - n ‖z‖ - n' ‖z‖ * Δr) +
        2 * n ‖z‖ * n' ‖z‖ * (Δr + inner ℝ (v z) z / ‖z‖) +
        (n ‖z - v z‖ - n ‖z‖) ^ 2 := by
      dsimp only [R_n2]; ring
    rw [hdecomp]
    have hA : |2 * n ‖z‖ * (n ‖z - v z‖ - n ‖z‖ - n' ‖z‖ * Δr)| ≤ M_n * L_n' * ‖v z‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos]
      have h1 := mul_le_mul (hn_bd ‖z‖ hz_I) hn_lin_sharp (abs_nonneg _) hMn
      linarith
    have hB : |2 * n ‖z‖ * n' ‖z‖ * (Δr + inner ℝ (v z) z / ‖z‖)| ≤
        (M_n * M_n' / r₀) * ‖v z‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos]
      have h1 : |n ‖z‖| * |n' ‖z‖| ≤ M_n * M_n' :=
        mul_le_mul (hn_bd ‖z‖ hz_I) (hn'_bd ‖z‖ hz_I) (abs_nonneg _) hMn
      have h2 := mul_le_mul h1 hnorm_lin_sharp (abs_nonneg _) (mul_nonneg hMn hMn')
      have hrew : 2 * (M_n * M_n' * (‖v z‖ ^ 2 / (2 * r₀))) =
          (M_n * M_n' / r₀) * ‖v z‖ ^ 2 := by ring
      linarith
    have hC : |(n ‖z - v z‖ - n ‖z‖) ^ 2| ≤ M_n' ^ 2 * ‖v z‖ ^ 2 := by
      rw [abs_pow]
      have := pow_le_pow_left₀ (abs_nonneg _) hn_diff 2
      linarith [mul_pow M_n' ‖v z‖ 2]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith
  have hn2_diff : |n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2| ≤ 2 * M_n * M_n' * ‖v z‖ := by
    have hfac : n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2 = (n ‖z - v z‖ + n ‖z‖) * (n ‖z - v z‖ - n ‖z‖) := by
      ring
    rw [hfac, abs_mul]
    have hsum : |n ‖z - v z‖ + n ‖z‖| ≤ 2 * M_n :=
      (abs_add_le _ _).trans (by linarith [hn_bd ‖z - v z‖ hψ_I, hn_bd ‖z‖ hz_I])
    calc |n ‖z - v z‖ + n ‖z‖| * |n ‖z - v z‖ - n ‖z‖|
        ≤ (2 * M_n) * (M_n' * ‖v z‖) := mul_le_mul hsum hn_diff (abs_nonneg _) (by positivity)
      _ = 2 * M_n * M_n' * ‖v z‖ := by ring
  -- Step 3: Exact algebraic decomposition of `(ψ*(g₀ + h) - g₀) - (h - L_v g₀)`
  have hmain_eq :
      (pullbackMetric (fun p => p - v p)
        (fun p => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) - Dv p)
        (fun p => conformalMetric n p + h p) z - conformalMetric n z) u w -
        (h z u w - conformalLieDeriv n n' v Dv z u w) =
      R_n2 * inner ℝ u w -
        (n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2) * (inner ℝ (Dv z u) w + inner ℝ u (Dv z w)) +
        n ‖z - v z‖ ^ 2 * inner ℝ (Dv z u) (Dv z w) +
        (h (z - v z) u w - h z u w) +
        (-h (z - v z) (Dv z u) w - h (z - v z) u (Dv z w) +
          h (z - v z) (Dv z u) (Dv z w)) := by
    simp only [sub_apply, pullbackMetric_apply, add_apply, conformalMetric_apply,
      conformalLieDeriv, ContinuousLinearMap.id_apply, map_sub, R_n2]
    rw [real_inner_comm (Dv z w) u]
    ring
  rw [hmain_eq]
  have huw : |inner ℝ u w| ≤ ‖u‖ * ‖w‖ := abs_real_inner_le_norm u w
  have hDvuw : |inner ℝ (Dv z u) w + inner ℝ u (Dv z w)| ≤ 2 * ‖Dv z‖ * ‖u‖ * ‖w‖ := by
    have h1 : |inner ℝ (Dv z u) w| ≤ ‖Dv z‖ * ‖u‖ * ‖w‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (Dv z) u) (norm_nonneg w))
    have h2 : |inner ℝ u (Dv z w)| ≤ ‖Dv z‖ * ‖u‖ * ‖w‖ := by
      calc |inner ℝ u (Dv z w)| ≤ ‖u‖ * ‖Dv z w‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖Dv z‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (Dv z) w) (norm_nonneg u)
        _ = ‖Dv z‖ * ‖u‖ * ‖w‖ := by ring
    exact (abs_add_le _ _).trans (by linarith)
  have hDv2 : |inner ℝ (Dv z u) (Dv z w)| ≤ ‖Dv z‖ ^ 2 * ‖u‖ * ‖w‖ := by
    calc |inner ℝ (Dv z u) (Dv z w)| ≤ ‖Dv z u‖ * ‖Dv z w‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖Dv z‖ * ‖u‖) * (‖Dv z‖ * ‖w‖) :=
          mul_le_mul (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _) (by positivity)
      _ = ‖Dv z‖ ^ 2 * ‖u‖ * ‖w‖ := by ring
  have hn2_bd : |n ‖z - v z‖ ^ 2| ≤ 2 * M_n * M_n' * ‖v z‖ + M_n ^ 2 := by
    have h1 : n ‖z - v z‖ ^ 2 = (n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2) + n ‖z‖ ^ 2 := by ring
    rw [h1]
    have h2 : |n ‖z‖ ^ 2| ≤ M_n ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hn_bd ‖z‖ hz_I) 2
    exact (abs_add_le _ _).trans (add_le_add hn2_diff h2)
  have hT1 : |R_n2 * inner ℝ u w| ≤
      (M_n * M_n' / r₀ + M_n * L_n' + M_n' ^ 2) * ‖v z‖ ^ 2 * ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    have := mul_le_mul hRn2_sharp huw (abs_nonneg _) (by positivity)
    linarith
  have hT2 : |(n ‖z - v z‖ ^ 2 - n ‖z‖ ^ 2) * (inner ℝ (Dv z u) w + inner ℝ u (Dv z w))| ≤
      4 * M_n * M_n' * ‖v z‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    have := mul_le_mul hn2_diff hDvuw (abs_nonneg _) (by positivity)
    linarith
  have hT3 : |n ‖z - v z‖ ^ 2 * inner ℝ (Dv z u) (Dv z w)| ≤
      (2 * M_n * M_n' * ‖v z‖ + M_n ^ 2) * ‖Dv z‖ ^ 2 * ‖u‖ * ‖w‖ := by
    rw [abs_mul]
    have := mul_le_mul hn2_bd hDv2 (abs_nonneg _) (by positivity)
    linarith
  have hT4 : |h (z - v z) u w - h z u w| ≤ M_Dh * ‖v z‖ * ‖u‖ * ‖w‖ := hh_lip u w
  have hT5 : |-h (z - v z) (Dv z u) w - h (z - v z) u (Dv z w) +
      h (z - v z) (Dv z u) (Dv z w)| ≤
      ‖h (z - v z)‖ * (2 * ‖Dv z‖ + ‖Dv z‖ ^ 2) * ‖u‖ * ‖w‖ := by
    have hba : ∀ a b : EuclideanSpace ℝ (Fin 3),
        |h (z - v z) a b| ≤ ‖h (z - v z)‖ * ‖a‖ * ‖b‖ := fun a b => by
      have h1 := (ContinuousLinearMap.le_opNorm (h (z - v z) a) b).trans
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm (h (z - v z)) a) (norm_nonneg b))
      simpa [Real.norm_eq_abs] using h1
    have hh_nn : 0 ≤ ‖h (z - v z)‖ := ContinuousLinearMap.opNorm_nonneg (h (z - v z))
    have ha : |h (z - v z) (Dv z u) w| ≤ ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by
      calc |h (z - v z) (Dv z u) w| ≤ ‖h (z - v z)‖ * ‖Dv z u‖ * ‖w‖ := hba _ _
        _ ≤ ‖h (z - v z)‖ * (‖Dv z‖ * ‖u‖) * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (Dv z) u) hh_nn)
              (norm_nonneg w)
        _ = ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by ring
    have hb : |h (z - v z) u (Dv z w)| ≤ ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by
      calc |h (z - v z) u (Dv z w)| ≤ ‖h (z - v z)‖ * ‖u‖ * ‖Dv z w‖ := hba _ _
        _ ≤ ‖h (z - v z)‖ * ‖u‖ * (‖Dv z‖ * ‖w‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (Dv z) w)
              (mul_nonneg hh_nn (norm_nonneg u))
        _ = ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by ring
    have hc : |h (z - v z) (Dv z u) (Dv z w)| ≤ ‖h (z - v z)‖ * ‖Dv z‖ ^ 2 * ‖u‖ * ‖w‖ := by
      calc |h (z - v z) (Dv z u) (Dv z w)| ≤ ‖h (z - v z)‖ * ‖Dv z u‖ * ‖Dv z w‖ := hba _ _
        _ ≤ ‖h (z - v z)‖ * (‖Dv z‖ * ‖u‖) * (‖Dv z‖ * ‖w‖) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm (Dv z) u) hh_nn)
              (ContinuousLinearMap.le_opNorm (Dv z) w) (norm_nonneg (Dv z w))
              (mul_nonneg hh_nn
                (mul_nonneg (ContinuousLinearMap.opNorm_nonneg (Dv z)) (norm_nonneg u)))
        _ = ‖h (z - v z)‖ * ‖Dv z‖ ^ 2 * ‖u‖ * ‖w‖ := by ring
    have hab : |-h (z - v z) (Dv z u) w - h (z - v z) u (Dv z w)| ≤
        ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ + ‖h (z - v z)‖ * ‖Dv z‖ * ‖u‖ * ‖w‖ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      exact add_le_add ha hb
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add hab hc).trans ?_
    linarith
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hT1 hT2)) hT3)) hT4)) hT5).trans ?_
  linarith

private lemma hasFDerivWithinAt_closedBall_of_ball_c1 {r₀ R : ℝ}
    {v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hR : 0 < R)
    (hv_c : ContinuousOn v (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}))
    (hDv_c : ContinuousOn Dv (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R \ {0}))
    (hv_d_ball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R \ {0},
      HasFDerivAt v (Dv x) x) :
    ∀ z ∈ outerShell3D (r₀ / 2) R,
      HasFDerivWithinAt v (Dv z) (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R) z := by
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B := Metric.closedBall (0 : E3) R
  intro z hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le (half_pos hr₀) hz.1
  by_cases hz_lt : ‖z‖ < R
  · exact (hv_d_ball z ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz_lt,
      norm_pos_iff.1 hz_pos⟩).hasFDerivWithinAt
  · rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hz_nz : z ∈ B \ {0} :=
      ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.2, norm_pos_iff.1 hz_pos⟩
    obtain ⟨δ, hδ_pos, hDv_close⟩ :=
      Metric.continuousWithinAt_iff.1 (hDv_c z hz_nz) c hc
    refine Filter.eventually_of_mem (Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (Metric.ball_mem_nhds z
        (lt_min hδ_pos (show 0 < r₀ / 4 by positivity)))))
      fun p hp => ?_
    have hpB : p ∈ B := hp.1
    have hdp : ‖p - z‖ < min δ (r₀ / 4) := by simpa [Metric.mem_ball, dist_eq_norm] using hp.2
    have hdp_δ : ‖p - z‖ < δ := hdp.trans_le (min_le_left _ _)
    have hdp_r : ‖p - z‖ < r₀ / 4 := hdp.trans_le (min_le_right _ _)
    have hp_pos : r₀ / 4 < ‖p‖ := by
      have := norm_sub_norm_le z p; linarith [hz.1, hdp_r, norm_sub_rev p z]
    let ε_max : ℝ := min (1 / 2) ((δ - ‖p - z‖) / (R + 1))
    have hε_max_pos : 0 < ε_max := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hbound_eps : ∀ ε ∈ Ioo (0 : ℝ) ε_max,
        ‖v ((1 - ε) • p) - v ((1 - ε) • z) - Dv z ((1 - ε) • (p - z))‖ ≤
          c * ‖(1 - ε) • (p - z)‖ := by
      intro ε hε
      have h1e_pos : 0 < 1 - ε := by linarith [hε.2.trans_le (min_le_left _ _)]
      have h1e_lt : 1 - ε < 1 := by linarith [hε.1]
      have hε_R : ε * R < δ - ‖p - z‖ := by
        have h1 := hε.2.trans_le (min_le_right _ _)
        have h2 : ε * (R + 1) < δ - ‖p - z‖ := (lt_div_iff₀ (by positivity)).1 h1
        linarith [hε.1]
      let S : Set E3 := segment ℝ ((1 - ε) • z) ((1 - ε) • p)
      have hS_sub : ∀ y ∈ S, y ∈ Metric.ball (0 : E3) R \ {0} ∧ dist y z < δ := by
        rintro y ⟨a, b, ha, hb, hab, rfl⟩
        have hrew : a • (1 - ε) • z + b • (1 - ε) • p = (1 - ε) • (a • z + b • p) := by
          rw [smul_add, smul_comm a (1 - ε) z, smul_comm b (1 - ε) p]
        rw [hrew]
        have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hpB
        have hconv_le : ‖a • z + b • p‖ ≤ R := by
          calc ‖a • z + b • p‖ ≤ ‖a • z‖ + ‖b • p‖ := norm_add_le _ _
            _ = a * ‖z‖ + b * ‖p‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
            _ ≤ a * R + b * R := by nlinarith [hz.2]
            _ = R := by nlinarith
        have hconv_dist : ‖a • z + b • p - z‖ ≤ ‖p - z‖ := by
          have h1 : a • z + b • p - z = b • (p - z) := by
            have ha' : a = 1 - b := by linarith
            rw [ha', sub_smul, one_smul, smul_sub]; abel
          rw [h1, norm_smul, Real.norm_of_nonneg hb]
          exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
        have hconv_lo : r₀ / 4 < ‖a • z + b • p‖ := by
          have h1 := norm_sub_norm_le z (a • z + b • p)
          rw [norm_sub_rev z (a • z + b • p)] at h1
          linarith [hz.1, hdp_r, hconv_dist]
        have hq_norm : ‖(1 - ε) • (a • z + b • p)‖ = (1 - ε) * ‖a • z + b • p‖ := by
          rw [norm_smul, Real.norm_of_nonneg h1e_pos.le]
        refine ⟨⟨by simp only [Metric.mem_ball, dist_zero_right, hq_norm]; nlinarith,
          norm_pos_iff.1 (by rw [hq_norm]; exact mul_pos h1e_pos (by linarith))⟩, ?_⟩
        rw [dist_eq_norm]
        have hdiff : (1 - ε) • (a • z + b • p) - z =
            (a • z + b • p - z) - ε • (a • z + b • p) := by
          rw [sub_smul, one_smul]; abel
        rw [hdiff]
        calc ‖(a • z + b • p - z) - ε • (a • z + b • p)‖
            ≤ ‖a • z + b • p - z‖ + ‖ε • (a • z + b • p)‖ := norm_sub_le _ _
          _ = ‖a • z + b • p - z‖ + ε * ‖a • z + b • p‖ := by
              rw [norm_smul, Real.norm_of_nonneg hε.1.le]
          _ ≤ ‖p - z‖ + ε * R := by nlinarith [hε.1]
          _ < δ := by linarith
      have hmv := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (f := v) (f' := Dv) (φ := Dv z) (s := S) (C := c)
        (fun y hy => (hv_d_ball y (hS_sub y hy).1).hasFDerivWithinAt)
        (fun y hy => by
          have hyB : y ∈ B \ {0} := ⟨Metric.ball_subset_closedBall (hS_sub y hy).1.1,
            (hS_sub y hy).1.2⟩
          simpa [dist_eq_norm] using (hDv_close hyB (hS_sub y hy).2).le)
        (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
      simpa [smul_sub] using hmv
    have ht_p : Tendsto (fun ε : ℝ => (1 - ε) • p) (𝓝[>] (0 : ℝ)) (𝓝[B \ {0}] p) := by
      have ht0 : Tendsto (fun ε : ℝ => (1 - ε) • p) (𝓝[>] (0 : ℝ)) (𝓝 p) := by
        have hc : Continuous (fun ε : ℝ => (1 - ε) • p) :=
          (continuous_const.sub continuous_id).smul continuous_const
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have h1e : 0 < 1 - ε := by linarith [hε.2]
      have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hpB
      refine ⟨?_, ?_⟩
      · simp only [B, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg h1e.le]
        nlinarith [hε.1]
      · exact norm_pos_iff.1 (by
          rw [norm_smul, Real.norm_of_nonneg h1e.le]
          exact mul_pos h1e (by linarith))
    have ht_z : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] (0 : ℝ)) (𝓝[B \ {0}] z) := by
      have ht0 : Tendsto (fun ε : ℝ => (1 - ε) • z) (𝓝[>] (0 : ℝ)) (𝓝 z) := by
        have hc : Continuous (fun ε : ℝ => (1 - ε) • z) :=
          (continuous_const.sub continuous_id).smul continuous_const
        simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht0 ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε
      have h1e : 0 < 1 - ε := by linarith [hε.2]
      refine ⟨?_, ?_⟩
      · simp only [B, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg h1e.le]
        nlinarith [hε.1, hz.2]
      · exact norm_pos_iff.1 (by rw [norm_smul, Real.norm_of_nonneg h1e.le]; positivity)
    have hvp : Tendsto (fun ε : ℝ => v ((1 - ε) • p)) (𝓝[>] (0 : ℝ)) (𝓝 (v p)) :=
      (hv_c p ⟨hpB, norm_pos_iff.1 (by linarith)⟩).tendsto.comp ht_p
    have hvz : Tendsto (fun ε : ℝ => v ((1 - ε) • z)) (𝓝[>] (0 : ℝ)) (𝓝 (v z)) :=
      (hv_c z hz_nz).tendsto.comp ht_z
    have hlin : Tendsto (fun ε : ℝ => Dv z ((1 - ε) • (p - z)))
        (𝓝[>] (0 : ℝ)) (𝓝 (Dv z (p - z))) := by
      have hc : Continuous (fun ε : ℝ => Dv z ((1 - ε) • (p - z))) :=
        (Dv z).continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have hlhs : Tendsto (fun ε : ℝ =>
        ‖v ((1 - ε) • p) - v ((1 - ε) • z) - Dv z ((1 - ε) • (p - z))‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖v p - v z - Dv z (p - z)‖) :=
      ((hvp.sub hvz).sub hlin).norm
    have hrhs : Tendsto (fun ε : ℝ => c * ‖(1 - ε) • (p - z)‖)
        (𝓝[>] (0 : ℝ)) (𝓝 (c * ‖p - z‖)) := by
      have hc : Continuous (fun ε : ℝ => c * ‖(1 - ε) • (p - z)‖) :=
        continuous_const.mul (((continuous_const.sub continuous_id).smul continuous_const).norm)
      simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto_of_tendsto hlhs hrhs
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε_max_pos) hbound_eps)

/-- **CROWN JEWEL 3 — Outer-Shell Nonlinear Radial-Gauge Pushforward Diffeomorphism:**
Given any `C²` simple Herglotz radial index `n` on `B_R`, outer shell `0 < r₀ < R`, and any `C²`
symmetric 2-tensor `h` whose `#1483` radial gauge potential `v = radialGaugePotential n h Dh R`
yields a contraction cutoff field `F(z) = -(smoothRadialStepCutoff (r₀/2) r₀ ‖z‖) • v z` (`‖DF‖ ≤ θ
< 1` on `closedBall 0 R`), constructs the global `C¹` boundary-fixing & core-fixing diffeomorphism
`ψ_rad(z) = z + F(z)` of `closedBall 0 R` such that:
1. `ψ_rad` fixes `S²_R` AND fixes the entire inner core `closedBall 0 (r₀ / 2)` pointwise;
2. `riemBdryDist (pullbackMetric ψ_rad Dψ_rad (g₀ + h)) R x y = riemBdryDist (g₀ + h) R x y`;
3. On the entire outer shell `outerShell3D r₀ R`, the **entire linear radial component is killed**
   (`h z z w - conformalLieDeriv n n' v Dv z z w = 0`), leaving only the explicit **quadratic**
   radial residual! -/
theorem exists_outer_shell_radial_gauge_diffeo_3D
    {n ρ' : ℝ → ℝ} {r₀ R θ M_n M_n' L_n' M_Dh : ℝ}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dh : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {D2h : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1)
    (hMn : 0 ≤ M_n) (hMn' : 0 ≤ M_n') (hLn' : 0 ≤ L_n') (hMDh : 0 ≤ M_Dh)
    (hH : IsC2SimpleHerglotzRadial n R)
    (hρd : ∀ r ∈ Icc 0 R, HasDerivWithinAt (rho n) (ρ' r) (Icc 0 R) r)
    (hρ'c : ContinuousOn ρ' (Icc 0 R))
    (hh : IsC2Sym2TensorOnBall h Dh D2h R)
    (hDh_lip : ∀ z ∈ outerShell3D r₀ R, ∀ z' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), |h z' u w - h z u w| ≤ M_Dh * ‖z' - z‖ * ‖u‖ * ‖w‖)
    (hn_bd : ∀ r ∈ Icc (r₀ / 2) R, |n r| ≤ M_n)
    (hn'_bd : ∀ r ∈ Icc (r₀ / 2) R, |(r * ρ' r - rho n r) / r ^ 2| ≤ M_n')
    (hn'_lip : ∀ r₁ ∈ Icc (r₀ / 2) R, ∀ r₂ ∈ Icc (r₀ / 2) R,
      |(r₁ * ρ' r₁ - rho n r₁) / r₁ ^ 2 - (r₂ * ρ' r₂ - rho n r₂) / r₂ ^ 2| ≤
        L_n' * |r₁ - r₂|) :
    let v := radialGaugePotential n h Dh R
    let η : ℝ → ℝ := smoothRadialStepCutoff (r₀ / 2) r₀
    let η' : ℝ → ℝ := smoothRadialStepCutoffDeriv (r₀ / 2) r₀
    ∃ Dv : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ z ∈ outerShell3D (r₀ / 2) R,
        ‖-(η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z))‖ ≤ θ) →
      (∀ z ∈ outerShell3D r₀ R, ‖v z‖ ≤ r₀ / 2) →
      let ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun z => z - η ‖z‖ • v z
      let Dψ : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun z =>
        if ‖z‖ ≤ r₀ / 2 then ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
        else ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) -
          (η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z))
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (r₀ / 2), ψ z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
          riemBdryDist (pullbackMetric ψ Dψ (fun p => conformalMetric n p + h p)) R x y =
            riemBdryDist (fun p => conformalMetric n p + h p) R x y) ∧
      (∀ z ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
        |(pullbackMetric ψ Dψ (fun p => conformalMetric n p + h p) z - conformalMetric n z) z w| ≤
          ((M_n * M_n' / r₀ + M_n * L_n' + M_n' ^ 2) * ‖v z‖ ^ 2 +
            4 * M_n * M_n' * ‖v z‖ * ‖Dv z‖ +
            (2 * M_n * M_n' * ‖v z‖ + M_n ^ 2) * ‖Dv z‖ ^ 2 +
            (M_Dh * ‖v z‖ + ‖h (z - v z)‖ * (2 * ‖Dv z‖ + ‖Dv z‖ ^ 2))) * ‖z‖ * ‖w‖) := by
  dsimp only
  have hR : 0 < R := hr₀.trans hr₀R
  have hhalf_lt : r₀ / 2 < r₀ := half_lt_self hr₀
  obtain ⟨Dv, hv_c, hDv_c, hv_d_ball, hv_bdry, hLie⟩ :=
    exists_radial_gauge_potential_3D hR hH hρd hρ'c hh
  refine ⟨Dv, fun hDF_shell hv_small => ?_⟩
  let E3 := EuclideanSpace ℝ (Fin 3)
  let B := Metric.closedBall (0 : E3) R
  let Ω := outerShell3D (r₀ / 2) R
  let v := radialGaugePotential n h Dh R
  let η : ℝ → ℝ := smoothRadialStepCutoff (r₀ / 2) r₀
  let η' : ℝ → ℝ := smoothRadialStepCutoffDeriv (r₀ / 2) r₀
  let F : E3 → E3 := fun z => -(η ‖z‖ • v z)
  let DF : E3 → E3 →L[ℝ] E3 := fun z =>
    if ‖z‖ ≤ r₀ / 2 then 0 else
      -(η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z))
  have hv_d_B : ∀ z ∈ Ω, HasFDerivWithinAt v (Dv z) B z :=
    hasFDerivWithinAt_closedBall_of_ball_c1 hr₀ hR hv_c hDv_c hv_d_ball
  -- Now verify `closedBall_banach_diffeo_3D` hypotheses for `F(z) = -(η ‖z‖ • v z)`!
  have hF_zero_core : ∀ z : E3, ‖z‖ ≤ r₀ / 2 → F z = 0 := fun z hz => by
    simp only [F, η, smoothRadialStepCutoff_of_le hz, zero_smul, neg_zero]
  have hF_bdry : ∀ x ∈ Metric.sphere (0 : E3) R, F x = 0 := fun x hx => by
    simp only [F, v, hv_bdry x hx, smul_zero, neg_zero]
  have hF_d : ∀ z ∈ B, HasFDerivWithinAt F (DF z) B z := by
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (r₀ / 2) with hlt | heq | hgt
    · rw [show DF z = 0 by simp [DF, hlt.le]]
      have hopen : {p : E3 | ‖p‖ < r₀ / 2} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (hasFDerivWithinAt_const (0 : E3) z B).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => hF_zero_core p (le_of_lt hp))
        (hF_zero_core z hlt.le)
    · rw [show DF z = 0 by simp [DF, heq.le]]
      have hz_Ω : z ∈ Ω := ⟨heq.ge, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hη_d : HasFDerivWithinAt (fun p : E3 => η ‖p‖) (0 : E3 →L[ℝ] ℝ) B z := by
        have h1 := (smoothRadialStepCutoff_hasDerivAt hhalf_lt ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)
        rw [smoothRadialStepCutoffDeriv_of_le heq.le, zero_smul] at h1
        exact h1.hasFDerivWithinAt
      have hsm := (hη_d.smul (hv_d_B z hz_Ω)).neg
      dsimp only [η] at hsm
      rw [smoothRadialStepCutoff_of_le heq.le, zero_smul, ContinuousLinearMap.zero_smulRight,
        add_zero, neg_zero] at hsm
      exact hsm
    · rw [show DF z = -(η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)) by
        simp [DF, not_le.2 hgt]]
      have hz_Ω : z ∈ Ω := ⟨hgt.le, hzR⟩
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (by linarith)
      have hη_d : HasFDerivWithinAt (fun p : E3 => η ‖p‖)
          (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)) B z :=
        ((smoothRadialStepCutoff_hasDerivAt hhalf_lt ‖z‖).comp_hasFDerivAt z
          (hasFDerivAt_norm_unit hz_ne)).hasFDerivWithinAt
      exact (hη_d.smul (hv_d_B z hz_Ω)).neg
  have hDF_c : ContinuousOn DF B := by
    have hΩ_sub : Ω ⊆ B \ {0} := fun z hz =>
      ⟨by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.2,
        norm_pos_iff.1 (lt_of_lt_of_le (half_pos hr₀) hz.1)⟩
    have hω_c : ContinuousOn (fun z : E3 => ‖z‖⁻¹ • z) Ω :=
      (continuous_norm.continuousOn.inv₀
        fun z (hz : z ∈ Ω) => (lt_of_lt_of_le (half_pos hr₀) hz.1).ne').smul continuousOn_id
    have hη_c : Continuous (fun z : E3 => η ‖z‖) :=
      (continuous_iff_continuousAt.2 fun r =>
        (smoothRadialStepCutoff_hasDerivAt hhalf_lt r).continuousAt).comp continuous_norm
    have hη'_c : Continuous (fun z : E3 => η' ‖z‖) :=
      (smoothRadialStepCutoffDeriv_continuous hhalf_lt).comp continuous_norm
    let Dpos : E3 → E3 →L[ℝ] E3 := fun z =>
      -(η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z))
    have hDpos_c : ContinuousOn Dpos Ω := by
      have h1 : ContinuousOn (fun z : E3 => η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)) Ω :=
        clm_continuousOn_smul hη'_c.continuousOn ((innerSL ℝ).continuous.comp_continuousOn hω_c)
      have h2 : ContinuousOn
          (fun z : E3 => (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)) Ω :=
        clm_continuousOn_smulRight h1 (hv_c.mono hΩ_sub)
      exact clm_continuousOn_neg
        (clm_continuousOn_add (clm_continuousOn_smul hη_c.continuousOn (hDv_c.mono hΩ_sub)) h2)
    intro z hz
    have hzR : ‖z‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    rcases lt_trichotomy ‖z‖ (r₀ / 2) with hlt | heq | hgt
    · have hopen : {p : E3 | ‖p‖ < r₀ / 2} ∈ 𝓝 z :=
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt
      exact (continuousWithinAt_const (b := (0 : E3 →L[ℝ] E3))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => by simp [DF, le_of_lt (show ‖p‖ < r₀ / 2 from hp)])
        (by simp [DF, hlt.le])
    · have hz_Ω : z ∈ Ω := ⟨heq.ge, hzR⟩
      have hDpos0 : Dpos z = 0 := by
        ext w
        simp [Dpos, η, η', heq, smoothRadialStepCutoff_of_le le_rfl,
          smoothRadialStepCutoffDeriv_of_le le_rfl]
      rw [Metric.continuousWithinAt_iff]
      intro ε hε
      obtain ⟨η0, hη0, h⟩ := Metric.continuousWithinAt_iff.1 (hDpos_c z hz_Ω) ε hε
      refine ⟨η0, hη0, fun p hp hdp => ?_⟩
      have hpR : ‖p‖ ≤ R := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp
      rw [show DF z = 0 by simp [DF, heq.le]]
      by_cases hle : ‖p‖ ≤ r₀ / 2
      · rw [show DF p = 0 by simp [DF, hle], dist_self]; exact hε
      · push Not at hle
        rw [show DF p = Dpos p by simp [DF, Dpos, not_le.2 hle], ← hDpos0]
        exact h ⟨hle.le, hpR⟩ hdp
    · have hz_Ω : z ∈ Ω := ⟨hgt.le, hzR⟩
      have hopen : {p : E3 | r₀ / 2 < ‖p‖} ∈ 𝓝 z :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hgt
      have hcont_at : ContinuousWithinAt Dpos B z := by
        have hsub : 𝓝[B] z ≤ 𝓝[Ω] z :=
          nhdsWithin_le_iff.2 (Filter.mem_of_superset
            (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds hopen)) fun p hp =>
              ⟨le_of_lt (show r₀ / 2 < ‖p‖ from hp.2),
                by simpa [B, Metric.mem_closedBall, dist_zero_right] using hp.1⟩)
        exact (hDpos_c z hz_Ω).mono_left hsub
      exact hcont_at.congr_of_eventuallyEq
        (Filter.eventually_of_mem (nhdsWithin_le_nhds hopen)
          fun p hp => by simp [DF, Dpos, not_le.2 (show r₀ / 2 < ‖p‖ from hp)])
        (by simp [DF, Dpos, not_le.2 hgt])
  have hDF_bd : ∀ z ∈ B, ‖DF z‖ ≤ θ := fun z hz => by
    by_cases hle : ‖z‖ ≤ r₀ / 2
    · rw [show DF z = 0 by simp [DF, hle], norm_zero]; exact hθ_nn
    · push Not at hle
      rw [show DF z = -(η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)) by
        simp [DF, not_le.2 hle]]
      exact hDF_shell z ⟨hle.le, by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz⟩
  obtain ⟨ψInv, DψInv, hmaps, hmapsInv, hψ_d, hψInv_d, hDψ_c, hDψInv_c, hcomp, _, hDcomp,
    hbdry, hbdryInv, hcore⟩ :=
    closedBall_banach_diffeo_3D hR hθ_nn hθ_lt hF_d hDF_c hDF_bd hF_bdry
  have hψ_eq : (fun z => z + F z) = fun z => z - η ‖z‖ • v z := by
    funext z; simp only [F, sub_eq_add_neg]
  have hDψ_eq : (fun z => ContinuousLinearMap.id ℝ E3 + DF z) = fun z =>
      if ‖z‖ ≤ r₀ / 2 then ContinuousLinearMap.id ℝ E3
      else ContinuousLinearMap.id ℝ E3 -
        (η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)) := by
    funext z
    by_cases hle : ‖z‖ ≤ r₀ / 2
    · simp [DF, hle]
    · simp [DF, hle, sub_eq_add_neg]
  refine ⟨fun x hx => by
      have h1 := hbdry x hx
      simpa only [F, η, v, sub_eq_add_neg] using h1,
    fun z hz => by
      have hz_le : ‖z‖ ≤ r₀ / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have h1 := (hcore z (by simp only [Metric.mem_closedBall, dist_zero_right]; linarith)
        (hF_zero_core z hz_le)).1
      simpa only [F, η, v, sub_eq_add_neg] using h1,
    fun x hx y hy => by
      rw [← hψ_eq, ← hDψ_eq]
      exact riemBdryDist_diffeo_invariant (fun z => z + F z) ψInv
        (fun z => ContinuousLinearMap.id ℝ E3 + DF z) DψInv (fun p => conformalMetric n p + h p)
        hmaps hmapsInv hψ_d hψInv_d hDψ_c hDψInv_c hcomp
        (fun z hz u => by simpa using congrArg (fun L => L u) (hDcomp z hz))
        hbdry hbdryInv hx hy, ?_⟩
  intro z hz w
  have hz_gt : ¬ (‖z‖ ≤ r₀ / 2) := by linarith [hz.1]
  have hη1 : η ‖z‖ = 1 := smoothRadialStepCutoff_of_ge hhalf_lt hz.1
  have hη'0 : η' ‖z‖ = 0 := smoothRadialStepCutoffDeriv_of_ge hhalf_lt hz.1
  have hψz : z - η ‖z‖ • v z = z - v z := by rw [hη1, one_smul]
  have hDψz : (if ‖z‖ ≤ r₀ / 2 then ContinuousLinearMap.id ℝ E3
      else ContinuousLinearMap.id ℝ E3 -
        (η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z))) =
      ContinuousLinearMap.id ℝ E3 - Dv z := by
    simp only [hz_gt, ↓reduceIte, hη1, hη'0, one_smul, zero_smul,
      ContinuousLinearMap.zero_smulRight, add_zero]
  have hψ_inB : ‖z - v z‖ ≤ R := by
    have h1 := hmaps z (by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz.2)
    dsimp only [F] at h1
    rw [← sub_eq_add_neg, hψz] at h1
    simpa [Metric.mem_closedBall, dist_zero_right] using h1
  let n' : ℝ → ℝ := fun r => (r * ρ' r - rho n r) / r ^ 2
  have hn_d : ∀ r ∈ Icc (r₀ / 2) R, HasDerivWithinAt n (n' r) (Icc (r₀ / 2) R) r := by
    intro r hr
    by_cases hrR : r < R
    · exact (hasDerivAt_index_of_rho_deriv
        (lt_of_lt_of_le (half_pos hr₀) hr.1) hrR hρd).hasDerivWithinAt
    · have heq : r = R := le_antisymm hr.2 (not_lt.1 hrR)
      subst r
      -- `n r = rho n r / r` on `Icc (r₀/2) R` where `r > 0`!
      have hrho_eq : ∀ s ∈ Icc (r₀ / 2) R, n s = rho n s / s := fun s hs => by
        have hs0 : s ≠ 0 := (lt_of_lt_of_le (half_pos hr₀) hs.1).ne'
        unfold rho; field_simp [hs0]
      have hd_rho : HasDerivWithinAt (rho n) (ρ' R) (Icc (r₀ / 2) R) R :=
        (hρd R ⟨hR.le, le_rfl⟩).mono (Icc_subset_Icc_left (half_pos hr₀).le)
      have hd_div := hd_rho.div (hasDerivWithinAt_id R (Icc (r₀ / 2) R)) hR.ne'
      have hcongr := hd_div.congr hrho_eq (hrho_eq R ⟨by linarith, le_rfl⟩)
      convert hcongr using 1
      simp only [id_eq, n']; ring
  have hcancel : h z z w - conformalLieDeriv n n' v Dv z z w = 0 := by
    have hz_nz : z ∈ Metric.closedBall (0 : E3) R \ {0} :=
      ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hz.2,
        norm_pos_iff.1 (lt_of_lt_of_le hr₀ hz.1)⟩
    rw [hLie z hz_nz w, sub_self]
  have htay := pullbackMetric_sub_conformal_taylor_3D (n := n) (n' := n') (h := h) (v := v)
    (Dv := Dv) hr₀ hMn hMn' hLn' hMDh hz (hv_small z hz) hψ_inB hn_d hn_bd hn'_bd hn'_lip
    (fun a b => by
      have h1 := hDh_lip z hz (z - v z)
        (by simpa [Metric.mem_closedBall, dist_zero_right] using hψ_inB) a b
      simpa [sub_sub_cancel_left, norm_neg] using h1) z w
  dsimp only at htay
  rw [hcancel, sub_zero] at htay
  have hpb_eq : pullbackMetric (fun z => z - η ‖z‖ • v z)
      (fun z => if ‖z‖ ≤ r₀ / 2 then ContinuousLinearMap.id ℝ E3
        else ContinuousLinearMap.id ℝ E3 -
          (η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)))
      (fun p => conformalMetric n p + h p) z z w =
      pullbackMetric (fun p => p - v p)
        (fun p => ContinuousLinearMap.id ℝ E3 - Dv p)
        (fun p => conformalMetric n p + h p) z z w := by
    simp only [pullbackMetric_apply, hψz, hDψz]
  simp only [sub_apply]
  change |pullbackMetric (fun z => z - η ‖z‖ • v z)
      (fun z => if ‖z‖ ≤ r₀ / 2 then ContinuousLinearMap.id ℝ E3
        else ContinuousLinearMap.id ℝ E3 -
          (η ‖z‖ • Dv z + (η' ‖z‖ • innerSL ℝ (‖z‖⁻¹ • z)).smulRight (v z)))
      (fun p => conformalMetric n p + h p) z z w -
    conformalMetric n z z w| ≤ _
  rw [hpb_eq]
  exact htay

/-! ### Concrete Non-Conformal 3D Boundary-Normal Gauge Witness on Curved `quadIndex 1 10` -/

/-- Spatially varying, non-conformal, non-diagonal radial-normal symmetric 2-tensor
`ε * ⟨z, u⟩ * ⟨z, w⟩` on `ℝ³`: vanishes tangentially on every sphere `S²_R`, has all 6 components
nonzero off the coordinate axes, and alters the normal metric component by `ε * R²`! -/
noncomputable def radialNormalPerturb3D (ε : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ε • (innerSL ℝ z).smulRight (innerSL ℝ z)

@[simp]
theorem radialNormalPerturb3D_apply (ε : ℝ) (z u w : EuclideanSpace ℝ (Fin 3)) :
    radialNormalPerturb3D ε z u w = ε * (inner ℝ z u * inner ℝ z w) := by
  simp only [radialNormalPerturb3D, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- **Concrete Non-Conformal 3D Boundary-Normal Gauge Witness around Curved `quadIndex 1 10`:**
For the spatially varying non-conformal metric `g_ε(z) = (1 + 10 ‖z‖²)² I + ε (z·dx) ⊗ (z·dx)` on
`B_1` (`|ε| < 1 / 2`), `exists_boundary_normal_gauge_diffeo_3D` unconditionally constructs a global
`C¹` boundary-fixing and core-fixing diffeomorphism `(ψ, Dψ)` of `closedBall 0 1` preserving
`riemBdryDist` identically while pulling `g_ε` into **EXACT 6-component boundary-normal gauge**
`pullbackMetric ψ Dψ g_ε x u w = conformalMetric (quadIndex 1 10) x u w` on ALL of `S²_1`! -/
theorem quadIndex_boundary_normal_gauge_witness_3D {ε : ℝ} (hε : |ε| < 1 / 2) :
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun z => conformalMetric (quadIndex 1 10) z + radialNormalPerturb3D ε z
    let g₂ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      conformalMetric (quadIndex 1 10)
    ∃ (δ : ℝ) (ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (Dψ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      0 < δ ∧ δ ≤ 1 / 2 ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, ψ x = x ∧ ψInv x = x) ∧
      (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) (1 - δ), ψ z = z ∧ ψInv z = z) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          riemBdryDist (pullbackMetric ψ Dψ g₁) 1 x y = riemBdryDist g₁ 1 x y) ∧
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ u w : EuclideanSpace ℝ (Fin 3),
          pullbackMetric ψ Dψ g₁ x u w = g₂ x u w) := by
  dsimp only
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun z => conformalMetric (quadIndex 1 10) z + radialNormalPerturb3D ε z
  let g₂ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    conformalMetric (quadIndex 1 10)
  have hq_ge1 : ∀ r : ℝ, 1 ≤ quadIndex 1 10 r := fun r => by
    unfold quadIndex; nlinarith [sq_nonneg r]
  have hg₁_symm : ∀ z ∈ B, ∀ a b : EuclideanSpace ℝ (Fin 3), g₁ z a b = g₁ z b a :=
    fun z _ a b => by
      simp only [g₁, add_apply, conformalMetric_apply, radialNormalPerturb3D_apply, real_inner_comm]
      ring
  have hg₂_symm : ∀ z ∈ B, ∀ a b : EuclideanSpace ℝ (Fin 3), g₂ z a b = g₂ z b a :=
    fun z _ a b => by
      simp only [g₂, conformalMetric_apply, real_inner_comm]
  have hg₁_lo : ∀ z ∈ B, ∀ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g₁ z v v := by
    intro z hz v
    have hz1 : ‖z‖ ≤ 1 := by simpa [B, Metric.mem_closedBall, dist_zero_right] using hz
    have hq : 1 ≤ quadIndex 1 10 ‖z‖ ^ 2 := by nlinarith [hq_ge1 ‖z‖]
    have hcs : inner ℝ z v ^ 2 ≤ ‖v‖ ^ 2 := by
      have h1 := abs_real_inner_le_norm z v
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs, mul_pow] at h2
      have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
      nlinarith [sq_nonneg ‖v‖]
    have hpert : |ε * (inner ℝ z v * inner ℝ z v)| ≤ (1 / 2 : ℝ) * ‖v‖ ^ 2 := by
      rw [abs_mul, ← sq, abs_of_nonneg (sq_nonneg (inner ℝ z v))]
      exact mul_le_mul hε.le hcs (sq_nonneg _) (by norm_num)
    simp only [g₁, add_apply, conformalMetric_self, radialNormalPerturb3D_apply]
    nlinarith [(abs_le.1 hpert).1, sq_nonneg ‖v‖]
  have hg₂_lo : ∀ z ∈ B, ∀ v : EuclideanSpace ℝ (Fin 3), (1 / 2 : ℝ) * ‖v‖ ^ 2 ≤ g₂ z v v := by
    intro z _ v
    have hq : 1 ≤ quadIndex 1 10 ‖z‖ ^ 2 := by nlinarith [hq_ge1 ‖z‖]
    simp only [g₂, conformalMetric_self]
    nlinarith [sq_nonneg ‖v‖]
  have hg₂_c : ContinuousOn g₂ B := by
    have hsc : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => quadIndex 1 10 ‖z‖ ^ 2) :=
      ((continuous_const.add (continuous_const.mul (continuous_norm.pow 2))).pow 2)
    have heq : g₂ = fun z => (quadIndex 1 10 ‖z‖ ^ 2) • innerSL ℝ := by
      funext z; ext u w
      simp only [g₂, conformalMetric_apply, smul_apply, smul_eq_mul]; rfl
    rw [heq]; exact (hsc.smul continuous_const).continuousOn
  have hg₁_c : ContinuousOn g₁ B :=
    clm_continuousOn_add hg₂_c (innerSL_smulRight_innerSL_continuous ε).continuousOn
  let Dg₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun z a b =>
    (40 * (1 + 10 * ‖z‖ ^ 2) * inner ℝ a b) • innerSL ℝ z
  let Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := fun z a b =>
    Dg₂ z a b + ε • (inner ℝ z b • innerSL ℝ a + inner ℝ z a • innerSL ℝ b)
  have hg₂_d : ∀ z ∈ B, ∀ a b : EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun p => g₂ p a b) (Dg₂ z a b) B z := by
    intro z _ a b
    have hsq : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ‖p‖ ^ 2) (2 • innerSL ℝ z) z := by
      have h := ((hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => (real_inner_self_eq_norm_sq p).symm)
      convert h using 1
      ext v; simp [two_smul, innerSL_apply_apply, real_inner_comm]
    have hq_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => (1 + 10 * ‖p‖ ^ 2) ^ 2)
        ((40 * (1 + 10 * ‖z‖ ^ 2)) • innerSL ℝ z) z := by
      have h1 : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => 1 + 10 * ‖p‖ ^ 2)
          ((20 : ℝ) • innerSL ℝ z) z := by
        have h := (hsq.const_mul 10).const_add 1
        convert h using 1
        ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
      have h2 := h1.pow 2
      convert h2 using 1
      ext v; simp only [smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
    have h3 : HasFDerivAt
        (fun p : EuclideanSpace ℝ (Fin 3) => (1 + 10 * ‖p‖ ^ 2) ^ 2 * inner ℝ a b)
        (Dg₂ z a b) z := by
      have h := hq_d.mul_const (inner ℝ a b)
      convert h using 1
      ext v; simp only [Dg₂, smul_apply, smul_eq_mul, innerSL_apply_apply]; ring
    have hg₂_eq : (fun p : EuclideanSpace ℝ (Fin 3) => g₂ p a b) =
        fun p => (1 + 10 * ‖p‖ ^ 2) ^ 2 * inner ℝ a b := by
      funext p; simp only [g₂, conformalMetric_apply, quadIndex]
    rw [hg₂_eq]
    exact h3.hasFDerivWithinAt
  have hg₁_d : ∀ z ∈ B, ∀ a b : EuclideanSpace ℝ (Fin 3),
      HasFDerivWithinAt (fun p => g₁ p a b) (Dg₁ z a b) B z := by
    intro z hz a b
    have hp_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ε * (inner ℝ p a * inner ℝ p b))
        (ε • (inner ℝ z b • innerSL ℝ a + inner ℝ z a • innerSL ℝ b)) z := by
      have ha : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ p a) (innerSL ℝ a) z :=
        (innerSL ℝ a).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => real_inner_comm a p)
      have hb : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ p b) (innerSL ℝ b) z :=
        (innerSL ℝ b).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun p => real_inner_comm b p)
      have hprod := (ha.mul hb).const_mul ε
      convert hprod using 1
      ext v
      simp only [smul_apply, add_apply, smul_eq_mul, innerSL_apply_apply]
      ring
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) => g₁ p a b) =
        fun p => g₂ p a b + ε * (inner ℝ p a * inner ℝ p b) := by
      funext p; simp only [g₁, g₂, add_apply, radialNormalPerturb3D_apply]
    rw [heq]
    exact (hg₂_d z hz a b).add hp_d.hasFDerivWithinAt
  have hDg₂_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₂ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) B := by
    intro i j
    dsimp only [Dg₂]
    exact (((continuous_const.mul (continuous_const.add
      (continuous_const.mul (continuous_norm.pow 2)))).mul continuous_const).smul
      (innerSL ℝ).continuous).continuousOn
  have hDg₁_c : ∀ i j : Fin 3, ContinuousOn
      (fun z : EuclideanSpace ℝ (Fin 3) =>
        Dg₁ z (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) B := by
    intro i j
    dsimp only [Dg₁]
    have h1 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) =>
        inner ℝ z (EuclideanSpace.single j (1 : ℝ)) •
          innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) B :=
      clm_continuousOn_smul
        (continuous_id.inner
          (continuous_const (y := EuclideanSpace.single j (1 : ℝ)))).continuousOn
        continuousOn_const
    have h2 : ContinuousOn (fun z : EuclideanSpace ℝ (Fin 3) =>
        inner ℝ z (EuclideanSpace.single i (1 : ℝ)) •
          innerSL ℝ (EuclideanSpace.single j (1 : ℝ))) B :=
      clm_continuousOn_smul
        (continuous_id.inner
          (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))).continuousOn
        continuousOn_const
    exact clm_continuousOn_add (hDg₂_c i j)
      ((continuous_const_smul ε).comp_continuousOn (clm_continuousOn_add h1 h2))
  have htan : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        inner ℝ u x = 0 → inner ℝ w x = 0 → g₁ x u w = g₂ x u w := fun x _ u w hu _ => by
    simp only [g₁, g₂, add_apply, radialNormalPerturb3D_apply, real_inner_comm u x, hu,
      zero_mul, mul_zero, add_zero]
  have hdisp : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖boundaryNormalDisp3D g₁ g₂ 1 x‖ ≤ 1 / 2 := by
    intro x hx
    have hx1 : ‖x‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hx
    have hxB : x ∈ B := Metric.sphere_subset_closedBall hx
    have hq1 : quadIndex 1 10 1 ^ 2 = 121 := by unfold quadIndex; norm_num
    have hG1x : metricOp3D g₁ x x = (121 + ε) • x := by
      apply ext_inner_right ℝ
      intro w
      rw [inner_metricOp3D_eq (hg₁_symm x hxB), real_inner_smul_left]
      simp only [g₁, add_apply, conformalMetric_apply, radialNormalPerturb3D_apply,
        real_inner_self_eq_norm_sq, hx1, hq1, one_pow, one_mul]
      ring
    have hG2x : metricOp3D g₂ x x = (121 : ℝ) • x := by
      apply ext_inner_right ℝ
      intro w
      rw [inner_metricOp3D_eq (hg₂_symm x hxB), real_inner_smul_left]
      simp only [g₂, conformalMetric_apply, hx1, hq1]
    have hc1_pos : (0 : ℝ) < 121 + ε := by linarith [(abs_lt.1 hε).1]
    have hinv1 : metricOp3DInv g₁ x x = (121 + ε)⁻¹ • x := by
      have h1 := metricOp3D_inv_mul_apply (by norm_num) (hg₁_symm x hxB) (hg₁_lo x hxB) x
      rw [hG1x, map_smul] at h1
      have := congrArg (fun v => (121 + ε)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ hc1_pos.ne', one_smul] using this
    have hinv2 : metricOp3DInv g₂ x x = (121 : ℝ)⁻¹ • x := by
      have h1 := metricOp3D_inv_mul_apply (by norm_num) (hg₂_symm x hxB) (hg₂_lo x hxB) x
      rw [hG2x, map_smul] at h1
      have := congrArg (fun v => (121 : ℝ)⁻¹ • v) h1
      simpa [smul_smul, inv_mul_cancel₀ (by norm_num : (121 : ℝ) ≠ 0), one_smul] using this
    have hxx : inner ℝ x x = 1 := by rw [real_inner_self_eq_norm_sq, hx1, one_pow]
    have hdisp_eq : boundaryNormalDisp3D g₁ g₂ 1 x = (√(121 / (121 + ε)) - 1) • x := by
      simp only [boundaryNormalDisp3D, boundaryNormalTarget3D, inv_one, one_smul, hinv1, hinv2,
        real_inner_smul_right, hxx, mul_one, inv_inv]
      have hrew : (121 : ℝ) • (121 : ℝ)⁻¹ • x = x := by rw [smul_smul]; norm_num
      rw [hrew, sub_self, zero_add, smul_smul, sub_smul, one_smul]
      congr 1
      have hpos1 : (0 : ℝ) < (121 + ε)⁻¹ * 121⁻¹ := by positivity
      have hsq : ((√((121 + ε)⁻¹ * 121⁻¹))⁻¹ * (121 + ε)⁻¹) ^ 2 = 121 / (121 + ε) := by
        rw [mul_pow, inv_pow, Real.sq_sqrt hpos1.le]
        field_simp [hc1_pos.ne']
      have hnn : 0 ≤ (√((121 + ε)⁻¹ * 121⁻¹))⁻¹ * (121 + ε)⁻¹ := by positivity
      rw [← hsq, Real.sqrt_sq hnn]
    rw [hdisp_eq, norm_smul, Real.norm_eq_abs, hx1, mul_one, abs_le]
    have hlo_sq : (1 / 2 : ℝ) ^ 2 ≤ 121 / (121 + ε) := by
      rw [le_div_iff₀ hc1_pos]; linarith [(abs_lt.1 hε).2]
    have hhi_sq : 121 / (121 + ε) ≤ (3 / 2 : ℝ) ^ 2 := by
      rw [div_le_iff₀ hc1_pos]; linarith [(abs_lt.1 hε).1]
    have hlo : (1 / 2 : ℝ) ≤ √(121 / (121 + ε)) := by
      have := Real.sqrt_le_sqrt hlo_sq; rwa [Real.sqrt_sq (by norm_num)] at this
    have hhi : √(121 / (121 + ε)) ≤ 3 / 2 := by
      have := Real.sqrt_le_sqrt hhi_sq; rwa [Real.sqrt_sq (by norm_num)] at this
    constructor <;> linarith
  obtain ⟨δ, ψ, ψInv, Dψ, _, hδ_pos, hδ_le, _, _, _, _, _, _, _, _, _, hbdry, hcore,
    hdist_inv, hmatch⟩ :=
    exists_boundary_normal_gauge_diffeo_3D one_pos (by norm_num) hg₁_symm hg₂_symm hg₁_lo hg₂_lo
      hg₁_c hg₂_c hg₁_d hg₂_d hDg₁_c hDg₂_c htan hdisp
  exact ⟨δ, ψ, ψInv, Dψ, hδ_pos, hδ_le, hbdry, hcore, hdist_inv, hmatch⟩

end

end MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
