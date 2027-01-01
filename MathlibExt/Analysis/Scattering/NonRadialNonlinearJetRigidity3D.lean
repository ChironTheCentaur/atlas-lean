/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

/-!
# Arbitrary-Amplitude Nonlinear Non-Radial 3D Boundary-Jet Determination & Core-Free
Radially Analytic Outer-Shell Boundary Rigidity (`NC-6`)

This module upgrades Track NC from linearized grazing X-ray integrals (`NC-5`) to **EXACT,
NON-PERTURBATIVE, ARBITRARY-AMPLITUDE NONLINEAR BOUNDARY RIGIDITY** between **TWO arbitrary
non-radial, non-conformal** `C¹` symmetric positive-definite 3D metrics `(g₀, Dg₀)` and `(g₁, Dg₁)`
on `outerShell3D r₀ R = {z ∈ ℝ³ | r₀ ≤ ‖z‖ ≤ R}`, directly from true nonlinear Riemannian boundary
distances `riemBdryDist g₀ R` vs `riemBdryDist g₁ R` — with:
- **ZERO linearization** (true nonlinear `riemBdryDist` on `S²_R × S²_R`),
- **ZERO smallness assumption** on the finite-amplitude metric difference `g₁ - g₀`,
- **ZERO radial symmetry** on EITHER `g₀` or `g₁`,
- **ZERO finite angular bandlimit**, and
- **ZERO assumption on any interior trapping core `‖x‖ < r₀`**.

**What is assumed.** The rigidity theorems of Section 3 have these hypotheses:
- the convexity condition `(3 / (2 * cᵢ)) * M_Dgᵢ * R < 1` for both metrics, a bound on their
  gradients that strongly curved metrics do not meet;
- radial gauge of `g₁ - g₀` (`hJ_rad`, through the series);
- radial real-analyticity of `g₁ - g₀` on the shell (`htaylor`, `hseries`);
- unit-speed minimizing grazing geodesics of both metrics through every tangent direction and depth
  (`hgraz₀`, `hgraz₁`). Their existence is not proved here.

"Arbitrary amplitude" is about the size of `g₁ - g₀`, not of its derivatives.

## Key Mathematical Mechanism: Exact `√`-Concavity + Grazing Peeling

Along any unit-speed minimizing grazing `g₀`-geodesic `γ` on `Icc (-τ) τ` staying in
`outerShell3D r₀ R`, exact concavity `√(1 + b) ≤ 1 + b / 2` (holding for ALL `1 + b ≥ 0` with
ZERO quadratic remainder and ZERO smallness!) implies:
  `riemBdryDist g₁ R (γ (-τ)) (γ τ) ≤ 2 * τ + (1 / 2) * ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt`.
Consequently, `riemBdryDist g₀ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)` forces
the exact one-sided X-ray lower bound `-2 * B ≤ ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt` (and
`0 ≤ ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt` when `B = 0`).

## Main Results

1. **Section 1 — Non-Perturbative `√`-Concavity Along General Non-Radial Grazing Geodesics:**
   - `nonradialGrazingToAdmissible3D`: affine `[0, 1]` reparametrization of a grazing `g₀`-geodesic.
   - `nonradial_grazing_concavity_dist_upper_3D`: exact zero-remainder distance upper bound.
   - `nonradial_grazing_dist_noisy_implies_xray_lower_3D`,
     `nonradial_grazing_dist_ge_implies_xray_nonneg_3D`: exact one-sided nonlinear-to-X-ray bounds.
2. **Section 2 — One-Sided Arbitrary-Amplitude Nonlinear Boundary Stability & Order-`m` Jet
   Positivity:**
   - `nonradial_nonlinear_bdry_one_sided_tan_stability_3D`: quantitative `1/2`-Hölder one-sided
     tangential stability `-(g₁ z v v - g₀ z v v) ≤ C_bdry * (B^{1/2} (M_h + M_Dh)^{1/2} + B)`
     directly from noisy nonlinear `riemBdryDist`, with ZERO radial gauge and ZERO smallness!
   - `nonradial_nonlinear_bdry_holder_stability_3D`: full two-sided `1/2`-Hölder operator-norm
     boundary stability `‖g₁ z - g₀ z‖ ≤ C_tot * (B^{1/2} (M_h + M_Dh)^{1/2} + B)` in radial gauge.
   - `nonradial_nonlinear_order_m_jet_nonneg_3D`: one-sided arbitrary-amplitude nonlinear order-`m`
     jet positivity `0 ≤ h_m v v` (`∀ v ⊥ z, ‖v‖ = 1`) from `riemBdryDist g₀ ≤ riemBdryDist g₁`.
3. **Section 3 — Arbitrary-Amplitude Nonlinear All-Order Jet Determination, Radially Analytic
   Outer-Shell Boundary Rigidity & Diffeomorphism Form:**
   - `nonradial_nonlinear_all_order_jets_vanish_3D`: strong induction combining forward `(g₀, g₁)`
     and reverse `(g₁, g₀)` grazing peeling gives `∀ m : ℕ, J m = 0` with ZERO smallness!
   - `nonradial_nonlinear_outer_shell_analytic_rigidity_3D`: equal nonlinear boundary distances
     force `∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x` identically on ALL of `outerShell3D r₀ R`!
   - `nonradial_nonlinear_diffeo_outer_shell_rigidity_3D`: for a given boundary-fixing radial
     gauge `ψ`, the pullback form `∀ x ∈ outerShell3D r₀ R, pullbackMetric ψ Dψ g₁ x = g₀ x` fused
     with `riemBdryDist_diffeo_invariant`.
4. **Section 4 — Concrete Non-Radial, Off-Diagonal Anisotropic Curved 3D Pair Witness:**
   - `nonRadialAnisoCurvedMetric3D_pair_nonlinear_rigidity_witness_3D`: instantiates quantitative
     nonlinear `1/2`-Hölder parameter stability `|ε₂ - ε₁| ≤ C * (B^{1/2} + B)`, exact parameter
     rigidity `ε₁ = ε₂`, and full radially analytic nonlinear outer-shell rigidity on pairs of
     genuinely non-radial, off-diagonal curved 3D metrics `nonRadialAnisoCurvedMetric3D ε₁` vs
     `nonRadialAnisoCurvedMetric3D ε₂` (`|ε₁|, |ε₂| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`.
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D
open MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
open MathlibExt.Analysis.Scattering.NonRadialGrazingJetRigidity3D

namespace MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D

set_option autoImplicit false

@[expose] public section

private lemma sym2_opNorm_neg_le
    {T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hT : ‖T‖ ≤ M) : ‖-T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [neg_apply, Real.norm_eq_abs, abs_neg]
  have h1 := ContinuousLinearMap.le_opNorm₂ T u w
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hT (norm_nonneg u)) (norm_nonneg w))

/-! ## Section 1: Exact Non-Perturbative `√`-Concavity Along Non-Radial Grazing Geodesics -/

/-- Affine `[0, 1]` reparametrization `s ↦ γ ((2 * τ) * s + (-τ))` turning any non-radial grazing
geodesic `γ` on `Icc (-τ) τ` into an `AdmissibleRadialCurve R (γ (-τ)) (γ τ)`. -/
noncomputable def nonradialGrazingToAdmissible3D {r₀ R τ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ) :
    AdmissibleRadialCurve R (γ (-τ)) (γ τ) where
  γ := fun s => γ ((2 * τ) * s + (-τ))
  γ' := fun s => (2 * τ) • γ' ((2 * τ) * s + (-τ))
  hasDeriv := fun s hs => by
    have hmaps : MapsTo (fun u : ℝ => (2 * τ) * u + (-τ)) (Icc 0 1) (Icc (-τ) τ) := fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2, hgeo.hτ]
    have hφ_d : HasDerivWithinAt (fun u : ℝ => (2 * τ) * u + (-τ)) (2 * τ) (Icc 0 1) s := by
      have h1 : HasDerivAt (fun u : ℝ => (2 * τ) * u + (-τ)) (2 * τ) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 * τ)).add_const (-τ)
      exact h1.hasDerivWithinAt
    exact (hgeo.hasDeriv_γ _ (hmaps hs)).scomp s hφ_d hmaps
  cont_deriv := by
    have hmaps : MapsTo (fun u : ℝ => (2 * τ) * u + (-τ)) (Icc 0 1) (Icc (-τ) τ) := fun u hu => by
      constructor <;> nlinarith [hu.1, hu.2, hgeo.hτ]
    have hφ_c : ContinuousOn (fun u : ℝ => (2 * τ) * u + (-τ)) (Icc 0 1) := by fun_prop
    exact (continuous_const_smul (2 * τ)).continuousOn.comp (hgeo.cont_γ'.comp hφ_c hmaps)
      (mapsTo_univ _ _)
  in_ball := fun s hs => by
    have ht : (2 * τ) * s + (-τ) ∈ Icc (-τ) τ := by
      constructor <;> nlinarith [hs.1, hs.2, hgeo.hτ]
    exact (hgeo.in_shell _ ht).2
  start_eq := by simp
  end_eq := by congr 1; ring

/-- **Exact Non-Perturbative `√`-Concavity Upper Bound Along General Non-Radial Grazing Geodesics:**
for ANY unit-speed grazing `g₀`-geodesic `γ` on `Icc (-τ) τ` staying in `outerShell3D r₀ R` and ANY
continuous positive-semidefinite 3D metric `g₁` on `outerShell3D r₀ R` (with **ZERO smallness
assumption** on `g₁ - g₀` and **ZERO quadratic remainder**!):
`riemBdryDist g₁ R (γ (-τ)) (γ τ) ≤ 2 * τ + (1 / 2) * ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt`. -/
theorem nonradial_grazing_concavity_dist_upper_3D {r₀ R τ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1) :
    riemBdryDist g₁ R (γ (-τ)) (γ τ) ≤
      2 * τ + (1 / 2) * ∫ t in (-τ)..τ, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) := by
  have h2τ_pos : 0 < 2 * τ := by linarith [hgeo.hτ]
  have hsp : ∀ t ∈ Icc (-τ) τ, g₀ (γ t) (γ' t) (γ' t) = 1 := fun t ht => by
    rw [hgeo.speed_const hg₀_symm hg₀_c hg₀_d t ht, hunit]
  let c := nonradialGrazingToAdmissible3D hgeo
  have hle_len : riemBdryDist g₁ R (γ (-τ)) (γ τ) ≤ riemLen g₁ c.γ c.γ' :=
    riemBdryDist_le g₁ c
  have hmaps : MapsTo (fun u : ℝ => (2 * τ) * u + (-τ)) (Icc 0 1) (Icc (-τ) τ) := fun u hu => by
    constructor <;> nlinarith [hu.1, hu.2, hgeo.hτ]
  have hγ_c : ContinuousOn γ (Icc (-τ) τ) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hφ_c : ContinuousOn (fun u : ℝ => (2 * τ) * u + (-τ)) (Icc 0 1) := by fun_prop
  have hcγ_c : ContinuousOn c.γ (Icc 0 1) := hγ_c.comp hφ_c hmaps
  have hcγ_sh : MapsTo c.γ (Icc 0 1) (outerShell3D r₀ R) := fun s hs => hgeo.in_shell _ (hmaps hs)
  have hg₁_eval_c : ContinuousOn (fun s => g₁ (c.γ s) (c.γ' s) (c.γ' s)) (Icc 0 1) :=
    ((hg₁_c.comp hcγ_c hcγ_sh).clm_apply c.cont_deriv).clm_apply c.cont_deriv
  have hlhs_c : ContinuousOn (fun s => √(g₁ (c.γ s) (c.γ' s) (c.γ' s))) (Icc 0 1) :=
    hg₁_eval_c.sqrt
  let F : ℝ → ℝ := fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)
  have hF_c : ContinuousOn F (Icc (-τ) τ) := by
    have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hg₁_c.comp hγ_c (fun t ht => hgeo.in_shell t ht)).clm_apply hgeo.cont_γ').clm_apply
        hgeo.cont_γ'
    have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hg₀_c.comp hγ_c fun t ht => by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell t ht).2).clm_apply
          hgeo.cont_γ').clm_apply hgeo.cont_γ'
    exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [F, sub_apply, Pi.sub_apply]
  have hF_comp_c : ContinuousOn (fun s => F ((2 * τ) * s + (-τ))) (Icc 0 1) :=
    hF_c.comp hφ_c hmaps
  have h2_c : ContinuousOn (fun s => τ * F ((2 * τ) * s + (-τ))) (Icc 0 1) :=
    continuousOn_const.mul hF_comp_c
  have hrhs_c : ContinuousOn (fun s => (2 * τ) + τ * F ((2 * τ) * s + (-τ))) (Icc 0 1) :=
    continuousOn_const.add h2_c
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1,
      √(g₁ (c.γ s) (c.γ' s) (c.γ' s)) ≤ (2 * τ) + τ * F ((2 * τ) * s + (-τ)) := by
    intro s hs
    set t : ℝ := (2 * τ) * s + (-τ)
    have ht : t ∈ Icc (-τ) τ := hmaps hs
    have hscale : g₁ (c.γ s) (c.γ' s) (c.γ' s) = (2 * τ) ^ 2 * g₁ (γ t) (γ' t) (γ' t) := by
      change g₁ (γ t) ((2 * τ) • γ' t) ((2 * τ) • γ' t) = _
      rw [map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      ring
    have hrt_scale : √(g₁ (c.γ s) (c.γ' s) (c.γ' s)) = (2 * τ) * √(g₁ (γ t) (γ' t) (γ' t)) := by
      rw [hscale, Real.sqrt_mul (sq_nonneg (2 * τ)), Real.sqrt_sq h2τ_pos.le]
    have h1add : 1 + F t = g₁ (γ t) (γ' t) (γ' t) := by
      simp only [F, sub_apply, hsp t ht]; ring
    have hnn : 0 ≤ 1 + F t := by rw [h1add]; exact hg₁_psd (γ t) (hgeo.in_shell t ht) (γ' t)
    have hconc := sqrt_add_le_linear one_pos hnn
    rw [h1add, Real.sqrt_one, mul_one] at hconc
    have hmul := mul_le_mul_of_nonneg_left hconc h2τ_pos.le
    rw [hrt_scale]
    linarith [show (2 * τ) * (1 + F t / 2) = (2 * τ) + τ * F t by ring]
  have hint_le : riemLen g₁ c.γ c.γ' ≤
      ∫ s in (0 : ℝ)..1, ((2 * τ) + τ * F ((2 * τ) * s + (-τ))) :=
    intervalIntegral.integral_mono_on zero_le_one
      (hlhs_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hrhs_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt
  have hrhs_eval : (∫ s in (0 : ℝ)..1, ((2 * τ) + τ * F ((2 * τ) * s + (-τ)))) =
      2 * τ + (1 / 2) * ∫ t in (-τ)..τ, F t := by
    rw [intervalIntegral.integral_add
      (intervalIntegrable_const (μ := volume) (c := 2 * τ))
      (h2_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_add (f := F) h2τ_pos.ne' (-τ),
      smul_eq_mul]
    have ha : (2 * τ) * 0 + (-τ) = -τ := by ring
    have hb : (2 * τ) * 1 + (-τ) = τ := by ring
    rw [ha, hb]
    field_simp [hgeo.hτ.ne']
  exact hle_len.trans (hint_le.trans (le_of_eq hrhs_eval))

/-- **Noisy Nonlinear Boundary-Distance Comparison → Exact One-Sided X-Ray Lower Bound:**
if `γ` is a unit-speed `g₀`-length-minimizing grazing geodesic (`riemBdryDist g₀ R (γ (-τ)) (γ τ)
= 2 * τ`) and `riemBdryDist g₀ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)`, then
`-2 * B ≤ ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt` with ZERO smallness on `g₁ - g₀`! -/
theorem nonradial_grazing_dist_noisy_implies_xray_lower_3D {r₀ R τ B : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hmin : riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ)
    (hdist : riemBdryDist g₀ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)) :
    -2 * B ≤ ∫ t in (-τ)..τ, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) := by
  have hup := nonradial_grazing_concavity_dist_upper_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
    hgeo hunit
  linarith

/-- **Exact Nonlinear Boundary-Distance Inequality → Nonnegative Grazing X-Ray Integral:**
setting `B = 0`, `riemBdryDist g₀ R (γ (-τ)) (γ τ) ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)` on a
unit-speed `g₀`-minimizing grazing geodesic forces `0 ≤ ∫_{-τ}^τ (g₁ - g₀)(γ t)(γ' t, γ' t) dt`
with ZERO smallness assumption on `g₁ - g₀`! -/
theorem nonradial_grazing_dist_ge_implies_xray_nonneg_3D {r₀ R τ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hgeo : IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hmin : riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ)
    (hdist : riemBdryDist g₀ R (γ (-τ)) (γ τ) ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)) :
    0 ≤ ∫ t in (-τ)..τ, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) := by
  have h := nonradial_grazing_dist_noisy_implies_xray_lower_3D (B := 0) hg₀_symm hg₀_c hg₀_d
    hg₁_c hg₁_psd hgeo hunit hmin (by linarith)
  linarith

/-! ## Section 2: One-Sided Arbitrary-Amplitude Nonlinear Boundary Stability & Order-`m` Jet
Positivity -/

/-- **One-Sided Arbitrary-Amplitude Nonlinear `1/2`-Hölder Tangential Boundary Stability:**
for ANY non-radial `C¹` SPD 3D metric `(g₀, Dg₀)` on `outerShell3D r₀ R` with
`(3 / (2 * c₀)) * M_Dg₀ * R < 1`, there exists an explicit `C_bdry > 0` (depending ONLY on
`r₀, R, c₀, C_g, M_Dg₀`) such that for ANY continuous symmetric PSD metric `g₁` on `outerShell3D
r₀ R` whose finite-amplitude difference `h = g₁ - g₀` satisfies `‖h x‖ ≤ M_h` and `M_Dh`-Lipschitz
(ZERO radial gauge and ZERO smallness needed!), if at `z ∈ S²_R` and unit `v ⊥ z` shallow
`g₀`-minimizing grazing geodesics satisfy `riemBdryDist g₀ - B ≤ riemBdryDist g₁`, then:
`-(g₁ z v v - g₀ z v v) ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B)`. -/
theorem nonradial_nonlinear_bdry_one_sided_tan_stability_3D {r₀ R c₀ C_g M_Dg₀ : ℝ}
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg₀)
    (hconv : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖) :
    ∃ C_bdry : ℝ, 0 < C_bdry ∧
      ∀ (z v : EuclideanSpace ℝ (Fin 3))
        (g₁ : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (M_h M_Dh B : ℝ),
        ‖z‖ = R → ‖v‖ = 1 → inner ℝ v z = 0 →
        0 ≤ M_h → 0 ≤ M_Dh → 0 ≤ B →
        ContinuousOn g₁ (outerShell3D r₀ R) →
        (∀ x ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ x u w = g₁ x w u) →
        (∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w) →
        (∀ x ∈ outerShell3D r₀ R, ‖g₁ x - g₀ x‖ ≤ M_h) →
        (∀ x₁ ∈ outerShell3D r₀ R, ∀ x₂ ∈ outerShell3D r₀ R,
          ‖(g₁ x₁ - g₀ x₁) - (g₁ x₂ - g₀ x₂)‖ ≤ M_Dh * ‖x₁ - x₂‖) →
        (∀ δ : ℝ, 0 < δ → δ ≤ R - r₀ →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
            γ 0 = ((R - δ) / R) • z ∧
            γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
            riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ ∧
            riemBdryDist g₀ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)) →
        -(g₁ z v v - g₀ z v v) ≤
          C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hd₀_pos : 0 < R - r₀ := sub_pos.2 hr₀R
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C_g
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hCg
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set C₁ : ℝ := C_g / √(R / K_hi)
  set C₂ : ℝ := C_g * ((1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
    (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)))
  have hC₁_pos : 0 < C₁ := div_pos hCg (Real.sqrt_pos.2 (div_pos hR hKhi_pos))
  have hC₂_pos : 0 < C₂ := by
    have hterm1 : 0 < (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) := by positivity
    have hterm2 : 0 ≤ (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) := by positivity
    exact mul_pos hCg (by linarith)
  set C_bdry : ℝ := max (2 * √(C₁ * C₂)) (2 * C₁ / √(R - r₀))
  have hCbdry_pos : 0 < C_bdry := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C_bdry, hCbdry_pos, fun z v g₁ M_h M_Dh B hz hv hvz hMh_nn hMDh_nn hB_nn hg₁_c
    hg₁_symm hg₁_psd hh_bd hh_lip hgraz => ?_⟩
  let h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun x => g₁ x - g₀ x
  have hh_symm : ∀ x ∈ outerShell3D r₀ R, ∀ u w : EuclideanSpace ℝ (Fin 3),
      h x u w = h x w u := fun x hx u w => by
    have hxB : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    simp only [h, sub_apply, hg₁_symm x hx u w, hg₀_symm x hxB u w]
  have hz_sh : z ∈ outerShell3D r₀ R := ⟨by linarith, by linarith⟩
  have hstep : ∀ δ : ℝ, 0 < δ → δ ≤ R - r₀ →
      -(g₁ z v v - g₀ z v v) ≤ C₁ * B / √δ + C₂ * (M_h + M_Dh) * √δ := by
    intro δ hδ hδ_le
    by_cases hneg : g₁ z v v - g₀ z v v ≥ 0
    · have hnn_rhs : 0 ≤ C₁ * B / √δ + C₂ * (M_h + M_Dh) * √δ := by positivity
      linarith
    · push Not at hneg
      have hr_pos : 0 < R - δ := by linarith
      obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin, hdist⟩ := hgraz δ hδ hδ_le
      have hγ0_mem : γ 0 ∈ outerShell3D r₀ R :=
        hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
      have hgv_pos : 0 < g₀ (γ 0) v v := by
        have h1 := hg₀_lo (γ 0) hγ0_mem v
        rw [hv, one_pow, mul_one] at h1; linarith
      have hgv_le : g₀ (γ 0) v v ≤ C_g := by
        have h1 := hg₀_hi (γ 0) hγ0_mem v
        rwa [hv, one_pow, mul_one] at h1
      have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
        rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
        rw [Real.sq_sqrt hgv_pos.le]
      have hxray_lb : -2 * B ≤ ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t) :=
        nonradial_grazing_dist_noisy_implies_xray_lower_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
          hgeo hunit hmin hdist
      obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
        nonradial_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv hg₀_symm hg₀_c hg₀_d hg₀_lo
          hg₀_hi hDg₀_bd hgeo hunit
      have hγ0_norm : ‖γ 0‖ = R - δ := by
        rw [hγ0, norm_smul, hz, Real.norm_of_nonneg (div_nonneg hr_pos.le hR.le)]
        field_simp [hR.ne']
      have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
        (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
        (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
      have hτ_lo : √(R / K_hi) * √δ ≤ τ := by
        refine le_trans ?_ hdur.1
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
        rw [hrr, show (2 * R - δ) * δ / K_hi = (2 * R - δ) / K_hi * δ by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hKhi_pos.le) hδ.le
      have hτ_hi : τ ≤ √(2 * R / κ) * √δ := by
        refine hdur.2.trans ?_
        rw [← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt ?_
        have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
        rw [hrr, show (2 * R - δ) * δ / κ = (2 * R - δ) / κ * δ by ring]
        exact mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith) hκ_pos.le) hδ.le
      have hγ0_z : ‖γ 0 - z‖ = δ := by
        have hsub : γ 0 - z = (-(δ / R)) • z := by
          rw [hγ0]
          calc ((R - δ) / R) • z - z = ((R - δ) / R) • z - (1 : ℝ) • z := by rw [one_smul]
            _ = ((R - δ) / R - 1) • z := (sub_smul _ _ _).symm
            _ = (-(δ / R)) • z := by congr 1; field_simp [hR.ne']; ring
        rw [hsub, norm_smul, hz, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ hR)]
        field_simp [hR.ne']
      have hδ_le_rt : δ ≤ √(R - r₀) * √δ := by
        have h1 : √δ ≤ √(R - r₀) := Real.sqrt_le_sqrt hδ_le
        have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
        rwa [Real.mul_self_sqrt hδ.le] at h2
      set E_pt : ℝ := ((1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
        (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ))) * (M_h + M_Dh) * √δ
      have hpt : ∀ t ∈ Icc (-τ) τ, |h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0)| ≤ E_pt := by
        intro t ht
        have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
        have ht_le : |t| ≤ τ := abs_le.2 ht
        have hγ_dist : ‖γ t - z‖ ≤ (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ := by
          have h1 : ‖γ t - z‖ ≤ δ + (1 / √c₀) * τ := by
            calc ‖γ t - z‖ = ‖(γ t - γ 0) + (γ 0 - z)‖ := by congr 1; abel
              _ ≤ ‖γ t - γ 0‖ + ‖γ 0 - z‖ := norm_add_le _ _
              _ ≤ (1 / √c₀) * |t| + δ := add_le_add (hdrift t ht).1 (le_of_eq hγ0_z)
              _ ≤ (1 / √c₀) * τ + δ := by
                  have := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 1 / √c₀); linarith
              _ = δ + (1 / √c₀) * τ := add_comm _ _
          have h2 := mul_le_mul_of_nonneg_left hτ_hi (by positivity : 0 ≤ 1 / √c₀)
          linarith
        have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ := by
          calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * |t| := (hdrift t ht).2
            _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * τ := mul_le_mul_of_nonneg_left ht_le (by positivity)
            _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * (√(2 * R / κ) * √δ) :=
                mul_le_mul_of_nonneg_left hτ_hi (by positivity)
            _ = (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ := by ring
        have hdec : h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0) =
            (h (γ t) - h z) (γ' t) (γ' t) + h z (γ' t - γ' 0) (γ' t + γ' 0) := by
          simp only [sub_apply, map_sub, map_add]
          rw [hh_symm z hz_sh (γ' t) (γ' 0)]; ring
        rw [hdec]
        have hT1 : |(h (γ t) - h z) (γ' t) (γ' t)| ≤
            (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ := by
          have h1 := ContinuousLinearMap.le_opNorm₂ (h (γ t) - h z) (γ' t) (γ' t)
          rw [Real.norm_eq_abs] at h1
          have hv2 : ‖γ' t‖ * ‖γ' t‖ ≤ 1 / c₀ := by
            have := mul_le_mul (hvel t ht).2 (hvel t ht).2 (norm_nonneg _) (by positivity)
            rwa [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc₀.le] at this
          have hlip := hh_lip (γ t) (hgeo.in_shell t ht) z hz_sh
          calc |(h (γ t) - h z) (γ' t) (γ' t)|
              ≤ ‖h (γ t) - h z‖ * (‖γ' t‖ * ‖γ' t‖) := by linarith
            _ ≤ (M_Dh * ((√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ)) * (1 / c₀) :=
                mul_le_mul (hlip.trans (mul_le_mul_of_nonneg_left hγ_dist hMDh_nn)) hv2
                  (by positivity) (by positivity)
            _ = (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ := by ring
        have hT2 : |h z (γ' t - γ' 0) (γ' t + γ' 0)| ≤
            (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * M_h * √δ := by
          have h1 := ContinuousLinearMap.le_opNorm₂ (h z) (γ' t - γ' 0) (γ' t + γ' 0)
          rw [Real.norm_eq_abs] at h1
          have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
            calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
              _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
              _ = 2 / √c₀ := by ring
          calc |h z (γ' t - γ' 0) (γ' t + γ' 0)|
              ≤ ‖h z‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ := h1
            _ ≤ M_h * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ) * (2 / √c₀) :=
                mul_le_mul (mul_le_mul (hh_bd z hz_sh) hvel_diff (norm_nonneg _) hMh_nn) hsum
                  (norm_nonneg _) (by positivity)
            _ = (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * M_h * √δ := by ring
        have h1m : (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * M_Dh * √δ ≤
            (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * (M_h + M_Dh) * √δ := by
          have hnn : 0 ≤ (1 / c₀) * (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) := by positivity
          have ha := mul_le_mul_of_nonneg_left (by linarith : M_Dh ≤ M_h + M_Dh) hnn
          exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg δ)
        have h2m : (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * M_h * √δ ≤
            (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * (M_h + M_Dh) * √δ := by
          have hnn : 0 ≤ (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) := by positivity
          have ha := mul_le_mul_of_nonneg_left (by linarith : M_h ≤ M_h + M_Dh) hnn
          exact mul_le_mul_of_nonneg_right ha (Real.sqrt_nonneg δ)
        exact (abs_add_le _ _).trans (by dsimp only [E_pt]; linarith)
      have hγ_c : ContinuousOn γ (Icc (-τ) τ) :=
        fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
      have hhγ_c : ContinuousOn (fun t => h (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) := by
        have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
          ((hg₁_c.comp hγ_c (fun t ht => hgeo.in_shell t ht)).clm_apply hgeo.cont_γ').clm_apply
            hgeo.cont_γ'
        have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
          ((hg₀_c.comp hγ_c fun t ht => by
            simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell t ht).2).clm_apply
              hgeo.cont_γ').clm_apply hgeo.cont_γ'
        exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [h, sub_apply, Pi.sub_apply]
      have hint_diff : |(∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) - (2 * τ) * h z (γ' 0) (γ' 0)| ≤
          (2 * τ) * E_pt := by
        have hconst : (2 * τ) * h z (γ' 0) (γ' 0) = ∫ _ in (-τ)..τ, h z (γ' 0) (γ' 0) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst, ← intervalIntegral.integral_sub
          (hhγ_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
          (intervalIntegrable_const (μ := volume) (c := h z (γ' 0) (γ' 0)))]
        refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
          (by linarith [hgeo.hτ])).trans ?_
        have hdiff_abs_c : ContinuousOn (fun t => |h (γ t) (γ' t) (γ' t) - h z (γ' 0) (γ' 0)|)
            (Icc (-τ) τ) := (hhγ_c.sub continuousOn_const).abs
        have hm := intervalIntegral.integral_mono_on (by linarith [hgeo.hτ])
          (hdiff_abs_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
          (intervalIntegrable_const (μ := volume) (c := E_pt)) hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        linarith
      have h2τ_bound : (2 * τ) * (-h z (γ' 0) (γ' 0)) ≤ 2 * B + (2 * τ) * E_pt := by
        have hup := (abs_le.1 hint_diff).2
        linarith
      have hdiv_2τ : -h z (γ' 0) (γ' 0) ≤ B / τ + E_pt := by
        have h2τ_pos : 0 < 2 * τ := by linarith [hgeo.hτ]
        rw [← mul_le_mul_iff_right₀ h2τ_pos]
        have hrew : (B / τ + E_pt) * (2 * τ) = 2 * B + (2 * τ) * E_pt := by
          field_simp [hgeo.hτ.ne']
        linarith
      have hγ'0_eq : -(g₁ z v v - g₀ z v v) = g₀ (γ 0) v v * (-h z (γ' 0) (γ' 0)) := by
        have h1 : h z (γ' 0) (γ' 0) = (1 / g₀ (γ 0) v v) * h z v v := by
          rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
          field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
          rw [Real.sq_sqrt hgv_pos.le]; ring
        rw [h1]
        have hhz : h z v v = g₁ z v v - g₀ z v v := rfl
        rw [hhz]
        field_simp [hgv_pos.ne']
      have hB_div : B / τ ≤ B / (√(R / K_hi) * √δ) :=
        div_le_div_of_nonneg_left hB_nn (by positivity) hτ_lo
      have hneg0 : 0 ≤ -h z (γ' 0) (γ' 0) := by
        have : 0 < -(g₁ z v v - g₀ z v v) := by linarith
        rw [hγ'0_eq] at this
        exact (mul_pos_iff_of_pos_left hgv_pos).1 this |>.le
      calc -(g₁ z v v - g₀ z v v)
          = g₀ (γ 0) v v * (-h z (γ' 0) (γ' 0)) := hγ'0_eq
        _ ≤ C_g * (B / (√(R / K_hi) * √δ) + E_pt) :=
            mul_le_mul hgv_le (hdiv_2τ.trans (by linarith)) hneg0 hCg.le
        _ = C₁ * B / √δ + C₂ * (M_h + M_Dh) * √δ := by
            dsimp only [C₁, C₂, E_pt]
            field_simp [(Real.sqrt_pos.2 (div_pos hR hKhi_pos)).ne', (Real.sqrt_pos.2 hδ).ne']
  -- Optimize `δ ∈ (0, R - r₀]` to obtain the exact `1/2`-Hölder rate!
  by_cases hM0 : M_h + M_Dh = 0
  · have h1 := hstep (R - r₀) hd₀_pos le_rfl
    rw [hM0, mul_zero, zero_mul, add_zero] at h1
    have hle : C₁ * B / √(R - r₀) ≤ C_bdry * B := by
      have hc : C₁ / √(R - r₀) ≤ C_bdry := by
        have hnn : 0 ≤ C₁ / √(R - r₀) := by positivity
        have h2 : C₁ / √(R - r₀) ≤ 2 * C₁ / √(R - r₀) := by
          linarith [show 2 * C₁ / √(R - r₀) = 2 * (C₁ / √(R - r₀)) by ring]
        exact h2.trans (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right hc hB_nn
      linarith [show C₁ / √(R - r₀) * B = C₁ * B / √(R - r₀) by ring]
    have h0 : 0 ≤ B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) := by
      rw [hM0]; positivity
    linarith [mul_nonneg hCbdry_pos.le h0]
  · have hM_pos : 0 < M_h + M_Dh := lt_of_le_of_ne (by linarith) (Ne.symm hM0)
    by_cases hB0 : B = 0
    · have hle_all : ∀ δ : ℝ, 0 < δ → δ ≤ R - r₀ →
          -(g₁ z v v - g₀ z v v) ≤ C₂ * (M_h + M_Dh) * √δ := fun δ hδ hδ_le => by
        have h1 := hstep δ hδ hδ_le
        rwa [hB0, mul_zero, zero_div, zero_add] at h1
      have hnp : -(g₁ z v v - g₀ z v v) ≤ 0 := by
        by_contra hpos
        push Not at hpos
        set η : ℝ := -(g₁ z v v - g₀ z v v) / (2 * (C₂ * (M_h + M_Dh)))
        have hη_pos : 0 < η := div_pos hpos (by positivity)
        set δ : ℝ := min (R - r₀) (η ^ 2)
        have hδ_pos : 0 < δ := lt_min hd₀_pos (sq_pos_of_pos hη_pos)
        have h1 := hle_all δ hδ_pos (min_le_left _ _)
        have hrt : √δ ≤ η := by
          calc √δ ≤ √(η ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
            _ = η := Real.sqrt_sq hη_pos.le
        have h2 := mul_le_mul_of_nonneg_left hrt (by positivity : 0 ≤ C₂ * (M_h + M_Dh))
        have h3 : C₂ * (M_h + M_Dh) * η = -(g₁ z v v - g₀ z v v) / 2 := by
          dsimp only [η]
          field_simp [(mul_pos hC₂_pos hM_pos).ne']
        linarith
      rw [hB0, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), zero_mul, add_zero, mul_zero]
      exact hnp
    · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      set δ_opt : ℝ := (C₁ * B) / (C₂ * (M_h + M_Dh))
      have hδopt_pos : 0 < δ_opt := div_pos (mul_pos hC₁_pos hB_pos) (mul_pos hC₂_pos hM_pos)
      by_cases hle_d₀ : δ_opt ≤ R - r₀
      · have h1 := hstep δ_opt hδopt_pos hle_d₀
        have hsqrt_eq : C₁ * B / √δ_opt + C₂ * (M_h + M_Dh) * √δ_opt =
            2 * √(C₁ * C₂) * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ)) := by
          have hA : C₁ * B / √δ_opt = √(C₁ * C₂) * √(B * (M_h + M_Dh)) := by
            dsimp only [δ_opt]
            rw [Real.sqrt_div (by positivity), div_div_eq_mul_div,
              div_eq_iff (Real.sqrt_pos.2 (mul_pos hC₁_pos hB_pos)).ne']
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            have hL : C₁ * B * √(C₂ * (M_h + M_Dh)) =
                √((C₁ * B) ^ 2 * (C₂ * (M_h + M_Dh))) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [hL]; congr 1; ring
          have hB_eq : C₂ * (M_h + M_Dh) * √δ_opt = √(C₁ * C₂) * √(B * (M_h + M_Dh)) := by
            dsimp only [δ_opt]
            rw [Real.sqrt_div (by positivity), mul_div_assoc',
              div_eq_iff (Real.sqrt_pos.2 (mul_pos hC₂_pos hM_pos)).ne']
            rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
            have hL : C₂ * (M_h + M_Dh) * √(C₁ * B) =
                √((C₂ * (M_h + M_Dh)) ^ 2 * (C₁ * B)) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
            rw [hL]; congr 1; ring
          rw [hA, hB_eq, Real.sqrt_mul hB_pos.le (M_h + M_Dh),
            ← Real.sqrt_eq_rpow B, ← Real.sqrt_eq_rpow (M_h + M_Dh)]
          ring
        rw [hsqrt_eq] at h1
        have h2 := mul_le_mul_of_nonneg_right (le_max_left (2 * √(C₁ * C₂))
          (2 * C₁ / √(R - r₀)))
          (mul_nonneg (rpow_nonneg hB_nn (1 / 2 : ℝ)) (rpow_nonneg hM_pos.le (1 / 2 : ℝ)))
        have h3 : 0 ≤ C_bdry * B := by positivity
        linarith
      · have h1 := hstep (R - r₀) hd₀_pos le_rfl
        have hM_le_B : C₂ * (M_h + M_Dh) ≤ C₁ * B / (R - r₀) := by
          rw [le_div_iff₀ hd₀_pos]
          have h2 : (R - r₀) * (C₂ * (M_h + M_Dh)) ≤ C₁ * B := by
            dsimp only [δ_opt] at hle_d₀
            have hlt : R - r₀ < (C₁ * B) / (C₂ * (M_h + M_Dh)) := lt_of_not_ge hle_d₀
            exact ((lt_div_iff₀ (mul_pos hC₂_pos hM_pos)).1 hlt).le
          linarith
        have h2 : C₂ * (M_h + M_Dh) * √(R - r₀) ≤ C₁ * B / √(R - r₀) := by
          have h3 := mul_le_mul_of_nonneg_right hM_le_B (Real.sqrt_nonneg (R - r₀))
          have hrew : C₁ * B / (R - r₀) * √(R - r₀) = C₁ * B / √(R - r₀) := by
            have hrt_pos : 0 < √(R - r₀) := Real.sqrt_pos.2 hd₀_pos
            rw [div_mul_eq_mul_div, div_eq_div_iff hd₀_pos.ne' hrt_pos.ne']
            calc C₁ * B * √(R - r₀) * √(R - r₀) = C₁ * B * (√(R - r₀) * √(R - r₀)) := by ring
              _ = C₁ * B * (R - r₀) := by rw [Real.mul_self_sqrt hd₀_pos.le]
          linarith
        have h3 : 2 * C₁ * B / √(R - r₀) ≤ C_bdry * B := by
          have hc : 2 * C₁ / √(R - r₀) ≤ C_bdry := le_max_right _ _
          have := mul_le_mul_of_nonneg_right hc hB_nn
          linarith [show 2 * C₁ / √(R - r₀) * B = 2 * C₁ * B / √(R - r₀) by ring]
        have h4 : 0 ≤ C_bdry * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ)) :=
          mul_nonneg hCbdry_pos.le
            (mul_nonneg (rpow_nonneg hB_nn (1 / 2 : ℝ)) (rpow_nonneg hM_pos.le (1 / 2 : ℝ)))
        linarith [show C₁ * B / √(R - r₀) + C₁ * B / √(R - r₀) =
          2 * C₁ * B / √(R - r₀) by ring]

/-- **Two-Sided Arbitrary-Amplitude Nonlinear `1/2`-Hölder Boundary Metric Stability:**
for TWO general non-radial `C¹` SPD 3D metrics `(g₀, Dg₀)` and `(g₁, Dg₁)` both strictly
radial-foliation convex on `outerShell3D r₀ R` and in radial gauge at `z ∈ S²_R`, noisy nonlinear
boundary distances `|riemBdryDist g₁ R - riemBdryDist g₀ R| ≤ B` along shallow minimizing `g₀`- and
`g₁`-grazing geodesics yield explicit `1/2`-Hölder stability of `‖g₁ z - g₀ z‖` with ZERO smallness
on `g₁ - g₀`! -/
theorem nonradial_nonlinear_bdry_holder_stability_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ M_h M_Dh B : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hMDg₁_nn : 0 ≤ M_Dg₁)
    (hconv₁ : (3 / (2 * c₁)) * M_Dg₁ * R < 1)
    (hMh_nn : 0 ≤ M_h) (hMDh_nn : 0 ≤ M_Dh) (hB_nn : 0 ≤ B)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hg₁_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ x u w = g₁ x w u)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₁ y a b) (Dg₁ x a b) (Metric.closedBall 0 R) x)
    (hg₁_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₁ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hg₁_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₁ x w w ≤ C₁ * ‖w‖ ^ 2)
    (hDg₁_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₁ x u v w| ≤ M_Dg₁ * ‖u‖ * ‖v‖ * ‖w‖)
    (hz : ‖z‖ = R)
    (hrad : ∀ w : EuclideanSpace ℝ (Fin 3), (g₁ z - g₀ z) z w = 0)
    (hh_bd : ∀ x ∈ outerShell3D r₀ R, ‖g₁ x - g₀ x‖ ≤ M_h)
    (hh_lip : ∀ x₁ ∈ outerShell3D r₀ R, ∀ x₂ ∈ outerShell3D r₀ R,
      ‖(g₁ x₁ - g₀ x₁) - (g₁ x₂ - g₀ x₂)‖ ≤ M_Dh * ‖x₁ - x₂‖)
    (hgraz₀ : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ))
    (hgraz₁ : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
        riemBdryDist g₁ R (γ (-τ)) (γ τ) = 2 * τ ∧
        riemBdryDist g₁ R (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₀ R (γ (-τ)) (γ τ)) :
    ∃ C_tot : ℝ, 0 < C_tot ∧
      ‖g₁ z - g₀ z‖ ≤ C_tot * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  have hsh_sub : outerShell3D r₀ R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  obtain ⟨K₀, hK₀_pos, hstab₀⟩ := nonradial_nonlinear_bdry_one_sided_tan_stability_3D hr₀ hr₀R
    hc₀ hC₀ hMDg₀_nn hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd
  obtain ⟨K₁, hK₁_pos, hstab₁⟩ := nonradial_nonlinear_bdry_one_sided_tan_stability_3D hr₀ hr₀R
    hc₁ hC₁ hMDg₁_nn hconv₁ hg₁_symm hg₁_c hg₁_d hg₁_lo hg₁_hi hDg₁_bd
  refine ⟨max K₀ K₁, lt_of_lt_of_le hK₀_pos (le_max_left _ _), ?_⟩
  have hrate_nn : 0 ≤ B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B :=
    add_nonneg (mul_nonneg (rpow_nonneg hB_nn (1 / 2 : ℝ))
      (rpow_nonneg (add_nonneg hMh_nn hMDh_nn) (1 / 2 : ℝ))) hB_nn
  have hCtot_nn : 0 ≤ max K₀ K₁ * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) :=
    mul_nonneg (le_trans hK₀_pos.le (le_max_left _ _)) hrate_nn
  have hhz_symm : ∀ u w : EuclideanSpace ℝ (Fin 3), (g₁ z - g₀ z) u w = (g₁ z - g₀ z) w u := by
    intro u w
    have hzB : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hz.le
    simp only [sub_apply, hg₁_symm z hzB u w, hg₀_symm z hzB u w]
  refine radial_gauge_sym2_opNorm_le_tan hz_ne hCtot_nn hhz_symm hrad fun v hv hvz => ?_
  have hlow := hstab₀ z v g₁ M_h M_Dh B hz hv hvz hMh_nn hMDh_nn hB_nn
    (hg₁_c.mono hsh_sub) (fun x hx => hg₁_symm x (hsh_sub hx))
    (fun x hx w => le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hg₁_lo x hx w))
    hh_bd hh_lip (fun δ hδ hδ_le => hgraz₀ v δ hv hvz hδ hδ_le)
  have hneg_bd : ∀ x ∈ outerShell3D r₀ R, ‖g₀ x - g₁ x‖ ≤ M_h := fun x hx => by
    have heq : g₀ x - g₁ x = -(g₁ x - g₀ x) := by ext u w; simp only [sub_apply, neg_apply]; ring
    rw [heq]; exact sym2_opNorm_neg_le hMh_nn (hh_bd x hx)
  have hneg_lip : ∀ x₁ ∈ outerShell3D r₀ R, ∀ x₂ ∈ outerShell3D r₀ R,
      ‖(g₀ x₁ - g₁ x₁) - (g₀ x₂ - g₁ x₂)‖ ≤ M_Dh * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ => by
    have heq : (g₀ x₁ - g₁ x₁) - (g₀ x₂ - g₁ x₂) = -((g₁ x₁ - g₀ x₁) - (g₁ x₂ - g₀ x₂)) := by
      ext u w; simp only [sub_apply, neg_apply]; ring
    rw [heq]; exact sym2_opNorm_neg_le (mul_nonneg hMDh_nn (norm_nonneg _)) (hh_lip x₁ hx₁ x₂ hx₂)
  have hup := hstab₁ z v g₀ M_h M_Dh B hz hv hvz hMh_nn hMDh_nn hB_nn
    (hg₀_c.mono hsh_sub) (fun x hx => hg₀_symm x (hsh_sub hx))
    (fun x hx w => le_trans (mul_nonneg hc₀.le (sq_nonneg _)) (hg₀_lo x hx w))
    hneg_bd hneg_lip (fun δ hδ hδ_le => hgraz₁ v δ hv hvz hδ hδ_le)
  have h1 : K₀ * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) ≤
      max K₀ K₁ * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn
  have h2 : K₁ * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) ≤
      max K₀ K₁ * (B ^ (1 / 2 : ℝ) * (M_h + M_Dh) ^ (1 / 2 : ℝ) + B) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn
  change |g₁ z v v - g₀ z v v| ≤ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **One-Sided Arbitrary-Amplitude Nonlinear Order-`m` Jet Positivity:**
for ANY `m : ℕ`, ANY non-radial `C¹` SPD 3D metric `(g₀, Dg₀)` satisfying
`(3 / (2 * c₀)) * M_Dg₀ * R < 1`, ANY continuous PSD 3D metric `g₁` on `outerShell3D r₀ R` (ZERO
smallness on `g₁ - g₀`!), and ANY symmetric bilinear form `h_m` at `z ∈ S²_R` (ZERO radial gauge
required for tangential positivity!), if `g₁ - g₀` admits the order-`m` boundary asymptotic
`‖(g₁ x - g₀ x) - (R - ‖x‖)^m • h_m‖ ≤ C_rem * ((R - ‖x‖)^(m+1) + (R - ‖x‖)^m * ‖x - z‖)` on
`outerShell3D r₀ R` and `riemBdryDist g₀ ≤ riemBdryDist g₁` on shallow unit-speed `g₀`-minimizing
grazing geodesics at `z`, then **`0 ≤ h_m v v` for EVERY unit tangent `v ⊥ z`**! -/
theorem nonradial_nonlinear_order_m_jet_nonneg_3D {r₀ R c₀ C_g M_Dg₀ C_rem : ℝ} (m : ℕ)
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {h_m : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg₀)
    (hCrem_nn : 0 ≤ C_rem) (hconv : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (hz : ‖z‖ = R)
    (hhm_symm : ∀ u w : EuclideanSpace ℝ (Fin 3), h_m u w = h_m w u)
    (hasymp : ∀ x ∈ outerShell3D r₀ R,
      ‖(g₁ x - g₀ x) - (R - ‖x‖) ^ m • h_m‖ ≤
        C_rem * ((R - ‖x‖) ^ (m + 1) + (R - ‖x‖) ^ m * ‖x - z‖))
    (hgraz : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ)) :
    ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 → 0 ≤ h_m v v := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hd₀_pos : 0 < R - r₀ := sub_pos.2 hr₀R
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R) / C_g
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R) / c₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hCg
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set c_sig : ℝ := (1 / C_g) * √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m
  have hcsig_pos : 0 < c_sig := by positivity
  set C_err : ℝ := 2 * √(2 * R / κ) *
    ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
      (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)))
  have hCerr_nn : 0 ≤ C_err := by positivity
  intro v hv hvz
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -h_m v v := by linarith
  set δ : ℝ := min (R - r₀) ((c_sig * (-h_m v v) / (2 * (C_err + 1))) ^ 2)
  have hδ_pos : 0 < δ :=
    lt_min hd₀_pos (sq_pos_of_pos (div_pos (mul_pos hcsig_pos hpos) (by linarith)))
  have hδ_le : δ ≤ R - r₀ := min_le_left _ _
  have hr_pos : 0 < R - δ := by linarith
  obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin, hdist⟩ := hgraz v δ hv hvz hδ_pos hδ_le
  have hγ0_mem : γ 0 ∈ outerShell3D r₀ R :=
    hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hgv_pos : 0 < g₀ (γ 0) v v := by
    have h1 := hg₀_lo (γ 0) hγ0_mem v; rw [hv, one_pow, mul_one] at h1; linarith
  have hgv_le : g₀ (γ 0) v v ≤ C_g := by
    have h1 := hg₀_hi (γ 0) hγ0_mem v; rwa [hv, one_pow, mul_one] at h1
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
    rw [Real.sq_sqrt hgv_pos.le]
  have hxray_nn : 0 ≤ ∫ t in (-τ)..τ, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) :=
    nonradial_grazing_dist_ge_implies_xray_nonneg_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
      hgeo hunit hmin hdist
  obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi
      hDg₀_bd hgeo hunit
  have hγ0_norm : ‖γ 0‖ = R - δ := by
    rw [hγ0, norm_smul, hz, Real.norm_of_nonneg (div_nonneg hr_pos.le hR.le)]
    field_simp [hR.ne']
  have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
    (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hτ_hi : τ ≤ √(2 * R / κ) * √δ := by
    refine hdur.2.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hrr : R ^ 2 - (R - δ) ^ 2 = (2 * R - δ) * δ := by ring
    rw [hrr, show (2 * R - δ) * δ / κ = (2 * R - δ) / κ * δ by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hκ_pos.le) hδ_pos.le
  have hpow_int := grazing_depth_power_integral_bounds_1D (r := R - δ) (R := R) m hgeo.hτ
    hr_pos (by linarith) hκ_pos hKhi_pos hφ_d hφ'_d (by rw [hγ0_norm]) hgeo.tan_zero
    (by rw [hgeo.bdry_pos])
    (fun t ht => by
      have := pow_le_pow_left₀ (norm_nonneg _) (hgeo.in_shell t ht).2 2; linarith)
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hρ_eq : ∀ t : ℝ, √(2 * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2)) = ‖γ t‖ := fun t => by
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2) = ‖γ t‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hpow_lb : √(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ ≤
      ∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m := by
    have h1 := hpow_int.1
    simp only [hρ_eq, sub_sub_cancel] at h1
    exact h1
  have hsig_lb : c_sig * (-h_m v v) * δ ^ m * √δ ≤
      -(∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) := by
    rw [intervalIntegral.integral_mul_const, ← mul_neg]
    have hhm0 : -h_m (γ' 0) (γ' 0) = (-h_m v v) / g₀ (γ 0) v v := by
      rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
      rw [Real.sq_sqrt hgv_pos.le]; ring
    have hhm0_lb : (1 / C_g) * (-h_m v v) ≤ -h_m (γ' 0) (γ' 0) := by
      rw [hhm0, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hpos.le hgv_pos hgv_le
    have hint_nn : 0 ≤ ∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m := le_trans (by positivity) hpow_lb
    calc c_sig * (-h_m v v) * δ ^ m * √δ
        = (√(2 * R / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ) * ((1 / C_g) * (-h_m v v)) := by
          dsimp only [c_sig]; ring
      _ ≤ (∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m) * (-h_m (γ' 0) (γ' 0)) :=
          mul_le_mul hpow_lb hhm0_lb (by positivity) hint_nn
  have hγ0_z : ‖γ 0 - z‖ = δ := by
    have hsub : γ 0 - z = (-(δ / R)) • z := by
      rw [hγ0]
      calc ((R - δ) / R) • z - z = ((R - δ) / R) • z - (1 : ℝ) • z := by rw [one_smul]
        _ = ((R - δ) / R - 1) • z := (sub_smul _ _ _).symm
        _ = (-(δ / R)) • z := by congr 1; field_simp [hR.ne']; ring
    rw [hsub, norm_smul, hz, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ_pos hR)]
    field_simp [hR.ne']
  have hδ_le_rt : δ ≤ √(R - r₀) * √δ := by
    have h1 : √δ ≤ √(R - r₀) := Real.sqrt_le_sqrt hδ_le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
    rwa [Real.mul_self_sqrt hδ_pos.le] at h2
  have hpt_diff : ∀ t ∈ Icc (-τ) τ,
      |(g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)| ≤
        ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ))) *
          δ ^ m * √δ := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    have henc := grazing_parabola_enclosure_1D hgeo.hτ hφ_d hφ'_d (by rw [hγ0_norm])
      hgeo.tan_zero (fun s hs => (hφ''_bd s hs).1) (fun s hs => (hφ''_bd s hs).2) t ht
    have hγ_ge_r : R - δ ≤ ‖γ t‖ := by
      have hsq : (R - δ) ^ 2 ≤ ‖γ t‖ ^ 2 := by
        linarith [henc.1, mul_nonneg hκ_pos.le (sq_nonneg t)]
      rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq (norm_nonneg (γ t))]
      exact Real.sqrt_le_sqrt hsq
    have hdep_nn : 0 ≤ R - ‖γ t‖ := by linarith [(hgeo.in_shell t ht).2]
    have hdep_le : R - ‖γ t‖ ≤ δ := by linarith
    have hdep_m : (R - ‖γ t‖) ^ m ≤ δ ^ m := pow_le_pow_left₀ hdep_nn hdep_le m
    have ht_le : |t| ≤ τ := abs_le.2 ht
    have hγ_dist : ‖γ t - z‖ ≤ (√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ := by
      have h1 : ‖γ t - z‖ ≤ δ + (1 / √c₀) * τ := by
        calc ‖γ t - z‖ = ‖(γ t - γ 0) + (γ 0 - z)‖ := by congr 1; abel
          _ ≤ ‖γ t - γ 0‖ + ‖γ 0 - z‖ := norm_add_le _ _
          _ ≤ (1 / √c₀) * |t| + δ := add_le_add (hdrift t ht).1 (le_of_eq hγ0_z)
          _ ≤ (1 / √c₀) * τ + δ := by
              have := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 1 / √c₀); linarith
          _ = δ + (1 / √c₀) * τ := add_comm _ _
      have h2 := mul_le_mul_of_nonneg_left hτ_hi (by positivity : 0 ≤ 1 / √c₀)
      linarith
    have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ := by
      calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * |t| := (hdrift t ht).2
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * τ := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * (√(2 * R / κ) * √δ) :=
            mul_le_mul_of_nonneg_left hτ_hi (by positivity)
        _ = (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ := by ring
    have hdec : (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0) =
        ((g₁ (γ t) - g₀ (γ t)) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t) +
        (R - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_add]
      rw [hhm_symm (γ' t) (γ' 0)]; ring
    rw [hdec]
    have hT1 : |((g₁ (γ t) - g₀ (γ t)) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)| ≤
        (1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by
      have h1 := ContinuousLinearMap.le_opNorm₂
        ((g₁ (γ t) - g₀ (γ t)) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)
      rw [Real.norm_eq_abs] at h1
      have hv2 : ‖γ' t‖ * ‖γ' t‖ ≤ 1 / c₀ := by
        have := mul_le_mul (hvel t ht).2 (hvel t ht).2 (norm_nonneg _) (by positivity)
        rwa [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc₀.le] at this
      have hrem := hasymp (γ t) (hgeo.in_shell t ht)
      have hbracket : (R - ‖γ t‖) ^ (m + 1) + (R - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
          (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by
        have ha : (R - ‖γ t‖) ^ (m + 1) ≤ δ ^ m * (√(R - r₀) * √δ) := by
          rw [pow_succ]
          exact mul_le_mul hdep_m (hdep_le.trans hδ_le_rt) hdep_nn (by positivity)
        have hb : (R - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
            δ ^ m * ((√(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * √δ) :=
          mul_le_mul hdep_m hγ_dist (norm_nonneg _) (by positivity)
        linarith
      calc |((g₁ (γ t) - g₀ (γ t)) - (R - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)|
          ≤ ‖(g₁ (γ t) - g₀ (γ t)) - (R - ‖γ t‖) ^ m • h_m‖ * (‖γ' t‖ * ‖γ' t‖) := by linarith
        _ ≤ (C_rem * ((2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ)) * (1 / c₀) :=
            mul_le_mul (hrem.trans (mul_le_mul_of_nonneg_left hbracket hCrem_nn)) hv2
              (by positivity) (by positivity)
        _ = (1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) * δ ^ m * √δ := by ring
    have hT2 : |(R - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * δ ^ m * √δ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hdep_nn m)]
      have h1 := ContinuousLinearMap.le_opNorm₂ h_m (γ' t - γ' 0) (γ' t + γ' 0)
      rw [Real.norm_eq_abs] at h1
      have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
        calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
          _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
          _ = 2 / √c₀ := by ring
      have h2 : |h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * √δ := by
        calc |h_m (γ' t - γ' 0) (γ' t + γ' 0)|
            ≤ ‖h_m‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ := h1
          _ ≤ ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ) * √δ) * (2 / √c₀) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvel_diff (norm_nonneg h_m)) hsum
                (norm_nonneg _) (by positivity)
          _ = (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * √δ := by ring
      have h3 := mul_le_mul hdep_m h2 (abs_nonneg _) (by positivity)
      linarith [show δ ^ m * ((2 / √c₀) * ‖h_m‖ *
          ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * √δ) =
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ)) * δ ^ m * √δ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hγ_c : ContinuousOn γ (Icc (-τ) τ) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hhγ_c : ContinuousOn (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) (Icc (-τ) τ) := by
    have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hg₁_c.comp hγ_c (fun t ht => hgeo.in_shell t ht)).clm_apply hgeo.cont_γ').clm_apply
        hgeo.cont_γ'
    have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
      ((hg₀_c.comp hγ_c fun t ht => by
        simpa [Metric.mem_closedBall, dist_zero_right] using (hgeo.in_shell t ht).2).clm_apply
          hgeo.cont_γ').clm_apply hgeo.cont_γ'
    exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [sub_apply, Pi.sub_apply]
  have hlead_c : ContinuousOn (fun t => (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) (Icc (-τ) τ) :=
    ((continuousOn_const.sub hγ_c.norm).pow m).mul continuousOn_const
  have herr_int : -(∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) ≤
      C_err * δ ^ m * δ := by
    have hsplit : (∫ t in (-τ)..τ, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) -
        (∫ t in (-τ)..τ, (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) =
        ∫ t in (-τ)..τ, ((g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) -
          (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) :=
      (intervalIntegral.integral_sub
        (hhγ_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (hlead_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))).symm
    have habs_int : |∫ t in (-τ)..τ, ((g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) -
        (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0))| ≤ C_err * δ ^ m * δ := by
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hgeo.hτ])).trans ?_
      set M_pt : ℝ := ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ))) * δ ^ m * √δ
      have hdiff_abs_c : ContinuousOn
          (fun t => |(g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) - (R - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)|)
          (Icc (-τ) τ) := (hhγ_c.sub hlead_c).abs
      have hm := intervalIntegral.integral_mono_on (by linarith [hgeo.hτ])
        (hdiff_abs_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (intervalIntegrable_const (μ := volume) (c := M_pt)) hpt_diff
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2τ_le : τ - -τ ≤ 2 * √(2 * R / κ) * √δ := by linarith
      have hprod := mul_le_mul_of_nonneg_right h2τ_le (by positivity : 0 ≤ M_pt)
      have hrew : 2 * √(2 * R / κ) * √δ * M_pt = C_err * δ ^ m * δ := by
        dsimp only [C_err, M_pt]
        have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ_pos.le
        calc 2 * √(2 * R / κ) * √δ * (((1 / c₀) * C_rem *
              (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ))) * δ ^ m * √δ)
            = 2 * √(2 * R / κ) * ((1 / c₀) * C_rem * (2 * √(R - r₀) + (1 / √c₀) * √(2 * R / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R / κ))) * δ ^ m *
              (√δ * √δ) := by ring
          _ = _ := by rw [hsq]
      linarith
    have hle_diff := (abs_le.1 habs_int).2
    linarith
  have hcomb : c_sig * (-h_m v v) * δ ^ m * √δ ≤ C_err * δ ^ m * δ := hsig_lb.trans herr_int
  have hcancel : c_sig * (-h_m v v) ≤ C_err * √δ := by
    have hpos_f : 0 < δ ^ m * √δ := by positivity
    have hL : c_sig * (-h_m v v) * δ ^ m * √δ = (c_sig * (-h_m v v)) * (δ ^ m * √δ) := by ring
    have hR_eq : C_err * δ ^ m * δ = (C_err * √δ) * (δ ^ m * √δ) := by
      have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ_pos.le
      calc C_err * δ ^ m * δ = C_err * δ ^ m * (√δ * √δ) := by rw [hsq]
        _ = (C_err * √δ) * (δ ^ m * √δ) := by ring
    rw [hL, hR_eq] at hcomb
    exact le_of_mul_le_mul_right hcomb hpos_f
  have hrt_le : √δ ≤ c_sig * (-h_m v v) / (2 * (C_err + 1)) := by
    calc √δ ≤ √((c_sig * (-h_m v v) / (2 * (C_err + 1))) ^ 2) :=
          Real.sqrt_le_sqrt (min_le_right _ _)
      _ = c_sig * (-h_m v v) / (2 * (C_err + 1)) :=
          Real.sqrt_sq (div_nonneg (mul_nonneg hcsig_pos.le hpos.le) (by linarith))
  have h2 : C_err * √δ ≤ (C_err + 1) * (c_sig * (-h_m v v) / (2 * (C_err + 1))) := by
    have ha : C_err * √δ ≤ (C_err + 1) * √δ :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg δ)
    exact ha.trans (mul_le_mul_of_nonneg_left hrt_le (by linarith))
  have h3 : (C_err + 1) * (c_sig * (-h_m v v) / (2 * (C_err + 1))) = c_sig * (-h_m v v) / 2 := by
    have hne : C_err + 1 ≠ 0 := by linarith
    field_simp [hne]
  linarith [mul_pos hcsig_pos hpos]

/-! ## Section 3: Arbitrary-Amplitude Nonlinear All-Order Jet Determination, Radially Analytic
Outer-Shell Rigidity & Diffeomorphism Form (for a given radial gauge `ψ`) -/

/-- **Arbitrary-Amplitude Nonlinear All-Order Normal-Jet Determination (`∀ m : ℕ, J m = 0`):**
for TWO general non-radial `C¹` SPD 3D metrics `(g₀, Dg₀)` and `(g₁, Dg₁)` both strictly
radial-foliation convex on `outerShell3D r₀ R` (ZERO smallness on `g₁ - g₀`, ZERO radial symmetry
on either metric, ZERO assumption on `‖x‖ < r₀`), if `g₁ - g₀` admits radial Taylor jets
`J : ℕ → ...` at `z ∈ S²_R` that are symmetric and radial-gauged (`J m z w = 0`), and equal
nonlinear boundary distances `riemBdryDist g₁ R = riemBdryDist g₀ R` hold along shallow minimizing
`g₀`- and `g₁`-grazing geodesics at `z`, then **`∀ m : ℕ, J m = 0` IDENTICALLY**! -/
theorem nonradial_nonlinear_all_order_jets_vanish_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {J : ℕ → EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hMDg₁_nn : 0 ≤ M_Dg₁)
    (hconv₁ : (3 / (2 * c₁)) * M_Dg₁ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hg₁_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ x u w = g₁ x w u)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₁ y a b) (Dg₁ x a b) (Metric.closedBall 0 R) x)
    (hg₁_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₁ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hg₁_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₁ x w w ≤ C₁ * ‖w‖ ^ 2)
    (hDg₁_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₁ x u v w| ≤ M_Dg₁ * ‖u‖ * ‖v‖ * ‖w‖)
    (hz : ‖z‖ = R)
    (hJ_symm : ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J m u w = J m w u)
    (hJ_rad : ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J m z w = 0)
    (htaylor : ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₀ R,
      ‖(g₁ x - g₀ x) - ∑ k ∈ Finset.range N, (R - ‖x‖) ^ k • J k‖ ≤
        C_N * ((R - ‖x‖) ^ N + (R - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hgraz₀ : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ ∧
        riemBdryDist g₀ R (γ (-τ)) (γ τ) ≤ riemBdryDist g₁ R (γ (-τ)) (γ τ))
    (hgraz₁ : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R τ ∧
        γ 0 = ((R - δ) / R) • z ∧
        γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
        riemBdryDist g₁ R (γ (-τ)) (γ τ) = 2 * τ ∧
        riemBdryDist g₁ R (γ (-τ)) (γ τ) ≤ riemBdryDist g₀ R (γ (-τ)) (γ τ)) :
    ∀ m : ℕ, J m = 0 := by
  have hR : 0 < R := hr₀.trans hr₀R
  have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  have hsh_sub : outerShell3D r₀ R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    obtain ⟨C_rem, hCrem_nn, hrem⟩ := htaylor (m + 1)
    have hasymp_fwd : ∀ x ∈ outerShell3D r₀ R,
        ‖(g₁ x - g₀ x) - (R - ‖x‖) ^ m • J m‖ ≤
          C_rem * ((R - ‖x‖) ^ (m + 1) + (R - ‖x‖) ^ m * ‖x - z‖) := by
      intro x hx
      have hsum_eq : ∑ k ∈ Finset.range (m + 1), (R - ‖x‖) ^ k • J k = (R - ‖x‖) ^ m • J m := by
        rw [Finset.sum_range_succ]
        have hprev : ∑ k ∈ Finset.range m, (R - ‖x‖) ^ k • J k = 0 :=
          Finset.sum_eq_zero fun k hk => by
            rw [ih k (Finset.mem_range.1 hk)]
            ext u w; simp
        rw [hprev]
        ext u w; simp only [add_apply, zero_apply]; exact zero_add _
      have h1 := hrem x hx
      rw [hsum_eq, Nat.add_sub_cancel] at h1
      exact h1
    have hasymp_rev : ∀ x ∈ outerShell3D r₀ R,
        ‖(g₀ x - g₁ x) - (R - ‖x‖) ^ m • (-J m)‖ ≤
          C_rem * ((R - ‖x‖) ^ (m + 1) + (R - ‖x‖) ^ m * ‖x - z‖) := by
      intro x hx
      have heq : (g₀ x - g₁ x) - (R - ‖x‖) ^ m • (-J m) =
          -((g₁ x - g₀ x) - (R - ‖x‖) ^ m • J m) := by
        ext u w; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring
      rw [heq]
      have hnn : 0 ≤ C_rem * ((R - ‖x‖) ^ (m + 1) + (R - ‖x‖) ^ m * ‖x - z‖) := by
        have hdep : 0 ≤ R - ‖x‖ := by linarith [hx.2]
        positivity
      exact sym2_opNorm_neg_le hnn (hasymp_fwd x hx)
    have hnn_fwd : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 → 0 ≤ J m v v :=
      nonradial_nonlinear_order_m_jet_nonneg_3D m hr₀ hr₀R hc₀ hC₀ hMDg₀_nn hCrem_nn hconv₀
        hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd (hg₁_c.mono hsh_sub)
        (fun x hx w => le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hg₁_lo x hx w))
        hz (hJ_symm m) hasymp_fwd hgraz₀
    have hnn_rev : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 →
        0 ≤ (-J m) v v :=
      nonradial_nonlinear_order_m_jet_nonneg_3D m hr₀ hr₀R hc₁ hC₁ hMDg₁_nn hCrem_nn hconv₁
        hg₁_symm hg₁_c hg₁_d hg₁_lo hg₁_hi hDg₁_bd (hg₀_c.mono hsh_sub)
        (fun x hx w => le_trans (mul_nonneg hc₀.le (sq_nonneg _)) (hg₀_lo x hx w))
        hz (fun u w => by simp only [neg_apply, hJ_symm m u w]) hasymp_rev hgraz₁
    have hnorm0 : ‖J m‖ ≤ 0 := by
      refine radial_gauge_sym2_opNorm_le_tan hz_ne le_rfl (hJ_symm m) (hJ_rad m) fun v hv hvz => ?_
      have h1 := hnn_fwd v hv hvz
      have h2 := hnn_rev v hv hvz
      simp only [neg_apply] at h2
      have h0 : J m v v = 0 := by linarith
      rw [h0, abs_zero]
    ext u w
    have h1 := ContinuousLinearMap.le_opNorm₂ (J m) u w
    rw [Real.norm_eq_abs] at h1
    have h2 : |J m u w| ≤ 0 := h1.trans (by
      calc ‖J m‖ * ‖u‖ * ‖w‖ ≤ 0 * ‖u‖ * ‖w‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hnorm0 (norm_nonneg u)) (norm_nonneg w)
        _ = 0 := by ring)
    simpa using abs_nonpos_iff.1 h2

/-- **Arbitrary-Amplitude Nonlinear Non-Radial Radially Analytic Outer-Shell Boundary Rigidity:**
for TWO general non-radial, non-conformal `C¹` SPD 3D metrics `(g₀, Dg₀)` and `(g₁, Dg₁)` both
strictly radial-foliation convex on `outerShell3D r₀ R` (ZERO smallness on `g₁ - g₀`, ZERO radial
symmetry on either metric, ZERO finite angular bandlimit, ZERO assumption on any trapping core
`‖x‖ < r₀`!), if `g₁ - g₀` admits a convergent radial power series at every boundary ray with
symmetric radial-gauged jets `J z m` and equal nonlinear boundary distances
`riemBdryDist g₁ R = riemBdryDist g₀ R` hold on shallow minimizing `g₀`- and `g₁`-grazing geodesics
near `S²_R`, then **`g₁ x = g₀ x` IDENTICALLY ON ALL OF `outerShell3D r₀ R`**! The existence of
these minimizing grazing geodesics for both metrics is the hypothesis `hgraz₀`, `hgraz₁`; the
convexity is the gradient bound `hconv₀`, `hconv₁`. -/
theorem nonradial_nonlinear_outer_shell_analytic_rigidity_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {J : EuclideanSpace ℝ (Fin 3) → ℕ →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hMDg₁_nn : 0 ≤ M_Dg₁)
    (hconv₁ : (3 / (2 * c₁)) * M_Dg₁ * R < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hg₁_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₁ x u w = g₁ x w u)
    (hg₁_c : ContinuousOn g₁ (Metric.closedBall 0 R))
    (hg₁_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₁ y a b) (Dg₁ x a b) (Metric.closedBall 0 R) x)
    (hg₁_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₁ * ‖w‖ ^ 2 ≤ g₁ x w w)
    (hg₁_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₁ x w w ≤ C₁ * ‖w‖ ^ 2)
    (hDg₁_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₁ x u v w| ≤ M_Dg₁ * ‖u‖ * ‖v‖ * ‖w‖)
    (hJ_symm : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u)
    (hJ_rad : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0)
    (htaylor : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₀ R,
        ‖(g₁ x - g₀ x) - ∑ k ∈ Finset.range N, (R - ‖x‖) ^ k • J z k‖ ≤
          C_N * ((R - ‖x‖) ^ N + (R - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hseries : ∀ x ∈ outerShell3D r₀ R,
      g₁ x - g₀ x = ∑' m : ℕ, (R - ‖x‖) ^ m • J ((R / ‖x‖) • x) m)
    (hgraz₀ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
        ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
          γ 0 = ((R - δ) / R) • z ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ)
    (hgraz₁ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
        ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsNonRadialGrazingGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R τ ∧
          γ 0 = ((R - δ) / R) • z ∧
          γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
          riemBdryDist g₁ R (γ (-τ)) (γ τ) = 2 * τ)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₀ R x y) :
    ∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x := by
  have hR : 0 < R := hr₀.trans hr₀R
  intro x hx
  have hx_pos : 0 < ‖x‖ := hr₀.trans_le hx.1
  set z : EuclideanSpace ℝ (Fin 3) := (R / ‖x‖) • x
  have hz_norm : ‖z‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hx_pos.le)]
    field_simp [hx_pos.ne']
  have hz_mem : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
    simpa [Metric.mem_sphere, dist_zero_right] using hz_norm
  have hJ0 : ∀ m : ℕ, J z m = 0 :=
    nonradial_nonlinear_all_order_jets_vanish_3D hr₀ hr₀R hc₀ hC₀ hMDg₀_nn hconv₀ hc₁ hC₁
      hMDg₁_nn hconv₁ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₁_symm hg₁_c hg₁_d hg₁_lo hg₁_hi
      hDg₁_bd hz_norm (hJ_symm z hz_mem) (hJ_rad z hz_mem) (htaylor z hz_mem)
      (fun v δ hv hvz hδ hδ_le => by
        obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin⟩ := hgraz₀ z hz_mem v δ hv hvz hδ hδ_le
        refine ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin, ?_⟩
        have hbm : γ (-τ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hgeo.bdry_neg
        have hbp : γ τ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hgeo.bdry_pos
        rw [heq_dist _ hbm _ hbp])
      (fun v δ hv hvz hδ hδ_le => by
        obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin⟩ := hgraz₁ z hz_mem v δ hv hvz hδ hδ_le
        refine ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hmin, ?_⟩
        have hbm : γ (-τ) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hgeo.bdry_neg
        have hbp : γ τ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hgeo.bdry_pos
        rw [heq_dist _ hbm _ hbp])
  have hdiff0 : g₁ x - g₀ x = 0 := by
    rw [hseries x hx]
    have hzero : (fun m : ℕ => (R - ‖x‖) ^ m • J z m) = fun _ => 0 :=
      funext fun m => by rw [hJ0 m]; ext u w; simp
    rw [hzero, tsum_zero]
  ext u w
  have h0 := congrArg (fun T => T u w) hdiff0
  simp only [sub_apply, zero_apply] at h0
  linarith

/-- **Nonlinear Non-Radial Outer-Shell Boundary Rigidity, Diffeomorphism Form (for a Given
Boundary-Fixing Radial Gauge `ψ`):**
the gauge `ψ` is a hypothesis, not constructed here, and the assumptions of
`nonradial_nonlinear_outer_shell_analytic_rigidity_3D` are asked of `g₀` and `ψ* g₁`. The proof
fuses `nonradial_nonlinear_outer_shell_analytic_rigidity_3D` with `B2a`'s exact diffeomorphism
invariance `riemBdryDist_diffeo_invariant`: given ANY boundary-fixing `C¹` diffeomorphism
`(ψ, ψInv, Dψ, DψInv)` of `closedBall 0 R` placing `ψ* g₁` into radial gauge relative to `g₀` on
`outerShell3D r₀ R` (e.g. from `NC-2b`), equal nonlinear boundary distances
`riemBdryDist g₁ R = riemBdryDist g₀ R` force **`pullbackMetric ψ Dψ g₁ x = g₀ x` identically on
ALL of `outerShell3D r₀ R`**! -/
theorem nonradial_nonlinear_diffeo_outer_shell_rigidity_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁pb : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {ψ ψInv : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {Dψ DψInv : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    {J : EuclideanSpace ℝ (Fin 3) → ℕ →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
    (hc₁ : 0 < c₁) (hC₁ : 0 < C₁) (hMDg₁_nn : 0 ≤ M_Dg₁)
    (hconv₁ : (3 / (2 * c₁)) * M_Dg₁ * R < 1)
    (hmaps : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ψ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hmapsInv : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ψInv z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R)
    (hψ_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivWithinAt ψ (Dψ z) (Metric.closedBall 0 R) z)
    (hψInv_d : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      HasFDerivWithinAt ψInv (DψInv z) (Metric.closedBall 0 R) z)
    (hDψ_c : ContinuousOn Dψ (Metric.closedBall 0 R))
    (hDψInv_c : ContinuousOn DψInv (Metric.closedBall 0 R))
    (hcomp : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R, ψ (ψInv z) = z)
    (hDcomp : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ v : EuclideanSpace ℝ (Fin 3), Dψ (ψInv z) (DψInv z v) = v)
    (hbdry : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψ z = z)
    (hbdryInv : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, ψInv z = z)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C₀ * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hg₁pb_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        pullbackMetric ψ Dψ g₁ x u w = pullbackMetric ψ Dψ g₁ x w u)
    (hg₁pb_c : ContinuousOn (pullbackMetric ψ Dψ g₁) (Metric.closedBall 0 R))
    (hg₁pb_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => pullbackMetric ψ Dψ g₁ y a b) (Dg₁pb x a b)
          (Metric.closedBall 0 R) x)
    (hg₁pb_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
      c₁ * ‖w‖ ^ 2 ≤ pullbackMetric ψ Dψ g₁ x w w)
    (hg₁pb_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3),
      pullbackMetric ψ Dψ g₁ x w w ≤ C₁ * ‖w‖ ^ 2)
    (hDg₁pb_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₁pb x u v w| ≤ M_Dg₁ * ‖u‖ * ‖v‖ * ‖w‖)
    (hJ_symm : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u)
    (hJ_rad : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0)
    (htaylor : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₀ R,
        ‖(pullbackMetric ψ Dψ g₁ x - g₀ x) - ∑ k ∈ Finset.range N, (R - ‖x‖) ^ k • J z k‖ ≤
          C_N * ((R - ‖x‖) ^ N + (R - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hseries : ∀ x ∈ outerShell3D r₀ R,
      pullbackMetric ψ Dψ g₁ x - g₀ x = ∑' m : ℕ, (R - ‖x‖) ^ m • J ((R / ‖x‖) • x) m)
    (hgraz₀ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
        ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R τ ∧
          γ 0 = ((R - δ) / R) • z ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ)) (γ τ) = 2 * τ)
    (hgraz₁ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R - r₀ →
        ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsNonRadialGrazingGeodesic3D (pullbackMetric ψ Dψ g₁) Dg₁pb γ γ' γ'' r₀ R τ ∧
          γ 0 = ((R - δ) / R) • z ∧
          γ' 0 = (1 / √(pullbackMetric ψ Dψ g₁ (γ 0) v v)) • v ∧
          riemBdryDist (pullbackMetric ψ Dψ g₁) R (γ (-τ)) (γ τ) = 2 * τ)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₀ R x y) :
    ∀ x ∈ outerShell3D r₀ R, pullbackMetric ψ Dψ g₁ x = g₀ x := by
  refine nonradial_nonlinear_outer_shell_analytic_rigidity_3D hr₀ hr₀R hc₀ hC₀ hMDg₀_nn hconv₀
    hc₁ hC₁ hMDg₁_nn hconv₁ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd hg₁pb_symm hg₁pb_c hg₁pb_d
    hg₁pb_lo hg₁pb_hi hDg₁pb_bd hJ_symm hJ_rad htaylor hseries hgraz₀ hgraz₁ ?_
  intro x hx y hy
  rw [riemBdryDist_diffeo_invariant ψ ψInv Dψ DψInv g₁ hmaps hmapsInv hψ_d hψInv_d hDψ_c
    hDψInv_c hcomp hDcomp hbdry hbdryInv hx hy, heq_dist x hx y hy]

/-! ## Section 4: Concrete Non-Radial, Off-Diagonal Anisotropic Curved 3D Pair Witness -/

/-- **Concrete Non-Radial Anisotropic Curved 3D Nonlinear Pair Rigidity Witness:**
instantiating `NC-6` on TWO genuinely non-radial, off-diagonal, non-conformal curved 3D metrics
`g₀ = nonRadialAnisoCurvedMetric3D ε₁` and `g₁ = nonRadialAnisoCurvedMetric3D ε₂`
(`|ε₁|, |ε₂| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1` certifies:
1. Quantitative nonlinear `1/2`-Hölder parameter stability `|ε₂ - ε₁| ≤ C * (B^{1/2} + B)` directly
   from noisy nonlinear boundary distances along shallow minimizing grazing geodesics at the exact
   Pythagorean boundary point `z₀ = (3/5) e₀ + (4/5) e₂ ∈ S²_1` and unit tangent
   `v₀ = (12/25) e₀ + (4/5) e₁ - (9/25) e₂ ⊥ z₀` (ZERO radial gauge needed!);
2. Parameter rigidity `ε₁ = ε₂` at `B = 0`, given minimizing grazing geodesics of both metrics at
   every depth (assumed, not proved);
3. Full arbitrary-amplitude nonlinear radial-analytic outer-shell rigidity around
   `g₀ = nonRadialAnisoCurvedMetric3D ε₁` against ANY other strictly convexly foliated non-radial
   3D metric `g₁` whose difference `g₁ - g₀` is radially real-analytic in radial gauge on
   `outerShell3D (1 / 2) 1`! -/
theorem nonRadialAnisoCurvedMetric3D_pair_nonlinear_rigidity_witness_3D
    {ε₁ ε₂ : ℝ} (hε₁ : |ε₁| ≤ 1 / 10) (hε₂ : |ε₂| ≤ 1 / 10) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε₁
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε₁
    let g₁ := nonRadialAnisoCurvedMetric3D ε₂
    let Dg₁ := nonRadialAnisoCurvedMetric3DDeriv ε₂
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    let e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    let e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    let z₀ : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e2
    let v₀ : EuclideanSpace ℝ (Fin 3) :=
      (12 / 25 : ℝ) • e0 + (4 / 5 : ℝ) • e1 - (9 / 25 : ℝ) • e2
    (∃ C_param : ℝ, 0 < C_param ∧
      ∀ (B : ℝ), 0 ≤ B →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z₀ ∧
            γ' 0 = (1 / √(g₀ (γ 0) v₀ v₀)) • v₀ ∧
            riemBdryDist g₀ 1 (γ (-τ)) (γ τ) = 2 * τ ∧
            riemBdryDist g₀ 1 (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₁ 1 (γ (-τ)) (γ τ)) →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g₁ Dg₁ γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z₀ ∧
            γ' 0 = (1 / √(g₁ (γ 0) v₀ v₀)) • v₀ ∧
            riemBdryDist g₁ 1 (γ (-τ)) (γ τ) = 2 * τ ∧
            riemBdryDist g₁ 1 (γ (-τ)) (γ τ) - B ≤ riemBdryDist g₀ 1 (γ (-τ)) (γ τ)) →
        |ε₂ - ε₁| ≤ C_param * (B ^ (1 / 2 : ℝ) + B)) ∧
    (∀ (g' : EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (Dg' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
          EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        (c₁ C₁ M_Dg₁ : ℝ)
        (J : EuclideanSpace ℝ (Fin 3) → ℕ →
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      0 < c₁ → 0 < C₁ → 0 ≤ M_Dg₁ → (3 / (2 * c₁)) * M_Dg₁ * 1 < 1 →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ u w : EuclideanSpace ℝ (Fin 3), g' x u w = g' x w u) →
      ContinuousOn g' (Metric.closedBall 0 1) →
      (∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ a b : EuclideanSpace ℝ (Fin 3),
          HasFDerivWithinAt (fun y => g' y a b) (Dg' x a b) (Metric.closedBall 0 1) x) →
      (∀ x ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), c₁ * ‖w‖ ^ 2 ≤ g' x w w) →
      (∀ x ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), g' x w w ≤ C₁ * ‖w‖ ^ 2) →
      (∀ x ∈ outerShell3D (1 / 2) 1, ∀ u v w : EuclideanSpace ℝ (Fin 3),
        |Dg' x u v w| ≤ M_Dg₁ * ‖u‖ * ‖v‖ * ‖w‖) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D (1 / 2) 1,
          ‖(g' x - g₀ x) - ∑ k ∈ Finset.range N, (1 - ‖x‖) ^ k • J z k‖ ≤
            C_N * ((1 - ‖x‖) ^ N + (1 - ‖x‖) ^ (N - 1) * ‖x - z‖)) →
      (∀ x ∈ outerShell3D (1 / 2) 1,
        g' x - g₀ x = ∑' m : ℕ, (1 - ‖x‖) ^ m • J ((1 / ‖x‖) • x) m) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
          ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z ∧
            γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
            riemBdryDist g₀ 1 (γ (-τ)) (γ τ) = 2 * τ) →
      (∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
          ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ 1 - 1 / 2 →
          ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsNonRadialGrazingGeodesic3D g' Dg' γ γ' γ'' (1 / 2) 1 τ ∧
            γ 0 = ((1 - δ) / 1) • z ∧
            γ' 0 = (1 / √(g' (γ 0) v v)) • v ∧
            riemBdryDist g' 1 (γ (-τ)) (γ τ) = 2 * τ) →
      (∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          riemBdryDist g' 1 x y = riemBdryDist g₀ 1 x y) →
      ∀ x ∈ outerShell3D (1 / 2) 1, g' x = g₀ x) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε₁
  obtain ⟨hs1, hc1, hd1, hlo1, hhi1, hDg1, hconv1, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε₂
  have hsh_sub : outerShell3D (1 / 2) 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
    fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  constructor
  · set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
    set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
    set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
    set z₀ : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e2
    set v₀ : EuclideanSpace ℝ (Fin 3) :=
      (12 / 25 : ℝ) • e0 + (4 / 5 : ℝ) • e1 - (9 / 25 : ℝ) • e2
    have he0 : ‖e0‖ = 1 := by simp [e0]
    have he00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, he0]; norm_num
    have he11 : inner ℝ e1 e1 = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp [e1]
    have he22 : inner ℝ e2 e2 = 1 := by
      rw [real_inner_self_eq_norm_sq]; simp [e2]
    have he01 : inner ℝ e0 e1 = 0 := by
      simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have he02 : inner ℝ e0 e2 = 0 := by
      simp [e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have he12 : inner ℝ e1 e2 = 0 := by
      simp [e1, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    have he10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, he01]
    have he20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm, he02]
    have he21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, he12]
    have hz₀_norm : ‖z₀‖ = 1 := by
      have hsq : ‖z₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [z₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          conj_trivial, he00, he22, he02, he20]
        norm_num
      nlinarith [norm_nonneg z₀]
    have hv₀_norm : ‖v₀‖ = 1 := by
      have hsq : ‖v₀‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v₀, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
          inner_smul_left, inner_smul_right, conj_trivial, he00, he11, he22, he01, he10, he02,
          he20, he12, he21]
        norm_num
      nlinarith [norm_nonneg v₀]
    have hvz₀ : inner ℝ v₀ z₀ = 0 := by
      simp only [v₀, z₀, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left,
        inner_smul_right, conj_trivial, he00, he22, he02, he20, he10, he12]
      norm_num
    have he0_z₀ : inner ℝ e0 z₀ = 3 / 5 := by
      simp only [z₀, inner_add_right, inner_smul_right, he00, he02]
      norm_num
    have he0_v₀ : inner ℝ e0 v₀ = 12 / 25 := by
      simp only [v₀, inner_sub_right, inner_add_right, inner_smul_right, he00, he01, he02]
      norm_num
    have he1_v₀ : inner ℝ e1 v₀ = 4 / 5 := by
      simp only [v₀, inner_sub_right, inner_add_right, inner_smul_right, he10, he11, he12]
      norm_num
    have hdiff_val : nonRadialAnisoCurvedMetric3D ε₂ z₀ v₀ v₀ -
        nonRadialAnisoCurvedMetric3D ε₁ z₀ v₀ v₀ = (288 / 625 : ℝ) * (ε₂ - ε₁) := by
      simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, smul_eq_mul,
        anisoShear01_apply]
      change _ + ε₂ * inner ℝ e0 z₀ *
          (inner ℝ e0 v₀ * inner ℝ e1 v₀ + inner ℝ e1 v₀ * inner ℝ e0 v₀) -
        (_ + ε₁ * inner ℝ e0 z₀ *
          (inner ℝ e0 v₀ * inner ℝ e1 v₀ + inner ℝ e1 v₀ * inner ℝ e0 v₀)) = _
      rw [he0_z₀, he0_v₀, he1_v₀]
      ring
    have hdiff_op : ∀ x ∈ outerShell3D (1 / 2) 1,
        ‖nonRadialAnisoCurvedMetric3D ε₂ x - nonRadialAnisoCurvedMetric3D ε₁ x‖ ≤ 1 := by
      intro x hx
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [nonRadialAnisoCurvedMetric3D, sub_apply, add_apply, smul_apply, smul_eq_mul,
        Real.norm_eq_abs]
      have hdec : (conformalMetric (quadIndex 1 (1 / 100)) x u w +
            ε₂ * inner ℝ e0 x * anisoShear01 u w) -
          (conformalMetric (quadIndex 1 (1 / 100)) x u w +
            ε₁ * inner ℝ e0 x * anisoShear01 u w) =
          (ε₂ - ε₁) * inner ℝ e0 x * anisoShear01 u w := by ring
      rw [hdec, abs_mul, abs_mul]
      have hεd : |ε₂ - ε₁| ≤ 1 / 5 := by
        calc |ε₂ - ε₁| ≤ |ε₂| + |ε₁| := abs_sub _ _
          _ ≤ 1 / 10 + 1 / 10 := add_le_add hε₂ hε₁
          _ = 1 / 5 := by norm_num
      have hx1 : |inner ℝ e0 x| ≤ 1 := by
        calc |inner ℝ e0 x| ≤ ‖e0‖ * ‖x‖ := abs_real_inner_le_norm e0 x
          _ = ‖x‖ := by rw [he0, one_mul]
          _ ≤ 1 := hx.2
      have h1 : |ε₂ - ε₁| * |inner ℝ e0 x| ≤ 1 / 5 := by
        calc |ε₂ - ε₁| * |inner ℝ e0 x| ≤ (1 / 5) * 1 :=
              mul_le_mul hεd hx1 (abs_nonneg _) (by norm_num)
          _ = 1 / 5 := mul_one _
      have h2 := mul_le_mul h1 (anisoShear01_abs_le u w) (abs_nonneg _) (by norm_num)
      linarith [show (1 / 5 : ℝ) * (2 * ‖u‖ * ‖w‖) = (2 / 5) * ‖u‖ * ‖w‖ by ring,
        mul_nonneg (norm_nonneg u) (norm_nonneg w)]
    have hdiff_lip : ∀ x₁ ∈ outerShell3D (1 / 2) 1, ∀ x₂ ∈ outerShell3D (1 / 2) 1,
        ‖(nonRadialAnisoCurvedMetric3D ε₂ x₁ - nonRadialAnisoCurvedMetric3D ε₁ x₁) -
          (nonRadialAnisoCurvedMetric3D ε₂ x₂ - nonRadialAnisoCurvedMetric3D ε₁ x₂)‖ ≤
          1 * ‖x₁ - x₂‖ := by
      intro x₁ _ x₂ _
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [nonRadialAnisoCurvedMetric3D, sub_apply, add_apply, smul_apply, smul_eq_mul,
        Real.norm_eq_abs]
      have hdec : ((conformalMetric (quadIndex 1 (1 / 100)) x₁ u w +
              ε₂ * inner ℝ e0 x₁ * anisoShear01 u w) -
            (conformalMetric (quadIndex 1 (1 / 100)) x₁ u w +
              ε₁ * inner ℝ e0 x₁ * anisoShear01 u w)) -
          ((conformalMetric (quadIndex 1 (1 / 100)) x₂ u w +
              ε₂ * inner ℝ e0 x₂ * anisoShear01 u w) -
            (conformalMetric (quadIndex 1 (1 / 100)) x₂ u w +
              ε₁ * inner ℝ e0 x₂ * anisoShear01 u w)) =
          (ε₂ - ε₁) * inner ℝ e0 (x₁ - x₂) * anisoShear01 u w := by
        rw [inner_sub_right]; ring
      rw [hdec, abs_mul, abs_mul]
      have hεd : |ε₂ - ε₁| ≤ 1 / 5 := by
        calc |ε₂ - ε₁| ≤ |ε₂| + |ε₁| := abs_sub _ _
          _ ≤ 1 / 10 + 1 / 10 := add_le_add hε₂ hε₁
          _ = 1 / 5 := by norm_num
      have hx12 : |inner ℝ e0 (x₁ - x₂)| ≤ ‖x₁ - x₂‖ := by
        simpa [he0] using abs_real_inner_le_norm e0 (x₁ - x₂)
      have h1 : |ε₂ - ε₁| * |inner ℝ e0 (x₁ - x₂)| ≤ (1 / 5) * ‖x₁ - x₂‖ :=
        mul_le_mul hεd hx12 (abs_nonneg _) (by norm_num)
      have h2 := mul_le_mul h1 (anisoShear01_abs_le u w) (abs_nonneg _) (by positivity)
      have h3 : (1 / 5 : ℝ) * ‖x₁ - x₂‖ * (2 * ‖u‖ * ‖w‖) =
          (2 / 5) * (1 * ‖x₁ - x₂‖ * ‖u‖ * ‖w‖) := by ring
      have hnn : 0 ≤ 1 * ‖x₁ - x₂‖ * ‖u‖ * ‖w‖ := by positivity
      linarith
    obtain ⟨K₀, hK₀_pos, hstab₀⟩ := nonradial_nonlinear_bdry_one_sided_tan_stability_3D
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0
    obtain ⟨K₁, hK₁_pos, hstab₁⟩ := nonradial_nonlinear_bdry_one_sided_tan_stability_3D
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hconv1 hs1 hc1 hd1 hlo1 hhi1 hDg1
    set K := max K₀ K₁
    have hK_pos : 0 < K := lt_of_lt_of_le hK₀_pos (le_max_left _ _)
    refine ⟨(625 / 288 : ℝ) * (2 * K), by positivity, fun B hB hgraz0 hgraz1 => ?_⟩
    have hlow := hstab₀ z₀ v₀ (nonRadialAnisoCurvedMetric3D ε₂) 1 1 B hz₀_norm hv₀_norm hvz₀
      zero_le_one zero_le_one hB (hc1.mono hsh_sub) (fun x hx => hs1 x (hsh_sub hx))
      (fun x hx w => le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (hlo1 x hx w))
      hdiff_op hdiff_lip hgraz0
    have hneg_op : ∀ x ∈ outerShell3D (1 / 2) 1,
        ‖nonRadialAnisoCurvedMetric3D ε₁ x - nonRadialAnisoCurvedMetric3D ε₂ x‖ ≤ 1 := by
      intro x hx
      have heq : nonRadialAnisoCurvedMetric3D ε₁ x - nonRadialAnisoCurvedMetric3D ε₂ x =
          -(nonRadialAnisoCurvedMetric3D ε₂ x - nonRadialAnisoCurvedMetric3D ε₁ x) := by
        ext u w; simp only [sub_apply, neg_apply]; ring
      rw [heq]; exact sym2_opNorm_neg_le zero_le_one (hdiff_op x hx)
    have hneg_lip : ∀ x₁ ∈ outerShell3D (1 / 2) 1, ∀ x₂ ∈ outerShell3D (1 / 2) 1,
        ‖(nonRadialAnisoCurvedMetric3D ε₁ x₁ - nonRadialAnisoCurvedMetric3D ε₂ x₁) -
          (nonRadialAnisoCurvedMetric3D ε₁ x₂ - nonRadialAnisoCurvedMetric3D ε₂ x₂)‖ ≤
          1 * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ => by
      have heq : (nonRadialAnisoCurvedMetric3D ε₁ x₁ - nonRadialAnisoCurvedMetric3D ε₂ x₁) -
            (nonRadialAnisoCurvedMetric3D ε₁ x₂ - nonRadialAnisoCurvedMetric3D ε₂ x₂) =
          -((nonRadialAnisoCurvedMetric3D ε₂ x₁ - nonRadialAnisoCurvedMetric3D ε₁ x₁) -
            (nonRadialAnisoCurvedMetric3D ε₂ x₂ - nonRadialAnisoCurvedMetric3D ε₁ x₂)) := by
        ext u w; simp only [sub_apply, neg_apply]; ring
      rw [heq]; exact sym2_opNorm_neg_le (by positivity) (hdiff_lip x₁ hx₁ x₂ hx₂)
    have hup := hstab₁ z₀ v₀ (nonRadialAnisoCurvedMetric3D ε₁) 1 1 B hz₀_norm hv₀_norm hvz₀
      zero_le_one zero_le_one hB (hc0.mono hsh_sub) (fun x hx => hs0 x (hsh_sub hx))
      (fun x hx w => le_trans (mul_nonneg (by norm_num) (sq_nonneg _)) (hlo0 x hx w))
      hneg_op hneg_lip hgraz1
    have hrt2 : ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 : ℝ) + 1 = 2 by norm_num, ← Real.sqrt_eq_rpow]
      have : √2 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hrate_le : B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B ≤
        2 * (B ^ (1 / 2 : ℝ) + B) := by
      have h1 := mul_le_mul_of_nonneg_left hrt2 (rpow_nonneg hB (1 / 2 : ℝ))
      linarith
    have hrate_nn : 0 ≤ B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B :=
      add_nonneg (mul_nonneg (rpow_nonneg hB (1 / 2 : ℝ))
        (rpow_nonneg (by norm_num) (1 / 2 : ℝ))) hB
    have hK0_le : K₀ * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B) ≤
        2 * K * (B ^ (1 / 2 : ℝ) + B) := by
      calc K₀ * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B)
          ≤ K * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hrate_nn
        _ ≤ K * (2 * (B ^ (1 / 2 : ℝ) + B)) := mul_le_mul_of_nonneg_left hrate_le hK_pos.le
        _ = 2 * K * (B ^ (1 / 2 : ℝ) + B) := by ring
    have hK1_le : K₁ * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B) ≤
        2 * K * (B ^ (1 / 2 : ℝ) + B) := by
      calc K₁ * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B)
          ≤ K * (B ^ (1 / 2 : ℝ) * ((1 : ℝ) + 1) ^ (1 / 2 : ℝ) + B) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hrate_nn
        _ ≤ K * (2 * (B ^ (1 / 2 : ℝ) + B)) := mul_le_mul_of_nonneg_left hrate_le hK_pos.le
        _ = 2 * K * (B ^ (1 / 2 : ℝ) + B) := by ring
    have habs_val : |(288 / 625 : ℝ) * (ε₂ - ε₁)| ≤ 2 * K * (B ^ (1 / 2 : ℝ) + B) := by
      rw [← hdiff_val]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 288 / 625)] at habs_val
    linarith
  · intro g' Dg' c₁ C₁ M_Dg₁ J hc₁ hC₁ hMDg₁ hconv₁ hg'_s hg'_c hg'_d hg'_lo hg'_hi hDg'_bd
      hJ_s hJ_r htay hser hgraz0 hgraz1 heq
    exact nonradial_nonlinear_outer_shell_analytic_rigidity_3D
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) hconv0 hc₁ hC₁ hMDg₁ hconv₁
      hs0 hc0 hd0 hlo0 hhi0 hDg0 hg'_s hg'_c hg'_d hg'_lo hg'_hi hDg'_bd
      hJ_s hJ_r htay hser hgraz0 hgraz1 heq

end

end MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D
