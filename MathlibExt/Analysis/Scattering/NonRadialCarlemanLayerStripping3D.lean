/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D

/-!
# Non-Radial 3D Outer-Collar Ablation, Multi-Layer & Non-Analytic Flat-Bump Nonlinear Boundary
Rigidity, and 1D Carleman Transport Stability (`NC-7`)

Stacked on `NonRadialNonlinearJetRigidity3D` (`#1519`), this module breaks the global radial
real-analyticity hypothesis of `NC-5`–`NC-6` on **general non-radial, non-conformal** `C¹` SPD
3D outer shells `outerShell3D r₀ R = {z ∈ ℝ³ | r₀ ≤ ‖z‖ ≤ R}` (ZERO smallness on `g₁ - g₀`,
ZERO radial symmetry on `g₀` or `g₁`, ZERO finite angular bandlimit, and ZERO assumption on any
interior trapping core `‖x‖ < r₀`) via four complementary mechanisms. The rigidity theorems assume
`(3 / (2 * cᵢ)) * M_Dgᵢ * R < 1` for both metrics (a gradient bound), and minimizing collar-crossing
geodesics of both metrics at every depth (`hcross₀`, `hcross₁`), whose existence is not proved here:

1. **Section 1 — Exact Nonlinear Outer-Collar Ablation (`IsCollarCrossingGeodesic3D`,
   `collar_ablated_interior_grazing_concavity_3D`,
   `collar_ablated_interior_grazing_xray_nonneg_3D`):**
   whenever `g₁ = g₀` on an outer collar `outerShell3D R₁ R` (`r₀ < R₁ ≤ R`), the outer-collar
   segments `[-τ₂, -τ₁]` and `[τ₁, τ₂]` of any unit-speed `g₀`-minimizing collar-crossing geodesic
   ablate to **EXACT ZERO RESIDUE**, collapsing the outer-boundary `√`-concavity inequality to
   `0 ≤ ∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)` on `r₀ ≤ ‖x‖ ≤ R₁`.
2. **Section 2 — Interior-Sphere Nonlinear Jet Peeling & Multi-Layer Piecewise Radially Analytic
   Nonlinear Outer-Shell Rigidity (`collar_ablated_order_m_jet_nonneg_3D`,
   `collar_ablated_interior_layer_analytic_step_3D`,
   `nonradial_nonlinear_multilayer_outer_shell_rigidity_3D`):**
   peels ALL normal jets at ANY interior interface `S²_{R₁}` directly from outer-boundary distances
   `riemBdryDist g₁ R = riemBdryDist g₀ R`, then propagates rigidity by finite induction across ANY
   concentric layer partition `R = ρ 0 > ρ 1 > ... > ρ k = r₀`, for metrics equal on `S²_R` whose
   difference is radially gauged and radially analytic on each layer, with arbitrary non-analytic
   radial derivative discontinuities at every interface `S²_{ρ j}`.
3. **Section 3 — Truly Non-Analytic `C⁰` / `C^∞` Flat-Bump Nonlinear Layer-Stripping
   (`nonradial_nonlinear_nonanalytic_factorized_bump_rigidity_3D`):**
   locates the sharp support front `R₁ = sSup {r ∈ Icc r₀ R | 0 < φ r}` and destroys arbitrary
   **non-analytic flat perturbations** `g₁ x - g₀ x = φ ‖x‖ • A ((1 / ‖x‖) • x)` (such as
   `exp(-1 / (R₁ - ‖x‖)²) • A(x/‖x‖)`, where EVERY boundary jet vanishes to infinite order at BOTH
   `S²_R` and `S²_{R₁}` and `A(ω)` is ANY continuous sign-changing radial-gauged 2-tensor on `S²`).
4. **Section 4 — 1D Carleman Transport `L²` Stability along One Geodesic &
   Concrete `exp(-1 / (3/4 - ‖x‖)²)` Flat-Bump Witness
   (`nonradial_outer_shell_carleman_transport_stability_3D`, `flatBump1D`,
   `nonRadialAnisoCurvedMetric3D_flat_bump_nonlinear_witness_3D`):**
   combines `NC-4`'s `vector_carleman_pestov_absorption_3D` and strict radial-foliation convexity
   to prove explicit weighted `L²` Carleman transport stability and uniqueness (`λ > 2 M_curv² / κ`)
   along one geodesic, for a free constant `M_curv` in the assumed coupling. It also shows, for
   `nonRadialAnisoCurvedMetric3D ε + (c * flatBump1D (3/4) ‖x‖) • anisoShear01`, that `c = 0`
   follows from the distance inequality if minimizing collar-crossing geodesics of the background
   exist through every depth. That existence is assumed, not proved.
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
open MathlibExt.Analysis.Scattering.NonRadialNonlinearJetRigidity3D

namespace MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D

set_option autoImplicit false

@[expose] public section

private lemma sym2_opNorm_neg_le'
    {T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hT : ‖T‖ ≤ M) : ‖-T‖ ≤ M := by
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun u => ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  simp only [neg_apply, Real.norm_eq_abs, abs_neg]
  have h1 := ContinuousLinearMap.le_opNorm₂ T u w
  rw [Real.norm_eq_abs] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hT (norm_nonneg u)) (norm_nonneg w))

/-! ## Section 1: Exact Nonlinear Outer-Collar Ablation at Interior Level Spheres -/

/-- A non-radial grazing geodesic `γ` on `Icc (-τ₂) τ₂` in `outerShell3D r₀ R` that crosses an
interior level sphere `S²_{R₁}` (`r₀ < R₁ ≤ R`) at `±τ₁` (`0 < τ₁ ≤ τ₂`), remaining inside the
inner sub-shell `outerShell3D r₀ R₁` on `Icc (-τ₁) τ₁` and inside the outer collar
`outerShell3D R₁ R` on `Icc (-τ₂) (-τ₁) ∪ Icc τ₁ τ₂`. -/
structure IsCollarCrossingGeodesic3D
    (g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3))
    (r₀ R₁ R τ₁ τ₂ : ℝ) : Prop where
  hτ₁ : 0 < τ₁
  hτ₁₂ : τ₁ ≤ τ₂
  outer_geo : IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R τ₂
  inner_shell : ∀ t ∈ Icc (-τ₁) τ₁, γ t ∈ outerShell3D r₀ R₁
  inner_bdry_neg : ‖γ (-τ₁)‖ = R₁
  inner_bdry_pos : ‖γ τ₁‖ = R₁
  collar_neg : ∀ t ∈ Icc (-τ₂) (-τ₁), γ t ∈ outerShell3D R₁ R
  collar_pos : ∀ t ∈ Icc τ₁ τ₂, γ t ∈ outerShell3D R₁ R

/-- Restricting a collar-crossing geodesic to `Icc (-τ₁) τ₁` gives a grazing geodesic for the
interior sphere `S²_{R₁}` inside `outerShell3D r₀ R₁`. -/
theorem IsCollarCrossingGeodesic3D.inner_grazing
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} {r₀ R₁ R τ₁ τ₂ : ℝ}
    (hc : IsCollarCrossingGeodesic3D g Dg γ γ' γ'' r₀ R₁ R τ₁ τ₂) :
    IsNonRadialGrazingGeodesic3D g Dg γ γ' γ'' r₀ R₁ τ₁ where
  hτ := hc.hτ₁
  in_shell := hc.inner_shell
  hasDeriv_γ := fun t ht =>
    (hc.outer_geo.hasDeriv_γ t ⟨by linarith [ht.1, hc.hτ₁₂], by linarith [ht.2, hc.hτ₁₂]⟩).mono
      (Icc_subset_Icc (by linarith [hc.hτ₁₂]) hc.hτ₁₂)
  hasDeriv_γ' := fun t ht =>
    (hc.outer_geo.hasDeriv_γ' t ⟨by linarith [ht.1, hc.hτ₁₂], by linarith [ht.2, hc.hτ₁₂]⟩).mono
      (Icc_subset_Icc (by linarith [hc.hτ₁₂]) hc.hτ₁₂)
  cont_γ' := hc.outer_geo.cont_γ'.mono (Icc_subset_Icc (by linarith [hc.hτ₁₂]) hc.hτ₁₂)
  cont_γ'' := hc.outer_geo.cont_γ''.mono (Icc_subset_Icc (by linarith [hc.hτ₁₂]) hc.hτ₁₂)
  ode := fun t ht =>
    hc.outer_geo.ode t ⟨by linarith [ht.1, hc.hτ₁₂], by linarith [ht.2, hc.hτ₁₂]⟩
  tan_zero := hc.outer_geo.tan_zero
  bdry_neg := hc.inner_bdry_neg
  bdry_pos := hc.inner_bdry_pos

/-- **Exact Nonlinear Outer-Collar Ablation Identity:**
when `g₁ = g₀` identically on the outer collar `outerShell3D R₁ R`, the outer-collar segments
`[-τ₂, -τ₁]` and `[τ₁, τ₂]` contribute **EXACT ZERO** to the `√`-concavity upper bound, so
`riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) ≤ 2 * τ₂ + (1 / 2) * ∫_{-τ₁}^{τ₁} (g₁ - g₀)(γ t)(γ' t, γ' t)`
with ZERO smallness assumption on `g₁ - g₀`! -/
theorem collar_ablated_interior_grazing_concavity_3D {r₀ R₁ R τ₁ τ₂ : ℝ}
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
    (hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x)
    (hc : IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1) :
    riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) ≤
      2 * τ₂ + (1 / 2) * ∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) := by
  have hup := nonradial_grazing_concavity_dist_upper_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
    hc.outer_geo hunit
  let F : ℝ → ℝ := fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)
  have hγ_c : ContinuousOn γ (Icc (-τ₂) τ₂) :=
    fun t ht => (hc.outer_geo.hasDeriv_γ t ht).continuousWithinAt
  have hF_c : ContinuousOn F (Icc (-τ₂) τ₂) := by
    have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ₂) τ₂) :=
      ((hg₁_c.comp hγ_c (fun t ht => hc.outer_geo.in_shell t ht)).clm_apply
        hc.outer_geo.cont_γ').clm_apply hc.outer_geo.cont_γ'
    have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ₂) τ₂) :=
      ((hg₀_c.comp hγ_c fun t ht => by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (hc.outer_geo.in_shell t ht).2).clm_apply hc.outer_geo.cont_γ').clm_apply
            hc.outer_geo.cont_γ'
    exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [F, sub_apply, Pi.sub_apply]
  have hle1 : -τ₂ ≤ -τ₁ := by linarith [hc.hτ₁₂]
  have hle2 : -τ₁ ≤ τ₁ := by linarith [hc.hτ₁]
  have hle3 : τ₁ ≤ τ₂ := hc.hτ₁₂
  have hi1 : IntervalIntegrable F volume (-τ₂) (-τ₁) :=
    (hF_c.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (μ := volume) hle1
  have hi2 : IntervalIntegrable F volume (-τ₁) τ₁ :=
    (hF_c.mono (Icc_subset_Icc hle1 hle3)).intervalIntegrable_of_Icc (μ := volume) hle2
  have hi3 : IntervalIntegrable F volume τ₁ τ₂ :=
    (hF_c.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (μ := volume) hle3
  have hsplit1 : (∫ t in (-τ₂)..τ₁, F t) = (∫ t in (-τ₂)..(-τ₁), F t) + (∫ t in (-τ₁)..τ₁, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hsplit2 : (∫ t in (-τ₂)..τ₂, F t) = (∫ t in (-τ₂)..τ₁, F t) + (∫ t in τ₁..τ₂, F t) :=
    (intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3).symm
  have hzero_neg : (∫ t in (-τ₂)..(-τ₁), F t) = 0 := by
    have hcongr : (∫ t in (-τ₂)..(-τ₁), F t) = ∫ _ in (-τ₂)..(-τ₁), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Icc (-τ₂) (-τ₁) := by simpa [Set.uIcc_of_le hle1] using ht
      simp only [F, sub_apply, hcollar_eq (γ t) (hc.collar_neg t ht'), sub_self]
    rw [hcongr, intervalIntegral.integral_zero]
  have hzero_pos : (∫ t in τ₁..τ₂, F t) = 0 := by
    have hcongr : (∫ t in τ₁..τ₂, F t) = ∫ _ in τ₁..τ₂, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      have ht' : t ∈ Icc τ₁ τ₂ := by simpa [Set.uIcc_of_le hle3] using ht
      simp only [F, sub_apply, hcollar_eq (γ t) (hc.collar_pos t ht'), sub_self]
    rw [hcongr, intervalIntegral.integral_zero]
  have hcollapse : (∫ t in (-τ₂)..τ₂, F t) = ∫ t in (-τ₁)..τ₁, F t := by
    rw [hsplit2, hsplit1, hzero_neg, hzero_pos, zero_add, add_zero]
  change riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) ≤ 2 * τ₂ + (1 / 2) * ∫ t in (-τ₁)..τ₁, F t
  rw [← hcollapse]
  exact hup

/-- **Collar-Ablated Interior Grazing X-Ray Positivity:**
if `g₁ = g₀` on the outer collar `outerShell3D R₁ R` and `γ` is `g₀`-minimizing between its outer
boundary endpoints `γ (-τ₂), γ τ₂ ∈ S²_R`, then `riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤
riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂)` forces **`0 ≤ ∫_{-τ₁}^{τ₁} (g₁ - g₀)(γ t)(γ' t, γ' t)`**
with ZERO smallness and ZERO outer-collar residue! -/
theorem collar_ablated_interior_grazing_xray_nonneg_3D {r₀ R₁ R τ₁ τ₂ : ℝ}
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
    (hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x)
    (hc : IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂)
    (hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1)
    (hmin : riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (hdist : riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂)) :
    0 ≤ ∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) := by
  have hup := collar_ablated_interior_grazing_concavity_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
    hcollar_eq hc hunit
  linarith

/-! ## Section 2: Interior-Sphere Nonlinear Jet Peeling & Multi-Layer Piecewise Analytic Rigidity -/

/-- **One-Sided Grazing X-Ray Order-`m` Jet Positivity (Pure Interior-Shell Engine):**
for ANY radius `R₁ > r₀` and ANY strictly radial-foliation convex non-radial 3D metric `(g₀, Dg₀)`
on `outerShell3D r₀ R₁`, nonnegativity `0 ≤ ∫_{-τ₁}^{τ₁} h(γ t)(γ' t, γ' t) dt` on shallow
unit-speed `g₀`-grazing geodesics at `z ∈ S²_{R₁}` forces `0 ≤ h_m v v` for every unit `v ⊥ z`! -/
theorem nonradial_xray_nonneg_order_m_jet_nonneg_3D {r₀ R₁ c₀ C_g M_Dg₀ C_rem : ℝ} (m : ℕ)
    {g₀ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {z : EuclideanSpace ℝ (Fin 3)}
    {h : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {h_m : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀R₁ : r₀ < R₁) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hMDg_nn : 0 ≤ M_Dg₀)
    (hCrem_nn : 0 ≤ C_rem) (hconv : (3 / (2 * c₀)) * M_Dg₀ * R₁ < 1)
    (hg₀_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g₀ x u w = g₀ x w u)
    (hg₀_c : ContinuousOn g₀ (Metric.closedBall 0 R₁))
    (hg₀_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g₀ y a b) (Dg₀ x a b) (Metric.closedBall 0 R₁) x)
    (hg₀_lo : ∀ x ∈ outerShell3D r₀ R₁, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g₀ x w w)
    (hg₀_hi : ∀ x ∈ outerShell3D r₀ R₁, ∀ w : EuclideanSpace ℝ (Fin 3), g₀ x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg₀_bd : ∀ x ∈ outerShell3D r₀ R₁, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg₀ x u v w| ≤ M_Dg₀ * ‖u‖ * ‖v‖ * ‖w‖)
    (hh_c : ∀ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ τ →
      ContinuousOn (fun t => h (γ t) (γ' t) (γ' t)) (Icc (-τ) τ))
    (hz : ‖z‖ = R₁)
    (hhm_symm : ∀ u w : EuclideanSpace ℝ (Fin 3), h_m u w = h_m w u)
    (hasymp : ∀ x ∈ outerShell3D r₀ R₁,
      ‖h x - (R₁ - ‖x‖) ^ m • h_m‖ ≤
        C_rem * ((R₁ - ‖x‖) ^ (m + 1) + (R₁ - ‖x‖) ^ m * ‖x - z‖))
    (hgraz_nn : ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R₁ - r₀ →
      ∃ (τ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
        IsNonRadialGrazingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ τ ∧
        γ 0 = ((R₁ - δ) / R₁) • z ∧
        γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
        0 ≤ ∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) :
    ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 → 0 ≤ h_m v v := by
  have hR₁ : 0 < R₁ := hr₀.trans hr₀R₁
  have hd₀_pos : 0 < R₁ - r₀ := sub_pos.2 hr₀R₁
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R₁) / C_g
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R₁) / c₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hCg
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  set c_sig : ℝ := (1 / C_g) * √(2 * R₁ / K_hi) * (1 / 4 : ℝ) ^ m
  have hcsig_pos : 0 < c_sig := by positivity
  set C_err : ℝ := 2 * √(2 * R₁ / κ) *
    ((1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) +
      (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)))
  have hCerr_nn : 0 ≤ C_err := by positivity
  intro v hv hvz
  by_contra hlt
  push Not at hlt
  have hpos : 0 < -h_m v v := by linarith
  set δ : ℝ := min (R₁ - r₀) ((c_sig * (-h_m v v) / (2 * (C_err + 1))) ^ 2)
  have hδ_pos : 0 < δ :=
    lt_min hd₀_pos (sq_pos_of_pos (div_pos (mul_pos hcsig_pos hpos) (by linarith)))
  have hδ_le : δ ≤ R₁ - r₀ := min_le_left _ _
  have hr_pos : 0 < R₁ - δ := by linarith
  obtain ⟨τ, γ, γ', γ'', hgeo, hγ0, hγ'0, hxray_nn⟩ := hgraz_nn v δ hv hvz hδ_pos hδ_le
  have hγ0_mem : γ 0 ∈ outerShell3D r₀ R₁ :=
    hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hgv_pos : 0 < g₀ (γ 0) v v := by
    have h1 := hg₀_lo (γ 0) hγ0_mem v; rw [hv, one_pow, mul_one] at h1; linarith
  have hgv_le : g₀ (γ 0) v v ≤ C_g := by
    have h1 := hg₀_hi (γ 0) hγ0_mem v; rwa [hv, one_pow, mul_one] at h1
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
    rw [Real.sq_sqrt hgv_pos.le]
  obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hCg hMDg_nn hconv hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi
      hDg₀_bd hgeo hunit
  have hγ0_norm : ‖γ 0‖ = R₁ - δ := by
    rw [hγ0, norm_smul, hz, Real.norm_of_nonneg (div_nonneg hr_pos.le hR₁.le)]
    field_simp [hR₁.ne']
  have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
    (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hτ_hi : τ ≤ √(2 * R₁ / κ) * √δ := by
    refine hdur.2.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hrr : R₁ ^ 2 - (R₁ - δ) ^ 2 = (2 * R₁ - δ) * δ := by ring
    rw [hrr, show (2 * R₁ - δ) * δ / κ = (2 * R₁ - δ) / κ * δ by ring]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hκ_pos.le) hδ_pos.le
  have hpow_int := grazing_depth_power_integral_bounds_1D (r := R₁ - δ) (R := R₁) m hgeo.hτ
    hr_pos (by linarith) hκ_pos hKhi_pos hφ_d hφ'_d (by rw [hγ0_norm]) hgeo.tan_zero
    (by rw [hgeo.bdry_pos])
    (fun t ht => by
      have := pow_le_pow_left₀ (norm_nonneg _) (hgeo.in_shell t ht).2 2; linarith)
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hρ_eq : ∀ t : ℝ, √(2 * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2)) = ‖γ t‖ := fun t => by
    rw [show (2 : ℝ) * ((1 / 2 : ℝ) * ‖γ t‖ ^ 2) = ‖γ t‖ ^ 2 by ring,
      Real.sqrt_sq (norm_nonneg _)]
  have hpow_lb : √(2 * R₁ / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ ≤
      ∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m := by
    have h1 := hpow_int.1
    simp only [hρ_eq, sub_sub_cancel] at h1
    exact h1
  have hsig_lb : c_sig * (-h_m v v) * δ ^ m * √δ ≤
      -(∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) := by
    rw [intervalIntegral.integral_mul_const, ← mul_neg]
    have hhm0 : -h_m (γ' 0) (γ' 0) = (-h_m v v) / g₀ (γ 0) v v := by
      rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
      field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
      rw [Real.sq_sqrt hgv_pos.le]; ring
    have hhm0_lb : (1 / C_g) * (-h_m v v) ≤ -h_m (γ' 0) (γ' 0) := by
      rw [hhm0, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_left hpos.le hgv_pos hgv_le
    have hint_nn : 0 ≤ ∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m := le_trans (by positivity) hpow_lb
    calc c_sig * (-h_m v v) * δ ^ m * √δ
        = (√(2 * R₁ / K_hi) * (1 / 4 : ℝ) ^ m * δ ^ m * √δ) * ((1 / C_g) * (-h_m v v)) := by
          dsimp only [c_sig]; ring
      _ ≤ (∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m) * (-h_m (γ' 0) (γ' 0)) :=
          mul_le_mul hpow_lb hhm0_lb (by positivity) hint_nn
  have hγ0_z : ‖γ 0 - z‖ = δ := by
    have hsub : γ 0 - z = (-(δ / R₁)) • z := by
      rw [hγ0]
      calc ((R₁ - δ) / R₁) • z - z = ((R₁ - δ) / R₁) • z - (1 : ℝ) • z := by rw [one_smul]
        _ = ((R₁ - δ) / R₁ - 1) • z := (sub_smul _ _ _).symm
        _ = (-(δ / R₁)) • z := by congr 1; field_simp [hR₁.ne']; ring
    rw [hsub, norm_smul, hz, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hδ_pos hR₁)]
    field_simp [hR₁.ne']
  have hδ_le_rt : δ ≤ √(R₁ - r₀) * √δ := by
    have h1 : √δ ≤ √(R₁ - r₀) := Real.sqrt_le_sqrt hδ_le
    have h2 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg δ)
    rwa [Real.mul_self_sqrt hδ_pos.le] at h2
  have hpt_diff : ∀ t ∈ Icc (-τ) τ,
      |h (γ t) (γ' t) (γ' t) - (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)| ≤
        ((1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) +
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))) *
          δ ^ m * √δ := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc (-τ) τ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    have henc := grazing_parabola_enclosure_1D hgeo.hτ hφ_d hφ'_d (by rw [hγ0_norm])
      hgeo.tan_zero (fun s hs => (hφ''_bd s hs).1) (fun s hs => (hφ''_bd s hs).2) t ht
    have hγ_ge_r : R₁ - δ ≤ ‖γ t‖ := by
      have hsq : (R₁ - δ) ^ 2 ≤ ‖γ t‖ ^ 2 := by
        linarith [henc.1, mul_nonneg hκ_pos.le (sq_nonneg t)]
      rw [← Real.sqrt_sq hr_pos.le, ← Real.sqrt_sq (norm_nonneg (γ t))]
      exact Real.sqrt_le_sqrt hsq
    have hdep_nn : 0 ≤ R₁ - ‖γ t‖ := by linarith [(hgeo.in_shell t ht).2]
    have hdep_le : R₁ - ‖γ t‖ ≤ δ := by linarith
    have hdep_m : (R₁ - ‖γ t‖) ^ m ≤ δ ^ m := pow_le_pow_left₀ hdep_nn hdep_le m
    have ht_le : |t| ≤ τ := abs_le.2 ht
    have hγ_dist : ‖γ t - z‖ ≤ (√(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * √δ := by
      have h1 : ‖γ t - z‖ ≤ δ + (1 / √c₀) * τ := by
        calc ‖γ t - z‖ = ‖(γ t - γ 0) + (γ 0 - z)‖ := by congr 1; abel
          _ ≤ ‖γ t - γ 0‖ + ‖γ 0 - z‖ := norm_add_le _ _
          _ ≤ (1 / √c₀) * |t| + δ := add_le_add (hdrift t ht).1 (le_of_eq hγ0_z)
          _ ≤ (1 / √c₀) * τ + δ := by
              have := mul_le_mul_of_nonneg_left ht_le (by positivity : 0 ≤ 1 / √c₀); linarith
          _ = δ + (1 / √c₀) * τ := add_comm _ _
      have h2 := mul_le_mul_of_nonneg_left hτ_hi (by positivity : 0 ≤ 1 / √c₀)
      linarith
    have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by
      calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * |t| := (hdrift t ht).2
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * τ := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * (√(2 * R₁ / κ) * √δ) :=
            mul_le_mul_of_nonneg_left hτ_hi (by positivity)
        _ = (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by ring
    have hdec : h (γ t) (γ' t) (γ' t) - (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0) =
        (h (γ t) - (R₁ - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t) +
        (R₁ - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0) := by
      simp only [sub_apply, smul_apply, smul_eq_mul, map_sub, map_add]
      rw [hhm_symm (γ' t) (γ' 0)]; ring
    rw [hdec]
    have hT1 : |(h (γ t) - (R₁ - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)| ≤
        (1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * δ ^ m * √δ := by
      have h1 := ContinuousLinearMap.le_opNorm₂
        (h (γ t) - (R₁ - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)
      rw [Real.norm_eq_abs] at h1
      have hv2 : ‖γ' t‖ * ‖γ' t‖ ≤ 1 / c₀ := by
        have := mul_le_mul (hvel t ht).2 (hvel t ht).2 (norm_nonneg _) (by positivity)
        rwa [div_mul_div_comm, one_mul, Real.mul_self_sqrt hc₀.le] at this
      have hrem := hasymp (γ t) (hgeo.in_shell t ht)
      have hbracket : (R₁ - ‖γ t‖) ^ (m + 1) + (R₁ - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
          (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * δ ^ m * √δ := by
        have ha : (R₁ - ‖γ t‖) ^ (m + 1) ≤ δ ^ m * (√(R₁ - r₀) * √δ) := by
          rw [pow_succ]
          exact mul_le_mul hdep_m (hdep_le.trans hδ_le_rt) hdep_nn (by positivity)
        have hb : (R₁ - ‖γ t‖) ^ m * ‖γ t - z‖ ≤
            δ ^ m * ((√(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * √δ) :=
          mul_le_mul hdep_m hγ_dist (norm_nonneg _) (by positivity)
        linarith
      calc |(h (γ t) - (R₁ - ‖γ t‖) ^ m • h_m) (γ' t) (γ' t)|
          ≤ ‖h (γ t) - (R₁ - ‖γ t‖) ^ m • h_m‖ * (‖γ' t‖ * ‖γ' t‖) := by linarith
        _ ≤ (C_rem * ((2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * δ ^ m * √δ)) * (1 / c₀) :=
            mul_le_mul (hrem.trans (mul_le_mul_of_nonneg_left hbracket hCrem_nn)) hv2
              (by positivity) (by positivity)
        _ = (1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) * δ ^ m * √δ := by ring
    have hT2 : |(R₁ - ‖γ t‖) ^ m * h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)) * δ ^ m * √δ := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hdep_nn m)]
      have h1 := ContinuousLinearMap.le_opNorm₂ h_m (γ' t - γ' 0) (γ' t + γ' 0)
      rw [Real.norm_eq_abs] at h1
      have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
        calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
          _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
          _ = 2 / √c₀ := by ring
      have h2 : |h_m (γ' t - γ' 0) (γ' t + γ' 0)| ≤
          (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)) * √δ := by
        calc |h_m (γ' t - γ' 0) (γ' t + γ' 0)|
            ≤ ‖h_m‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ := h1
          _ ≤ ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ) * (2 / √c₀) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvel_diff (norm_nonneg h_m)) hsum
                (norm_nonneg _) (by positivity)
          _ = (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)) * √δ := by ring
      have h3 := mul_le_mul hdep_m h2 (abs_nonneg _) (by positivity)
      linarith [show δ ^ m * ((2 / √c₀) * ‖h_m‖ *
          ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)) * √δ) =
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ)) * δ ^ m * √δ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hγ_c : ContinuousOn γ (Icc (-τ) τ) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hhγ_c : ContinuousOn (fun t => h (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) := hh_c τ γ γ' γ'' hgeo
  have hlead_c : ContinuousOn (fun t => (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) (Icc (-τ) τ) :=
    ((continuousOn_const.sub hγ_c.norm).pow m).mul continuousOn_const
  have herr_int : -(∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) ≤
      C_err * δ ^ m * δ := by
    have hsplit : (∫ t in (-τ)..τ, h (γ t) (γ' t) (γ' t)) -
        (∫ t in (-τ)..τ, (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) =
        ∫ t in (-τ)..τ, (h (γ t) (γ' t) (γ' t) - (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)) :=
      (intervalIntegral.integral_sub
        (hhγ_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (hlead_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))).symm
    have habs_int : |∫ t in (-τ)..τ,
        (h (γ t) (γ' t) (γ' t) - (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0))| ≤ C_err * δ ^ m * δ := by
      refine (intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (by linarith [hgeo.hτ])).trans ?_
      set M_pt : ℝ := ((1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) +
        (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))) * δ ^ m * √δ
      have hdiff_abs_c : ContinuousOn
          (fun t => |h (γ t) (γ' t) (γ' t) - (R₁ - ‖γ t‖) ^ m * h_m (γ' 0) (γ' 0)|)
          (Icc (-τ) τ) := (hhγ_c.sub hlead_c).abs
      have hm := intervalIntegral.integral_mono_on (by linarith [hgeo.hτ])
        (hdiff_abs_c.intervalIntegrable_of_Icc (μ := volume) (by linarith [hgeo.hτ]))
        (intervalIntegrable_const (μ := volume) (c := M_pt)) hpt_diff
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      have h2τ_le : τ - -τ ≤ 2 * √(2 * R₁ / κ) * √δ := by linarith
      have hprod := mul_le_mul_of_nonneg_right h2τ_le (by positivity : 0 ≤ M_pt)
      have hrew : 2 * √(2 * R₁ / κ) * √δ * M_pt = C_err * δ ^ m * δ := by
        dsimp only [C_err, M_pt]
        have hsq : √δ * √δ = δ := Real.mul_self_sqrt hδ_pos.le
        calc 2 * √(2 * R₁ / κ) * √δ * (((1 / c₀) * C_rem *
              (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))) * δ ^ m * √δ)
            = 2 * √(2 * R₁ / κ) *
              ((1 / c₀) * C_rem * (2 * √(R₁ - r₀) + (1 / √c₀) * √(2 * R₁ / κ)) +
              (2 / √c₀) * ‖h_m‖ * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))) * δ ^ m *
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

/-- **Single-Layer Collar-Ablated Nonlinear Analytic Propagation Across an Interior Interface:**
if `g₁ = g₀` on the outer collar `outerShell3D R₁ R` (`r₀ ≤ r₁ < R₁ ≤ R`), and on the next
sub-layer `outerShell3D r₁ R₁` the difference `g₁ - g₀` is radially real-analytic from `S²_{R₁}`
(allowing arbitrary non-analytic discontinuities in radial derivatives across `S²_{R₁}`!), then
equal outer-boundary distances `riemBdryDist g₁ R = riemBdryDist g₀ R` on `S²_R` force
**`∀ x ∈ outerShell3D r₁ R, g₁ x = g₀ x`**! -/
theorem collar_ablated_interior_layer_analytic_step_3D
    {r₀ r₁ R₁ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {J : EuclideanSpace ℝ (Fin 3) → ℕ →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₁R₁ : r₁ < R₁) (hR₁R : R₁ ≤ R)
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
    (hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x)
    (hJ_symm : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J z m u w = J z m w u)
    (hJ_rad : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J z m z w = 0)
    (htaylor : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D r₁ R₁,
        ‖(g₁ x - g₀ x) - ∑ k ∈ Finset.range N, (R₁ - ‖x‖) ^ k • J z k‖ ≤
          C_N * ((R₁ - ‖x‖) ^ N + (R₁ - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hseries : ∀ x ∈ outerShell3D r₁ R₁,
      g₁ x - g₀ x = ∑' m : ℕ, (R₁ - ‖x‖) ^ m • J ((R₁ / ‖x‖) • x) m)
    (hcross₀ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R₁ - r₁ →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₁ R₁ R τ₁ τ₂ ∧
          γ 0 = ((R₁ - δ) / R₁) • z ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (hcross₁ : ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁,
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ R₁ - r₁ →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₁ Dg₁ γ γ' γ'' r₁ R₁ R τ₁ τ₂ ∧
          γ 0 = ((R₁ - δ) / R₁) • z ∧
          γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
          riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₀ R x y) :
    ∀ x ∈ outerShell3D r₁ R, g₁ x = g₀ x := by
  have hr₁ : 0 < r₁ := hr₀.trans_le hr₀₁
  have hR₁ : 0 < R₁ := hr₁.trans hr₁R₁
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := Metric.closedBall_subset_closedBall hR₁R
  have hsh_sub : outerShell3D r₁ R₁ ⊆ outerShell3D r₀ R := fun x hx =>
    ⟨hr₀₁.trans hx.1, hx.2.trans hR₁R⟩
  have hsh_subR : outerShell3D r₁ R ⊆ outerShell3D r₀ R := fun x hx => ⟨hr₀₁.trans hx.1, hx.2⟩
  have hsh_ball : outerShell3D r₁ R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  have hconv₀' : (3 / (2 * c₀)) * M_Dg₀ * R₁ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR₁R (by positivity)) hconv₀
  have hconv₁' : (3 / (2 * c₁)) * M_Dg₁ * R₁ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR₁R (by positivity)) hconv₁
  intro x hx
  by_cases hge : R₁ ≤ ‖x‖
  · exact hcollar_eq x ⟨hge, hx.2⟩
  · push Not at hge
    have hx_sub : x ∈ outerShell3D r₁ R₁ := ⟨hx.1, hge.le⟩
    have hx_pos : 0 < ‖x‖ := hr₁.trans_le hx.1
    set z : EuclideanSpace ℝ (Fin 3) := (R₁ / ‖x‖) • x
    have hz_norm : ‖z‖ = R₁ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR₁.le hx_pos.le)]
      field_simp [hx_pos.ne']
    have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz_norm; linarith
    have hz_mem : z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R₁ := by
      simpa [Metric.mem_sphere, dist_zero_right] using hz_norm
    have hJ0 : ∀ m : ℕ, J z m = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        obtain ⟨C_rem, hCrem_nn, hrem⟩ := htaylor z hz_mem (m + 1)
        have hasymp_fwd : ∀ y ∈ outerShell3D r₁ R₁,
            ‖(g₁ y - g₀ y) - (R₁ - ‖y‖) ^ m • J z m‖ ≤
              C_rem * ((R₁ - ‖y‖) ^ (m + 1) + (R₁ - ‖y‖) ^ m * ‖y - z‖) := by
          intro y hy
          have hsum_eq : ∑ k ∈ Finset.range (m + 1), (R₁ - ‖y‖) ^ k • J z k =
              (R₁ - ‖y‖) ^ m • J z m := by
            rw [Finset.sum_range_succ]
            have hprev : ∑ k ∈ Finset.range m, (R₁ - ‖y‖) ^ k • J z k = 0 :=
              Finset.sum_eq_zero fun k hk => by
                rw [ih k (Finset.mem_range.1 hk)]; ext u w; simp
            rw [hprev]; ext u w; simp only [add_apply, zero_apply]; exact zero_add _
          have h1 := hrem y hy
          rw [hsum_eq, Nat.add_sub_cancel] at h1
          exact h1
        have hasymp_rev : ∀ y ∈ outerShell3D r₁ R₁,
            ‖(g₀ y - g₁ y) - (R₁ - ‖y‖) ^ m • (-J z m)‖ ≤
              C_rem * ((R₁ - ‖y‖) ^ (m + 1) + (R₁ - ‖y‖) ^ m * ‖y - z‖) := by
          intro y hy
          have heq : (g₀ y - g₁ y) - (R₁ - ‖y‖) ^ m • (-J z m) =
              -((g₁ y - g₀ y) - (R₁ - ‖y‖) ^ m • J z m) := by
            ext u w; simp only [sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring
          rw [heq]
          have hdep : 0 ≤ R₁ - ‖y‖ := by linarith [hy.2]
          exact sym2_opNorm_neg_le' (by positivity) (hasymp_fwd y hy)
        have hnn_fwd : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 →
            0 ≤ J z m v v := by
          refine nonradial_xray_nonneg_order_m_jet_nonneg_3D (h := fun y => g₁ y - g₀ y) m
            hr₁ hr₁R₁ hc₀ hC₀ hMDg₀_nn hCrem_nn hconv₀'
            (fun y hy => hg₀_symm y (hball_sub hy)) (hg₀_c.mono hball_sub)
            (fun y hy a b => (hg₀_d y (hball_sub hy) a b).mono hball_sub)
            (fun y hy => hg₀_lo y (hsh_sub hy)) (fun y hy => hg₀_hi y (hsh_sub hy))
            (fun y hy => hDg₀_bd y (hsh_sub hy)) (fun τ γ γ' γ'' hgeo => ?_)
            hz_norm (hJ_symm z hz_mem m) hasymp_fwd (fun v δ hv hvz hδ hδ_le => ?_)
          · have hγ_c : ContinuousOn γ (Icc (-τ) τ) :=
              fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
            have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
              ((hg₁_c.comp hγ_c fun t ht => hball_sub (by
                simpa [Metric.mem_closedBall, dist_zero_right] using
                  (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
            have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
              ((hg₀_c.comp hγ_c fun t ht => hball_sub (by
                simpa [Metric.mem_closedBall, dist_zero_right] using
                  (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
            exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [sub_apply, Pi.sub_apply]
          · obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin⟩ :=
              hcross₀ z hz_mem v δ hv hvz hδ hδ_le
            have hγ0_mem : γ 0 ∈ outerShell3D r₁ R₁ :=
              hcr.inner_shell 0 ⟨by linarith [hcr.hτ₁], hcr.hτ₁.le⟩
            have hgv_pos : 0 < g₀ (γ 0) v v := by
              have h1 := hg₀_lo (γ 0) (hsh_sub hγ0_mem) v; rw [hv, one_pow, mul_one] at h1; linarith
            have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
              rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
              field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
              rw [Real.sq_sqrt hgv_pos.le]
            have hbm : γ (-τ₂) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
              simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_neg
            have hbp : γ τ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
              simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_pos
            have hdist : riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤
                riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) := by rw [heq_dist _ hbm _ hbp]
            exact ⟨τ₁, γ, γ', γ'', hcr.inner_grazing, hγ0, hγ'0,
              collar_ablated_interior_grazing_xray_nonneg_3D hg₀_symm hg₀_c hg₀_d
                (hg₁_c.mono hsh_ball)
                (fun y hy w => le_trans (mul_nonneg hc₁.le (sq_nonneg _))
                  (hg₁_lo y (hsh_subR hy) w))
                hcollar_eq hcr hunit hmin hdist⟩
        have hnn_rev : ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v z = 0 →
            0 ≤ (-J z m) v v := by
          refine nonradial_xray_nonneg_order_m_jet_nonneg_3D (h := fun y => g₀ y - g₁ y) m
            hr₁ hr₁R₁ hc₁ hC₁ hMDg₁_nn hCrem_nn hconv₁'
            (fun y hy => hg₁_symm y (hball_sub hy)) (hg₁_c.mono hball_sub)
            (fun y hy a b => (hg₁_d y (hball_sub hy) a b).mono hball_sub)
            (fun y hy => hg₁_lo y (hsh_sub hy)) (fun y hy => hg₁_hi y (hsh_sub hy))
            (fun y hy => hDg₁_bd y (hsh_sub hy)) (fun τ γ γ' γ'' hgeo => ?_)
            hz_norm (fun u w => by simp only [neg_apply, hJ_symm z hz_mem m u w])
            hasymp_rev (fun v δ hv hvz hδ hδ_le => ?_)
          · have hγ_c : ContinuousOn γ (Icc (-τ) τ) :=
              fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
            have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
              ((hg₀_c.comp hγ_c fun t ht => hball_sub (by
                simpa [Metric.mem_closedBall, dist_zero_right] using
                  (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
            have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ) τ) :=
              ((hg₁_c.comp hγ_c fun t ht => hball_sub (by
                simpa [Metric.mem_closedBall, dist_zero_right] using
                  (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
            exact (hg₀t.sub hg₁t).congr fun t _ => by simp only [sub_apply, Pi.sub_apply]
          · obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin⟩ :=
              hcross₁ z hz_mem v δ hv hvz hδ hδ_le
            have hγ0_mem : γ 0 ∈ outerShell3D r₁ R₁ :=
              hcr.inner_shell 0 ⟨by linarith [hcr.hτ₁], hcr.hτ₁.le⟩
            have hgv_pos : 0 < g₁ (γ 0) v v := by
              have h1 := hg₁_lo (γ 0) (hsh_sub hγ0_mem) v; rw [hv, one_pow, mul_one] at h1; linarith
            have hunit : g₁ (γ 0) (γ' 0) (γ' 0) = 1 := by
              rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
              field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
              rw [Real.sq_sqrt hgv_pos.le]
            have hbm : γ (-τ₂) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
              simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_neg
            have hbp : γ τ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
              simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_pos
            have hdist : riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) ≤
                riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) := by rw [heq_dist _ hbm _ hbp]
            exact ⟨τ₁, γ, γ', γ'', hcr.inner_grazing, hγ0, hγ'0,
              collar_ablated_interior_grazing_xray_nonneg_3D hg₁_symm hg₁_c hg₁_d
                (hg₀_c.mono hsh_ball)
                (fun y hy w => le_trans (mul_nonneg hc₀.le (sq_nonneg _))
                  (hg₀_lo y (hsh_subR hy) w))
                (fun y hy => (hcollar_eq y hy).symm) hcr hunit hmin hdist⟩
        have hnorm0 : ‖J z m‖ ≤ 0 := by
          refine radial_gauge_sym2_opNorm_le_tan hz_ne le_rfl (hJ_symm z hz_mem m)
            (hJ_rad z hz_mem m) fun v hv hvz => ?_
          have h1 := hnn_fwd v hv hvz
          have h2 := hnn_rev v hv hvz
          simp only [neg_apply] at h2
          have h0 : J z m v v = 0 := by linarith
          rw [h0, abs_zero]
        ext u w
        have h1 := ContinuousLinearMap.le_opNorm₂ (J z m) u w
        rw [Real.norm_eq_abs] at h1
        have h2 : |J z m u w| ≤ 0 := h1.trans (by
          calc ‖J z m‖ * ‖u‖ * ‖w‖ ≤ 0 * ‖u‖ * ‖w‖ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hnorm0 (norm_nonneg u)) (norm_nonneg w)
            _ = 0 := by ring)
        simpa using abs_nonpos_iff.1 h2
    have hdiff0 : g₁ x - g₀ x = 0 := by
      rw [hseries x hx_sub]
      have hzero : (fun m : ℕ => (R₁ - ‖x‖) ^ m • J z m) = fun _ => 0 :=
        funext fun m => by rw [hJ0 m]; ext u w; simp
      rw [hzero, tsum_zero]
    ext u w
    have h0 := congrArg (fun T => T u w) hdiff0
    simp only [sub_apply, zero_apply] at h0
    linarith

/-- **Multi-Layer Piecewise Radially Analytic Nonlinear Non-Radial 3D Outer-Shell Rigidity:**
given ANY finite concentric layer stack `R = ρ 0 > ρ 1 > ... > ρ k = r₀` (`k : ℕ`), if two general
non-radial strictly radial-foliation convex `C¹` SPD 3D metrics `(g₀, Dg₀)` and `(g₁, Dg₁)` are
piecewise radially real-analytic on each sub-layer `outerShell3D (ρ (j + 1)) (ρ j)` (with
**arbitrary non-analytic seams or radial-derivative jumps at EVERY interface `S²_{ρ j}`**, ZERO
smallness, ZERO radial symmetry, ZERO bandlimit, ZERO assumption on `‖x‖ < r₀`), agree on `S²_R`
(hypothesis `hbdry_eq`), and have equal outer-boundary distances, then
**`∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x`**.

Also assumed on each layer: radial gauge (`hJ_rad`) and radial real-analyticity (`htaylor`,
`hseries`) of `g₁ - g₀`, and minimizing collar-crossing geodesics of both metrics through every
tangent direction and depth (`hcross₀`, `hcross₁`). -/
theorem nonradial_nonlinear_multilayer_outer_shell_rigidity_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ} (k : ℕ) (ρ : ℕ → ℝ)
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (J : ℕ → EuclideanSpace ℝ (Fin 3) → ℕ →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hr₀ : 0 < r₀) (hρ0 : ρ 0 = R) (hρk : ρ k = r₀)
    (hρ_dec : ∀ j < k, ρ (j + 1) < ρ j)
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
    (hbdry_eq : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R, g₁ x = g₀ x)
    (hJ_symm : ∀ j < k, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (ρ j),
      ∀ m : ℕ, ∀ u w : EuclideanSpace ℝ (Fin 3), J j z m u w = J j z m w u)
    (hJ_rad : ∀ j < k, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (ρ j),
      ∀ m : ℕ, ∀ w : EuclideanSpace ℝ (Fin 3), J j z m z w = 0)
    (htaylor : ∀ j < k, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (ρ j),
      ∀ N : ℕ, ∃ C_N : ℝ, 0 ≤ C_N ∧ ∀ x ∈ outerShell3D (ρ (j + 1)) (ρ j),
        ‖(g₁ x - g₀ x) - ∑ i ∈ Finset.range N, (ρ j - ‖x‖) ^ i • J j z i‖ ≤
          C_N * ((ρ j - ‖x‖) ^ N + (ρ j - ‖x‖) ^ (N - 1) * ‖x - z‖))
    (hseries : ∀ j < k, ∀ x ∈ outerShell3D (ρ (j + 1)) (ρ j),
      g₁ x - g₀ x = ∑' m : ℕ, (ρ j - ‖x‖) ^ m • J j ((ρ j / ‖x‖) • x) m)
    (hcross₀ : ∀ j < k, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (ρ j),
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ ρ j - ρ (j + 1) →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' (ρ (j + 1)) (ρ j) R τ₁ τ₂ ∧
          γ 0 = ((ρ j - δ) / ρ j) • z ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (hcross₁ : ∀ j < k, ∀ z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (ρ j),
      ∀ (v : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
        ‖v‖ = 1 → inner ℝ v z = 0 → 0 < δ → δ ≤ ρ j - ρ (j + 1) →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₁ Dg₁ γ γ' γ'' (ρ (j + 1)) (ρ j) R τ₁ τ₂ ∧
          γ 0 = ((ρ j - δ) / ρ j) • z ∧
          γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
          riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₀ R x y) :
    ∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x := by
  have hmono : ∀ a b : ℕ, a ≤ b → b ≤ k → ρ b ≤ ρ a := by
    intro a b hab hbk
    induction b with
    | zero =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero hab
      rw [ha0]
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (hρ_dec b (Nat.lt_of_lt_of_le (Nat.lt_succ_self b) hbk)).le.trans
          (ih (Nat.lt_succ_iff.1 hlt) (Nat.le_of_succ_le hbk))
  have hstep : ∀ j ≤ k, ∀ x ∈ outerShell3D (ρ j) R, g₁ x = g₀ x := by
    intro j hj
    induction j with
    | zero =>
      intro x hx
      rw [hρ0] at hx
      have hnorm : ‖x‖ = R := le_antisymm hx.2 hx.1
      exact hbdry_eq x (by simpa [Metric.mem_sphere, dist_zero_right] using hnorm)
    | succ j ih =>
      have hj_lt : j < k := Nat.lt_of_succ_le hj
      have hcol : ∀ x ∈ outerShell3D (ρ j) R, g₁ x = g₀ x := ih (Nat.le_of_succ_le hj)
      have hr₀_le : r₀ ≤ ρ (j + 1) := by rw [← hρk]; exact hmono (j + 1) k hj le_rfl
      have hρj_le : ρ j ≤ R := by rw [← hρ0]; exact hmono 0 j (Nat.zero_le j) hj_lt.le
      exact collar_ablated_interior_layer_analytic_step_3D hr₀ hr₀_le (hρ_dec j hj_lt) hρj_le
        hc₀ hC₀ hMDg₀_nn hconv₀ hc₁ hC₁ hMDg₁_nn hconv₁ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd
        hg₁_symm hg₁_c hg₁_d hg₁_lo hg₁_hi hDg₁_bd hcol (hJ_symm j hj_lt) (hJ_rad j hj_lt)
        (htaylor j hj_lt) (hseries j hj_lt) (hcross₀ j hj_lt) (hcross₁ j hj_lt) heq_dist
  intro x hx
  exact hstep k le_rfl x (by rwa [hρk])

/-! ## Section 3: Truly Non-Analytic `C⁰` / `C^∞` Flat-Bump Nonlinear Layer-Stripping -/

private lemma continuous_nonpos_strict_neg_integral_neg {a b : ℝ} {f : ℝ → ℝ}
    (_hab : a < b) (hf_c : ContinuousOn f (Icc a b))
    (hf_np : ∀ t ∈ Icc a b, f t ≤ 0) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b) (hf_neg : f t₀ < 0) :
    (∫ t in a..b, f t) < 0 := by
  have hcont_at : ContinuousAt f t₀ := (hf_c t₀ ⟨ht₀.1.le, ht₀.2.le⟩).continuousAt
    (Icc_mem_nhds ht₀.1 ht₀.2)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.1 hcont_at (-f t₀ / 2) (by linarith)
  set δ : ℝ := min (η / 2) (min (t₀ - a) (b - t₀))
  have hδ_pos : 0 < δ := lt_min (half_pos hη_pos) (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2))
  have hδ_le_a : a ≤ t₀ - δ := by
    have h1 := (min_le_right (η / 2) (min (t₀ - a) (b - t₀))).trans (min_le_left (t₀ - a) (b - t₀))
    linarith
  have hδ_le_b : t₀ + δ ≤ b := by
    have h1 := (min_le_right (η / 2) (min (t₀ - a) (b - t₀))).trans (min_le_right (t₀ - a) (b - t₀))
    linarith
  have hδ_lt_η : δ < η := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hη_pos)
  have hmid : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), f t ≤ f t₀ / 2 := fun t ht => by
    have hdist : dist t t₀ < η := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2, hδ_lt_η]
    have h1 := hη hdist
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.1 h1).2]
  have hi1 : IntervalIntegrable f volume a (t₀ - δ) :=
    (hf_c.mono (Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc
      (μ := volume) hδ_le_a
  have hi2 : IntervalIntegrable f volume (t₀ - δ) (t₀ + δ) :=
    (hf_c.mono (Icc_subset_Icc hδ_le_a hδ_le_b)).intervalIntegrable_of_Icc (μ := volume)
      (by linarith)
  have hi3 : IntervalIntegrable f volume (t₀ + δ) b :=
    (hf_c.mono (Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc
      (μ := volume) hδ_le_b
  have hsplit : (∫ t in a..b, f t) =
      (∫ t in a..(t₀ - δ), f t) + (∫ t in (t₀ - δ)..(t₀ + δ), f t) + (∫ t in (t₀ + δ)..b, f t) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
  have h1_np : (∫ t in a..(t₀ - δ), f t) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on hδ_le_a hi1
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (fun t ht => hf_np t ⟨ht.1, by linarith [ht.2]⟩)
    simpa [intervalIntegral.integral_zero] using h
  have h3_np : (∫ t in (t₀ + δ)..b, f t) ≤ 0 := by
    have h := intervalIntegral.integral_mono_on hδ_le_b hi3
      (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
      (fun t ht => hf_np t ⟨by linarith [ht.1], ht.2⟩)
    simpa [intervalIntegral.integral_zero] using h
  have h2_le : (∫ t in (t₀ - δ)..(t₀ + δ), f t) ≤ (2 * δ) * (f t₀ / 2) := by
    have h := intervalIntegral.integral_mono_on (by linarith) hi2
      (intervalIntegrable_const (μ := volume) (c := f t₀ / 2)) hmid
    rw [intervalIntegral.integral_const, smul_eq_mul] at h
    linarith
  have hneg_prod : (2 * δ) * (f t₀ / 2) < 0 := by nlinarith
  linarith

/-- **One-Sided Non-Analytic Flat-Bump Obstruction:**
for ANY non-radial strictly radial-foliation convex `C¹` SPD 3D metric `(g₀, Dg₀)` and ANY
continuous PSD metric `g₁` whose difference `g₁ x - g₀ x = φ ‖x‖ • A ((1 / ‖x‖) • x)` has a
**non-analytic continuous nonnegative radial profile `φ`** (`0 ≤ φ r`, e.g. `exp(-1/(R₁ - r)²)`)
and ANY continuous angular 2-tensor `A` on `S²_1` (NO analyticity, NO smallness, NO radial gauge
needed for the tangential obstruction!), if `φ` is not identically zero on `Icc r₀ R`, then
`riemBdryDist g₀ R ≤ riemBdryDist g₁ R` on collar-crossing grazing geodesics at the support front
`R₁ = sSup {r ∈ Icc r₀ R | 0 < φ r}` forces **`0 ≤ A ω v v` for ALL `ω ∈ S²_1`, `v ⊥ ω`**! -/
theorem nonradial_nonlinear_nonanalytic_bump_one_sided_3D {r₀ R c₀ C₀ M_Dg₀ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {φ : ℝ → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (hr₀ : 0 < r₀) (_hr₀R : r₀ < R)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hMDg₀_nn : 0 ≤ M_Dg₀)
    (hconv₀ : (3 / (2 * c₀)) * M_Dg₀ * R < 1)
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
    (hg₁_c : ContinuousOn g₁ (outerShell3D r₀ R))
    (hg₁_psd : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w)
    (_hφ_c : ContinuousOn φ (Icc r₀ R))
    (hφ_nn : ∀ r ∈ Icc r₀ R, 0 ≤ φ r)
    (hA_c : ContinuousOn A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA_symm : ∀ ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3), A ω u w = A ω w u)
    (hfac : ∀ x ∈ outerShell3D r₀ R, g₁ x - g₀ x = φ ‖x‖ • A ((1 / ‖x‖) • x))
    (hR₁_supp : ∃ R₁ : ℝ, r₀ < R₁ ∧ R₁ ≤ R ∧
      (∀ r ∈ Icc R₁ R, φ r = 0) ∧
      (∀ δ > 0, ∃ r ∈ Ioo (max r₀ (R₁ - δ)) R₁, 0 < φ r))
    (hcross : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      ∀ (ω v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 → r₀ ≤ r → r < R₁ →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂ ∧
          γ 0 = r • ω ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂ ∧
          riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂)) :
    ∀ ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ v : EuclideanSpace ℝ (Fin 3), ‖v‖ = 1 → inner ℝ v ω = 0 → 0 ≤ A ω v v := by
  obtain ⟨R₁, hr₀R₁, hR₁R, hφ_zero, hφ_front⟩ := hR₁_supp
  have hR₁ : 0 < R₁ := hr₀.trans hr₀R₁
  have hball_sub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R₁ ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R := Metric.closedBall_subset_closedBall hR₁R
  have hsh_sub : outerShell3D r₀ R₁ ⊆ outerShell3D r₀ R := fun x hx => ⟨hx.1, hx.2.trans hR₁R⟩
  have hconv₀' : (3 / (2 * c₀)) * M_Dg₀ * R₁ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hR₁R (by positivity)) hconv₀
  have hcollar_eq : ∀ x ∈ outerShell3D R₁ R, g₁ x = g₀ x := by
    intro x hx
    have hx_sh : x ∈ outerShell3D r₀ R := ⟨hr₀R₁.le.trans hx.1, hx.2⟩
    have hdiff := hfac x hx_sh
    rw [hφ_zero ‖x‖ hx] at hdiff
    ext u w
    have h0 := congrArg (fun T => T u w) hdiff
    simp only [sub_apply, smul_apply, smul_eq_mul, zero_mul] at h0
    linarith
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg₀ * R₁) / C₀
  have hκ_pos : 0 < κ := div_pos (by linarith) hC₀
  intro ω hω v hv hvω
  have hω_norm : ‖ω‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hω
  by_contra hlt
  push Not at hlt
  set η : ℝ := -A ω v v
  have hη_pos : 0 < η := by linarith
  -- Continuity of `A` at `ω` gives a spherical neighborhood where `A ω' v v ≤ -η / 2`.
  have hA_cont_v : ContinuousWithinAt (fun p => A p v v)
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ω :=
    (((hA_c ω hω).clm_apply continuousWithinAt_const).clm_apply continuousWithinAt_const)
  obtain ⟨ρ_A, hρA_pos, hρA⟩ := Metric.continuousWithinAt_iff.1 hA_cont_v (η / 4) (by linarith)
  -- Choose `δ > 0` small enough that along any grazing geodesic turning at `r ∈ (R₁ - δ, R₁)`,
  -- `γ t / ‖γ t‖` stays within `ρ_A` of `ω` and velocity drift keeps `A (γ t/‖γ t‖) (γ' t, γ' t)`
  -- strictly negative on ALL of `Icc (-τ₁) τ₁`!
  set M_A : ℝ := ‖A ω‖ + η / 4 + 1
  have hMA_pos : 0 < M_A := by positivity
  set L_ω : ℝ := (2 / r₀) * ((1 / √c₀) * √(2 * R₁ / κ))
  set L_v : ℝ := (2 / √c₀) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ))
  have hLω_pos : 0 < L_ω := by positivity
  have hLv_nn : 0 ≤ L_v := by positivity
  set s₁ : ℝ := ρ_A / (2 * L_ω)
  set s₂ : ℝ := (η / (4 * C₀)) / (2 * (‖A ω‖ + 1) * (L_v + 1))
  have hs₁_pos : 0 < s₁ := div_pos hρA_pos (by positivity)
  have hs₂_pos : 0 < s₂ := div_pos (by positivity) (by positivity)
  -- Also ensure `‖A (γ t / ‖γ t‖) - A ω‖ ≤ 1` via continuity of `A` itself!
  obtain ⟨ρ_op, hρop_pos, hρop⟩ := (Metric.continuousWithinAt_iff
    (α := EuclideanSpace ℝ (Fin 3))
    (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
    (hA_c ω hω) 1 one_pos
  set s₃ : ℝ := ρ_op / (2 * L_ω)
  have hs₃_pos : 0 < s₃ := div_pos hρop_pos (by positivity)
  set δ : ℝ := min (R₁ - r₀) (min (s₁ ^ 2) (min (s₂ ^ 2) (s₃ ^ 2)))
  have hδ_pos : 0 < δ := lt_min (sub_pos.2 hr₀R₁)
    (lt_min (sq_pos_of_pos hs₁_pos) (lt_min (sq_pos_of_pos hs₂_pos) (sq_pos_of_pos hs₃_pos)))
  obtain ⟨r, hr_mem, hφr_pos⟩ := hφ_front δ hδ_pos
  have hr_ge : r₀ ≤ r := (le_max_left r₀ (R₁ - δ)).trans hr_mem.1.le
  have hr_lt : r < R₁ := hr_mem.2
  have hR₁_sub_r : R₁ - r < δ := by
    have h1 : R₁ - δ < r := (le_max_right r₀ (R₁ - δ)).trans_lt hr_mem.1
    linarith
  have hr_pos : 0 < r := hr₀.trans_le hr_ge
  obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin, hdist⟩ :=
    hcross R₁ hr₀R₁ hR₁R ω v r hω_norm hv hvω hr_ge hr_lt
  have hgeo := hcr.inner_grazing
  have hγ0_mem : γ 0 ∈ outerShell3D r₀ R₁ := hgeo.in_shell 0 ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
  have hgv_pos : 0 < g₀ (γ 0) v v := by
    have h1 := hg₀_lo (γ 0) (hsh_sub hγ0_mem) v; rw [hv, one_pow, mul_one] at h1; linarith
  have hgv_le : g₀ (γ 0) v v ≤ C₀ := by
    have h1 := hg₀_hi (γ 0) (hsh_sub hγ0_mem) v; rwa [hv, one_pow, mul_one] at h1
  have hunit : g₀ (γ 0) (γ' 0) (γ' 0) = 1 := by
    rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
    field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
    rw [Real.sq_sqrt hgv_pos.le]
  have hxray_nn : 0 ≤ ∫ t in (-τ₁)..τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) :=
    collar_ablated_interior_grazing_xray_nonneg_3D hg₀_symm hg₀_c hg₀_d hg₁_c hg₁_psd
      hcollar_eq hcr hunit hmin hdist
  obtain ⟨hφ_d, hφ'_d, hvel, -, hφ''_bd, hdrift⟩ :=
    nonradial_grazing_geodesic_bounds_3D hc₀ hC₀ hMDg₀_nn hconv₀'
      (fun y hy => hg₀_symm y (hball_sub hy)) (hg₀_c.mono hball_sub)
      (fun y hy a b => (hg₀_d y (hball_sub hy) a b).mono hball_sub)
      (fun y hy => hg₀_lo y (hsh_sub hy)) (fun y hy => hg₀_hi y (hsh_sub hy))
      (fun y hy => hDg₀_bd y (hsh_sub hy)) hgeo hunit
  have hγ0_norm : ‖γ 0‖ = r := by
    rw [hγ0, norm_smul, hω_norm, Real.norm_of_nonneg hr_pos.le, mul_one]
  set K_hi : ℝ := (1 + (3 / (2 * c₀)) * M_Dg₀ * R₁) / c₀
  have hKhi_pos : 0 < K_hi := div_pos (by positivity) hc₀
  have hdur := grazing_duration_bounds_1D hgeo.hτ hκ_pos hKhi_pos hφ_d hφ'_d
    (by rw [hγ0_norm]) hgeo.tan_zero (by rw [hgeo.bdry_pos])
    (fun t ht => (hφ''_bd t ht).1) (fun t ht => (hφ''_bd t ht).2)
  have hτ₁_hi : τ₁ ≤ √(2 * R₁ / κ) * √δ := by
    refine hdur.2.trans ?_
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hrr : R₁ ^ 2 - r ^ 2 = (R₁ + r) * (R₁ - r) := by ring
    rw [hrr, show (R₁ + r) * (R₁ - r) / κ = (R₁ + r) / κ * (R₁ - r) by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (by linarith) hκ_pos.le) hR₁_sub_r.le
      (by linarith) (by positivity)
  have hrt_s1 : √δ ≤ s₁ := by
    calc √δ ≤ √(s₁ ^ 2) := Real.sqrt_le_sqrt ((min_le_right _ _).trans (min_le_left _ _))
      _ = s₁ := Real.sqrt_sq hs₁_pos.le
  have hrt_s2 : √δ ≤ s₂ := by
    calc √δ ≤ √(s₂ ^ 2) := Real.sqrt_le_sqrt
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      _ = s₂ := Real.sqrt_sq hs₂_pos.le
  have hrt_s3 : √δ ≤ s₃ := by
    calc √δ ≤ √(s₃ ^ 2) := Real.sqrt_le_sqrt
          ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      _ = s₃ := Real.sqrt_sq hs₃_pos.le
  -- Show `(g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) ≤ 0` on ALL of `Icc (-τ₁) τ₁` and `< 0` at `t = 0`!
  have hA_neg_all : ∀ t ∈ Icc (-τ₁) τ₁,
      A ((1 / ‖γ t‖) • γ t) (γ' t) (γ' t) ≤ -(η / (4 * C₀)) := by
    intro t ht
    have h0_mem : (0 : ℝ) ∈ Icc (-τ₁) τ₁ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    have hγt_pos : 0 < ‖γ t‖ := hr₀.trans_le (hgeo.in_shell t ht).1
    set ω_t : EuclideanSpace ℝ (Fin 3) := (1 / ‖γ t‖) • γ t
    have hωt_sph : ω_t ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, ω_t, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.2 hγt_pos.le)]
      field_simp [hγt_pos.ne']
    have hγ0_dir : (1 / ‖γ 0‖) • γ 0 = ω := by
      rw [hγ0_norm, hγ0, smul_smul]; field_simp [hr_pos.ne']; rw [one_smul]
    have hω_dist : ‖ω_t - ω‖ ≤ L_ω * √δ := by
      rw [← hγ0_dir]
      have hdecomp : ω_t - (1 / ‖γ 0‖) • γ 0 =
          (1 / ‖γ t‖) • (γ t - γ 0) + ((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by
        dsimp only [ω_t]
        have hcoeff : -(1 / ‖γ t‖) + (‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖) = -(1 / ‖γ 0‖) := by
          field_simp [hγt_pos.ne', (by linarith : ‖γ 0‖ ≠ 0)]; ring
        calc (1 / ‖γ t‖) • γ t - (1 / ‖γ 0‖) • γ 0
            = (1 / ‖γ t‖) • γ t + (-(1 / ‖γ 0‖)) • γ 0 := by rw [sub_eq_add_neg, neg_smul]
          _ = (1 / ‖γ t‖) • γ t +
                (-(1 / ‖γ t‖) + (‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by rw [hcoeff]
          _ = (1 / ‖γ t‖) • (γ t - γ 0) + ((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0 := by
              rw [add_smul, neg_smul, ← add_assoc, ← sub_eq_add_neg, ← smul_sub]
      rw [hdecomp]
      have h1 : ‖(1 / ‖γ t‖) • (γ t - γ 0)‖ ≤ (1 / r₀) * ‖γ t - γ 0‖ := by
        rw [norm_smul, Real.norm_of_nonneg (one_div_nonneg.2 hγt_pos.le)]
        exact mul_le_mul_of_nonneg_right
          (one_div_le_one_div_of_le hr₀ (hgeo.in_shell t ht).1) (norm_nonneg _)
      have h2 : ‖((‖γ 0‖ - ‖γ t‖) / (‖γ t‖ * ‖γ 0‖)) • γ 0‖ ≤ (1 / r₀) * ‖γ t - γ 0‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hγt_pos (by linarith : 0 < ‖γ 0‖))]
        have hrew : |‖γ 0‖ - ‖γ t‖| / (‖γ t‖ * ‖γ 0‖) * ‖γ 0‖ = |‖γ 0‖ - ‖γ t‖| / ‖γ t‖ := by
          field_simp [hγt_pos.ne', (by linarith : ‖γ 0‖ ≠ 0)]
        rw [hrew, div_eq_mul_inv, mul_comm, ← one_div]
        have htri : |‖γ 0‖ - ‖γ t‖| ≤ ‖γ t - γ 0‖ := by
          rw [abs_sub_comm]; exact abs_norm_sub_norm_le (γ t) (γ 0)
        exact mul_le_mul (one_div_le_one_div_of_le hr₀ (hgeo.in_shell t ht).1) htri
          (abs_nonneg _) (by positivity)
      have hγ_d : ‖γ t - γ 0‖ ≤ (1 / √c₀) * √(2 * R₁ / κ) * √δ := by
        have ht_le : |t| ≤ τ₁ := abs_le.2 ht
        calc ‖γ t - γ 0‖ ≤ (1 / √c₀) * |t| := (hdrift t ht).1
          _ ≤ (1 / √c₀) * τ₁ := mul_le_mul_of_nonneg_left ht_le (by positivity)
          _ ≤ (1 / √c₀) * (√(2 * R₁ / κ) * √δ) := mul_le_mul_of_nonneg_left hτ₁_hi (by positivity)
          _ = (1 / √c₀) * √(2 * R₁ / κ) * √δ := by ring
      have htot := (norm_add_le _ _).trans (add_le_add h1 h2)
      have hmul := mul_le_mul_of_nonneg_left hγ_d (by positivity : 0 ≤ 2 / r₀)
      have hsum_r₀ : (1 / r₀) * ‖γ t - γ 0‖ + (1 / r₀) * ‖γ t - γ 0‖ =
          (2 / r₀) * ‖γ t - γ 0‖ := by ring
      have hL_eq : (2 / r₀) * ((1 / √c₀) * √(2 * R₁ / κ) * √δ) = L_ω * √δ := by
        dsimp only [L_ω]; ring
      linarith
    have hω_lt_ρA : dist ω_t ω < ρ_A := by
      rw [dist_eq_norm]
      calc ‖ω_t - ω‖ ≤ L_ω * √δ := hω_dist
        _ ≤ L_ω * s₁ := mul_le_mul_of_nonneg_left hrt_s1 hLω_pos.le
        _ = ρ_A / 2 := by dsimp only [s₁]; field_simp [hLω_pos.ne']
        _ < ρ_A := half_lt_self hρA_pos
    have hω_lt_ρop : dist ω_t ω < ρ_op := by
      rw [dist_eq_norm]
      calc ‖ω_t - ω‖ ≤ L_ω * √δ := hω_dist
        _ ≤ L_ω * s₃ := mul_le_mul_of_nonneg_left hrt_s3 hLω_pos.le
        _ = ρ_op / 2 := by dsimp only [s₃]; field_simp [hLω_pos.ne']
        _ < ρ_op := half_lt_self hρop_pos
    have hA_t_v : A ω_t v v ≤ -3 * η / 4 := by
      have h1 := hρA hωt_sph hω_lt_ρA
      rw [Real.dist_eq] at h1
      linarith [(abs_lt.1 h1).2]
    have hA_t_0 : A ω_t (γ' 0) (γ' 0) ≤ -(3 * η / (4 * C₀)) := by
      have heq : A ω_t (γ' 0) (γ' 0) = A ω_t v v / g₀ (γ 0) v v := by
        rw [hγ'0, map_smul, map_smul, smul_apply, smul_eq_mul, smul_eq_mul]
        field_simp [hgv_pos.ne', (Real.sqrt_pos.2 hgv_pos).ne']
        rw [Real.sq_sqrt hgv_pos.le]; ring
      rw [heq]
      have h1 : 3 * η / 4 ≤ -A ω_t v v := by linarith
      have h2 : (3 * η / 4) / C₀ ≤ (-A ω_t v v) / g₀ (γ 0) v v :=
        (div_le_div_of_nonneg_right h1 hC₀.le).trans
          (div_le_div_of_nonneg_left (by linarith) hgv_pos hgv_le)
      linarith [show (3 * η / 4) / C₀ = 3 * η / (4 * C₀) by ring,
        show (-A ω_t v v) / g₀ (γ 0) v v = -(A ω_t v v / g₀ (γ 0) v v) by ring]
    have hA_op : ‖A ω_t‖ ≤ ‖A ω‖ + 1 := by
      have h1 := hρop hωt_sph hω_lt_ρop
      rw [dist_eq_norm
        (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1
      have htri := norm_add_le (A ω_t - A ω) (A ω)
      have hsub_add : A ω_t - A ω + A ω = A ω_t := by ext u w; simp
      rw [hsub_add] at htri
      linarith
    have hvel_diff : ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by
      have ht_le : |t| ≤ τ₁ := abs_le.2 ht
      calc ‖γ' t - γ' 0‖ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * |t| := (hdrift t ht).2
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * τ₁ := mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ ≤ (3 / (2 * c₀ ^ 2)) * M_Dg₀ * (√(2 * R₁ / κ) * √δ) :=
            mul_le_mul_of_nonneg_left hτ₁_hi (by positivity)
        _ = (3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ := by ring
    have hsum : ‖γ' t + γ' 0‖ ≤ 2 / √c₀ := by
      calc ‖γ' t + γ' 0‖ ≤ ‖γ' t‖ + ‖γ' 0‖ := norm_add_le _ _
        _ ≤ 1 / √c₀ + 1 / √c₀ := add_le_add (hvel t ht).2 (hvel 0 h0_mem).2
        _ = 2 / √c₀ := by ring
    have hdiff_vel : |A ω_t (γ' t) (γ' t) - A ω_t (γ' 0) (γ' 0)| ≤ η / (2 * C₀) := by
      have hdec : A ω_t (γ' t) (γ' t) - A ω_t (γ' 0) (γ' 0) =
          A ω_t (γ' t - γ' 0) (γ' t + γ' 0) := by
        simp only [map_sub, map_add, sub_apply]
        rw [hA_symm ω_t hωt_sph (γ' t) (γ' 0)]; ring
      rw [hdec]
      have h1 := ContinuousLinearMap.le_opNorm₂ (A ω_t) (γ' t - γ' 0) (γ' t + γ' 0)
      rw [Real.norm_eq_abs] at h1
      have h2 : ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ ≤
          (‖A ω‖ + 1) * (L_v + 1) * √δ := by
        have ha : ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖ ≤
            (‖A ω‖ + 1) * L_v * √δ := by
          calc ‖A ω_t‖ * ‖γ' t - γ' 0‖ * ‖γ' t + γ' 0‖
              ≤ (‖A ω‖ + 1) * ((3 / (2 * c₀ ^ 2)) * M_Dg₀ * √(2 * R₁ / κ) * √δ) * (2 / √c₀) :=
                mul_le_mul (mul_le_mul hA_op hvel_diff (norm_nonneg _) (by positivity)) hsum
                  (norm_nonneg _) (by positivity)
            _ = (‖A ω‖ + 1) * L_v * √δ := by dsimp only [L_v]; ring
        have hb : (‖A ω‖ + 1) * L_v * √δ ≤ (‖A ω‖ + 1) * (L_v + 1) * √δ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (Real.sqrt_nonneg δ)
        exact ha.trans hb
      have h3 : (‖A ω‖ + 1) * (L_v + 1) * √δ ≤ η / (8 * C₀) := by
        calc (‖A ω‖ + 1) * (L_v + 1) * √δ
            ≤ (‖A ω‖ + 1) * (L_v + 1) * s₂ := mul_le_mul_of_nonneg_left hrt_s2 (by positivity)
          _ = η / (8 * C₀) := by
              dsimp only [s₂]; field_simp [(by positivity : ‖A ω‖ + 1 ≠ 0),
                (by positivity : L_v + 1 ≠ 0), hC₀.ne']; ring
      linarith [show η / (8 * C₀) ≤ η / (2 * C₀) by
        exact div_le_div_of_nonneg_left hη_pos.le (by positivity) (by linarith)]
    have halg : -(3 * η / (4 * C₀)) + η / (2 * C₀) = -(η / (4 * C₀)) := by ring
    linarith [(abs_le.1 hdiff_vel).2, halg]
  have hγ_c : ContinuousOn γ (Icc (-τ₁) τ₁) :=
    fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hhγ_c : ContinuousOn (fun t => (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) := by
    have hg₁t : ContinuousOn (fun t => g₁ (γ t) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) :=
      ((hg₁_c.comp hγ_c (fun t ht => hsh_sub (hgeo.in_shell t ht))).clm_apply
        hgeo.cont_γ').clm_apply hgeo.cont_γ'
    have hg₀t : ContinuousOn (fun t => g₀ (γ t) (γ' t) (γ' t)) (Icc (-τ₁) τ₁) :=
      ((hg₀_c.comp hγ_c fun t ht => hball_sub (by
        simpa [Metric.mem_closedBall, dist_zero_right] using
          (hgeo.in_shell t ht).2)).clm_apply hgeo.cont_γ').clm_apply hgeo.cont_γ'
    exact (hg₁t.sub hg₀t).congr fun t _ => by simp only [sub_apply, Pi.sub_apply]
  have hnp : ∀ t ∈ Icc (-τ₁) τ₁, (g₁ (γ t) - g₀ (γ t)) (γ' t) (γ' t) ≤ 0 := fun t ht => by
    rw [hfac (γ t) (hsh_sub (hgeo.in_shell t ht)), smul_apply, smul_apply, smul_eq_mul]
    have hφ_t := hφ_nn ‖γ t‖ (hsh_sub (hgeo.in_shell t ht))
    have hA_t : A ((1 / ‖γ t‖) • γ t) (γ' t) (γ' t) ≤ 0 :=
      (hA_neg_all t ht).trans (neg_nonpos.2 (by positivity))
    exact mul_nonpos_of_nonneg_of_nonpos hφ_t hA_t
  have hstrict0 : (g₁ (γ 0) - g₀ (γ 0)) (γ' 0) (γ' 0) < 0 := by
    have h0_mem : (0 : ℝ) ∈ Icc (-τ₁) τ₁ := ⟨by linarith [hgeo.hτ], hgeo.hτ.le⟩
    rw [hfac (γ 0) (hsh_sub hγ0_mem), smul_apply, smul_apply, smul_eq_mul]
    have hφ0_pos : 0 < φ ‖γ 0‖ := by rwa [hγ0_norm]
    have hA_0 : A ((1 / ‖γ 0‖) • γ 0) (γ' 0) (γ' 0) < 0 :=
      lt_of_le_of_lt (hA_neg_all 0 h0_mem) (neg_lt_zero.2 (by positivity))
    exact mul_neg_of_pos_of_neg hφ0_pos hA_0
  have hint_neg := continuous_nonpos_strict_neg_integral_neg (by linarith [hgeo.hτ]) hhγ_c hnp
    ⟨by linarith [hgeo.hτ], hgeo.hτ⟩ hstrict0
  linarith

/-- **Nonlinear Outer-Shell Boundary Rigidity for Factorized Perturbations `φ(‖x‖) A(x/‖x‖)` with
`φ ≥ 0`.** Assumes `φ R = 0`, the gradient bounds `hconv₀`, `hconv₁`, and minimizing
collar-crossing geodesics of both metrics at every depth (`hcross₀`, `hcross₁`); the second is an
assumption about the unknown metric `g₁`.

For TWO general non-radial strictly radial-foliation convex `C¹` SPD 3D metrics `(g₀, Dg₀)` and
`(g₁, Dg₁)` whose difference `g₁ x - g₀ x = φ ‖x‖ • A ((1 / ‖x‖) • x)` on `outerShell3D r₀ R` has
ANY **non-analytic continuous nonnegative radial profile `φ`** (e.g. `exp(-1 / (R₁ - r)²)` with
ALL derivatives vanishing to infinite order at `R` and `R₁`!) and ANY continuous sign-changing
radial-gauged symmetric 2-tensor `A` on `S²_1`, equal nonlinear outer-boundary distances
`riemBdryDist g₁ R = riemBdryDist g₀ R` force **`∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x`** — with
ZERO real-analyticity, ZERO smallness, ZERO radial symmetry, ZERO bandlimit, and ZERO core
assumption! -/
theorem nonradial_nonlinear_nonanalytic_factorized_bump_rigidity_3D
    {r₀ R c₀ C₀ M_Dg₀ c₁ C₁ M_Dg₁ : ℝ}
    {g₀ g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg₀ Dg₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {φ : ℝ → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) →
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
    (hφ_c : ContinuousOn φ (Icc r₀ R))
    (hφ_nn : ∀ r ∈ Icc r₀ R, 0 ≤ φ r)
    (hφ_R : φ R = 0)
    (hA_c : ContinuousOn A (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hA_symm : ∀ ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3), A ω u w = A ω w u)
    (hA_rad : ∀ ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ w : EuclideanSpace ℝ (Fin 3), A ω ω w = 0)
    (hfac : ∀ x ∈ outerShell3D r₀ R, g₁ x - g₀ x = φ ‖x‖ • A ((1 / ‖x‖) • x))
    (hcross₀ : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      ∀ (ω v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 → r₀ ≤ r → r < R₁ →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' r₀ R₁ R τ₁ τ₂ ∧
          γ 0 = r • ω ∧
          γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
          riemBdryDist g₀ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (hcross₁ : ∀ R₁ : ℝ, r₀ < R₁ → R₁ ≤ R →
      ∀ (ω v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
        ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 → r₀ ≤ r → r < R₁ →
        ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
          IsCollarCrossingGeodesic3D g₁ Dg₁ γ γ' γ'' r₀ R₁ R τ₁ τ₂ ∧
          γ 0 = r • ω ∧
          γ' 0 = (1 / √(g₁ (γ 0) v v)) • v ∧
          riemBdryDist g₁ R (γ (-τ₂)) (γ τ₂) = 2 * τ₂)
    (heq_dist : ∀ x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
        riemBdryDist g₁ R x y = riemBdryDist g₀ R x y) :
    ∀ x ∈ outerShell3D r₀ R, g₁ x = g₀ x := by
  have hsh_ball : outerShell3D r₀ R ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R :=
    fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
  by_cases hφ0 : ∀ r ∈ Icc r₀ R, φ r = 0
  · intro x hx
    have hdiff := hfac x hx
    rw [hφ0 ‖x‖ hx] at hdiff
    ext u w
    have h0 := congrArg (fun T => T u w) hdiff
    simp only [sub_apply, smul_apply, smul_eq_mul, zero_mul] at h0
    linarith
  · push Not at hφ0
    obtain ⟨r_star, hr_star_mem, hφ_star_ne⟩ := hφ0
    have hφ_star_pos : 0 < φ r_star :=
      lt_of_le_of_ne (hφ_nn r_star hr_star_mem) (Ne.symm hφ_star_ne)
    set S : Set ℝ := {r ∈ Icc r₀ R | 0 < φ r}
    have hS_ne : S.Nonempty := ⟨r_star, hr_star_mem, hφ_star_pos⟩
    have hS_bdd : BddAbove S := ⟨R, fun r hr => hr.1.2⟩
    set R₁ : ℝ := sSup S
    have hR₁_le : R₁ ≤ R := csSup_le hS_ne fun r hr => hr.1.2
    have hr₀_lt_R₁ : r₀ < R₁ := by
      by_cases hr_star_gt : r₀ < r_star
      · exact hr_star_gt.trans_le (le_csSup hS_bdd ⟨hr_star_mem, hφ_star_pos⟩)
      · have hr_star_eq : r_star = r₀ := le_antisymm (not_lt.1 hr_star_gt) hr_star_mem.1
        rw [hr_star_eq] at hφ_star_pos
        obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1
          (hφ_c r₀ ⟨le_rfl, hr₀R.le⟩) (φ r₀ / 2) (half_pos hφ_star_pos)
        set r' : ℝ := r₀ + min (η / 2) ((R - r₀) / 2)
        have hr'_gt : r₀ < r' := by
          have : 0 < min (η / 2) ((R - r₀) / 2) := lt_min (half_pos hη_pos) (by linarith)
          linarith
        have hr'_mem : r' ∈ Icc r₀ R := ⟨hr'_gt.le, by
          linarith [min_le_right (η / 2) ((R - r₀) / 2)]⟩
        have hdist : dist r' r₀ < η := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          linarith [min_le_left (η / 2) ((R - r₀) / 2)]
        have hφ'_pos : 0 < φ r' := by
          have h1 := hη hr'_mem hdist
          rw [Real.dist_eq] at h1
          linarith [(abs_lt.1 h1).1]
        exact hr'_gt.trans_le (le_csSup hS_bdd ⟨hr'_mem, hφ'_pos⟩)
    have hφ_zero_col : ∀ r ∈ Icc R₁ R, φ r = 0 := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hgt
      · rcases eq_or_lt_of_le hR₁_le with hR₁_eq | hltR
        · rw [hR₁_eq]; exact hφ_R
        · by_contra hne
          have hpos : 0 < φ R₁ := lt_of_le_of_ne (hφ_nn R₁ ⟨hr₀_lt_R₁.le, hR₁_le⟩) (Ne.symm hne)
          obtain ⟨η, hη_pos, hη⟩ := Metric.continuousWithinAt_iff.1
            (hφ_c R₁ ⟨hr₀_lt_R₁.le, hR₁_le⟩) (φ R₁ / 2) (half_pos hpos)
          set r' : ℝ := R₁ + min (η / 2) ((R - R₁) / 2)
          have hr'_gt : R₁ < r' := by
            have : 0 < min (η / 2) ((R - R₁) / 2) := lt_min (half_pos hη_pos) (by linarith)
            linarith
          have hr'_mem : r' ∈ Icc r₀ R := ⟨hr₀_lt_R₁.le.trans hr'_gt.le, by
            linarith [min_le_right (η / 2) ((R - R₁) / 2)]⟩
          have hdist : dist r' R₁ < η := by
            rw [Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_left (η / 2) ((R - R₁) / 2)]
          have hφ'_pos : 0 < φ r' := by
            have h1 := hη hr'_mem hdist
            rw [Real.dist_eq] at h1
            linarith [(abs_lt.1 h1).1]
          have hle := le_csSup hS_bdd ⟨hr'_mem, hφ'_pos⟩
          linarith
      · by_contra hne
        have hpos : 0 < φ r :=
          lt_of_le_of_ne (hφ_nn r ⟨hr₀_lt_R₁.le.trans hr.1, hr.2⟩) (Ne.symm hne)
        have hle := le_csSup hS_bdd ⟨⟨hr₀_lt_R₁.le.trans hr.1, hr.2⟩, hpos⟩
        linarith
    have hφ_front : ∀ δ > 0, ∃ r ∈ Ioo (max r₀ (R₁ - δ)) R₁, 0 < φ r := by
      intro δ hδ
      have hlt : max r₀ (R₁ - δ) < R₁ := max_lt hr₀_lt_R₁ (by linarith)
      obtain ⟨r, hrS, hrm⟩ := exists_lt_of_lt_csSup hS_ne hlt
      have hr_le : r ≤ R₁ := le_csSup hS_bdd hrS
      have hr_ne : r ≠ R₁ := fun heq => by
        rw [heq] at hrS
        linarith [hrS.2, hφ_zero_col R₁ ⟨le_rfl, hR₁_le⟩]
      exact ⟨r, ⟨hrm, lt_of_le_of_ne hr_le hr_ne⟩, hrS.2⟩
    have hsupp : ∃ R₁ : ℝ, r₀ < R₁ ∧ R₁ ≤ R ∧
        (∀ r ∈ Icc R₁ R, φ r = 0) ∧
        (∀ δ > 0, ∃ r ∈ Ioo (max r₀ (R₁ - δ)) R₁, 0 < φ r) :=
      ⟨R₁, hr₀_lt_R₁, hR₁_le, hφ_zero_col, hφ_front⟩
    have hA_nn := nonradial_nonlinear_nonanalytic_bump_one_sided_3D hr₀ hr₀R hc₀ hC₀ hMDg₀_nn
      hconv₀ hg₀_symm hg₀_c hg₀_d hg₀_lo hg₀_hi hDg₀_bd (hg₁_c.mono hsh_ball)
      (fun x hx w => le_trans (mul_nonneg hc₁.le (sq_nonneg _)) (hg₁_lo x hx w))
      hφ_c hφ_nn hA_c hA_symm hfac hsupp (fun R' h1 h2 ω v r hω hv hvω hr1 hr2 => by
        obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin⟩ :=
          hcross₀ R' h1 h2 ω v r hω hv hvω hr1 hr2
        have hbm : γ (-τ₂) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_neg
        have hbp : γ τ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_pos
        exact ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin, by rw [heq_dist _ hbm _ hbp]⟩)
    have hnegA_c : ContinuousOn (fun ω => -A ω)
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      refine (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
        (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).2
        fun ω hω η hη => ?_
      obtain ⟨δ, hδ, hd⟩ := (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
        (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
        hA_c ω hω η hη
      refine ⟨δ, hδ, fun ω' hω' hdist => ?_⟩
      have h1 := hd ω' hω' hdist
      rw [dist_eq_norm
        (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1 ⊢
      have heq : (-A ω') - (-A ω) = -(A ω' - A ω) := by
        ext u w; simp only [sub_apply, neg_apply]; ring
      rw [heq]
      have hneg_le : ‖-(A ω' - A ω)‖ ≤ ‖A ω' - A ω‖ :=
        sym2_opNorm_neg_le' (norm_nonneg (A ω' - A ω)) le_rfl
      exact lt_of_le_of_lt hneg_le h1
    have hfac_rev : ∀ x ∈ outerShell3D r₀ R, g₀ x - g₁ x = φ ‖x‖ • (-A ((1 / ‖x‖) • x)) := by
      intro x hx
      have h1 := hfac x hx
      ext u w
      have h2 := congrArg (fun T => T u w) h1
      simp only [sub_apply, smul_apply, neg_apply, smul_eq_mul] at h2 ⊢
      linarith
    have hA_np := nonradial_nonlinear_nonanalytic_bump_one_sided_3D hr₀ hr₀R hc₁ hC₁ hMDg₁_nn
      hconv₁ hg₁_symm hg₁_c hg₁_d hg₁_lo hg₁_hi hDg₁_bd (hg₀_c.mono hsh_ball)
      (fun x hx w => le_trans (mul_nonneg hc₀.le (sq_nonneg _)) (hg₀_lo x hx w))
      hφ_c hφ_nn hnegA_c (fun ω hω u w => by simp only [neg_apply, hA_symm ω hω u w])
      hfac_rev hsupp (fun R' h1 h2 ω v r hω hv hvω hr1 hr2 => by
        obtain ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin⟩ :=
          hcross₁ R' h1 h2 ω v r hω hv hvω hr1 hr2
        have hbm : γ (-τ₂) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_neg
        have hbp : γ τ₂ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hcr.outer_geo.bdry_pos
        exact ⟨τ₁, τ₂, γ, γ', γ'', hcr, hγ0, hγ'0, hmin, by rw [heq_dist _ hbm _ hbp]⟩)
    intro x hx
    have hx_pos : 0 < ‖x‖ := hr₀.trans_le hx.1
    set ω : EuclideanSpace ℝ (Fin 3) := (1 / ‖x‖) • x
    have hω_sph : ω ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      simp only [Metric.mem_sphere, dist_zero_right, ω, norm_smul,
        Real.norm_of_nonneg (one_div_nonneg.2 hx_pos.le)]
      field_simp [hx_pos.ne']
    have hω_ne : ω ≠ 0 := by
      intro h0
      have h1 : ‖ω‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hω_sph
      rw [h0, norm_zero] at h1; norm_num at h1
    have hnorm0 : ‖A ω‖ ≤ 0 := by
      refine radial_gauge_sym2_opNorm_le_tan hω_ne le_rfl (hA_symm ω hω_sph) (hA_rad ω hω_sph)
        fun v hv hvω => ?_
      have h1 := hA_nn ω hω_sph v hv hvω
      have h2 := hA_np ω hω_sph v hv hvω
      simp only [neg_apply] at h2
      have h0 : A ω v v = 0 := by linarith
      rw [h0, abs_zero]
    have hA0 : A ω = 0 := by
      ext u w
      have h1 := ContinuousLinearMap.le_opNorm₂ (A ω) u w
      rw [Real.norm_eq_abs] at h1
      have h2 : |A ω u w| ≤ 0 := h1.trans (by
        calc ‖A ω‖ * ‖u‖ * ‖w‖ ≤ 0 * ‖u‖ * ‖w‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hnorm0 (norm_nonneg u)) (norm_nonneg w)
          _ = 0 := by ring)
      simpa using abs_nonpos_iff.1 h2
    have hdiff := hfac x hx
    rw [hA0] at hdiff
    ext u w
    have h0 := congrArg (fun T => T u w) hdiff
    simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, mul_zero] at h0
    linarith

/-! ## Section 4: 1D Carleman Transport Stability along One Geodesic
& Concrete Non-Analytic `exp(-1 / (3/4 - ‖x‖)²)` Flat-Bump Witness -/

/-- **1D Carleman Transport Stability along One Shell Geodesic.** The coupling `hcouple` is a
hypothesis and `M_curv` is a free constant in it, not a curvature of `g`. No Pestov identity is
used.

For ANY general non-radial, **non-analytic** `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R`
with `(3 / (2 * c₀)) * M_Dg * R < 1`, ANY shell-confined `g`-geodesic `γ` on `[0, 1]` with speed
`s₀ ≤ g (γ 0) (γ' 0) (γ' 0)` (`κ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ / C_g) > 0`), and ANY
`C¹` 3D vector field `V` vanishing at endpoints `V 0 = 0`, `V 1 = 0` and satisfying the transport
coupling `‖V' t‖ ≤ M_curv * ‖V t‖ + M_src * ‖F t‖`, choosing ANY Carleman
exponent `lam > 2 * M_curv ^ 2 / κ` yields explicit weighted & unweighted `L²` stability (and
uniqueness `V ≡ 0` when `F ≡ 0`). -/
theorem nonradial_outer_shell_carleman_transport_stability_3D
    {r₀ R c₀ C_g M_Dg s₀ M_curv M_src lam : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' V V' F : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hr₀ : 0 < r₀) (_hr₀R : r₀ ≤ R) (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hs₀ : 0 < s₀) (_hMcurv_nn : 0 ≤ M_curv) (_hMsrc_nn : 0 ≤ M_src)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hlam : 2 * M_curv ^ 2 / ((1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ / C_g)) < lam)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g x u w = g x w u)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R)
    (hspeed0 : s₀ ≤ g (γ 0) (γ' 0) (γ' 0))
    (hV_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt V (V' t) (Icc 0 1) t)
    (hV'_c : ContinuousOn V' (Icc 0 1))
    (hF_c : ContinuousOn F (Icc 0 1))
    (hV0 : V 0 = 0) (hV1 : V 1 = 0)
    (hcouple : ∀ t ∈ Icc (0 : ℝ) 1, ‖V' t‖ ≤ M_curv * ‖V t‖ + M_src * ‖F t‖) :
    let κ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ / C_g)
    (lam * κ - 2 * M_curv ^ 2) *
        (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖V t‖ ^ 2) ≤
      2 * M_src ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) ∧
    (∫ t in (0 : ℝ)..1, ‖V t‖ ^ 2) ≤
      (2 * M_src ^ 2 * Real.exp (lam * (R ^ 2 - r₀ ^ 2)) / (lam * κ - 2 * M_curv ^ 2)) *
        (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ / C_g)
  have hκ_pos : 0 < κ := mul_pos (by linarith) (div_pos hs₀ hCg)
  have hlam_pos : 0 < lam := lt_of_le_of_lt (by positivity) hlam
  have hgap_pos : 0 < lam * κ - 2 * M_curv ^ 2 := by
    have h1 := (div_lt_iff₀ hκ_pos).1 hlam
    linarith
  let φ : ℝ → ℝ := fun t => (1 / 2) * ‖γ t‖ ^ 2
  let φ' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t)
  let φ'' : ℝ → ℝ := fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)
  have hγ_c : ContinuousOn γ (Icc 0 1) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t := fun t ht => by
    have h1 : φ = fun s => (1 / 2) * inner ℝ (γ s) (γ s) :=
      funext fun s => by dsimp only [φ]; rw [real_inner_self_eq_norm_sq]
    rw [h1]
    have hd := ((hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ t ht)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    dsimp only [φ']; rw [real_inner_comm (γ' t) (γ t)]; ring
  have hφ'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (φ'' t) (Icc 0 1) t := fun t ht => by
    have hd := (hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ' t ht)
    convert hd using 1
    dsimp only [φ'']; rw [real_inner_self_eq_norm_sq]; ring
  have hφ''_c : ContinuousOn φ'' (Icc 0 1) :=
    (hgeo.cont_γ'.norm.pow 2).add (hγ_c.inner hgeo.cont_γ'')
  have hκ_le : ∀ t ∈ Icc (0 : ℝ) 1, κ ≤ φ'' t := fun t ht => by
    have h1 := nonradial_geodesic_uniform_convexity_3D hc₀ hCg hconv.le hg_symm hg_c hg_d
      hg_lo hg_hi hDg_bd hgeo hshell t ht
    have h2 : κ ≤ (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hspeed0 hCg.le) (by linarith)
    exact h2.trans h1
  have habs := vector_carleman_pestov_absorption_3D (M_curv := 2 * M_curv ^ 2) zero_le_one
    hlam_pos.le hV_d hV'_c hV0 hV1 hφ_d hφ'_d hφ''_c hκ_le
  have hexp_eq : ∀ t : ℝ, 2 * lam * φ t = lam * ‖γ t‖ ^ 2 := fun t => by dsimp only [φ]; ring
  simp only [hexp_eq] at habs
  have hV_c : ContinuousOn V (Icc 0 1) := fun t ht => (hV_d t ht).continuousWithinAt
  have hexp_c : ContinuousOn (fun t => Real.exp (lam * ‖γ t‖ ^ 2)) (Icc 0 1) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul (hγ_c.norm.pow 2))
  have hlhs_c : ContinuousOn
      (fun t => Real.exp (lam * ‖γ t‖ ^ 2) * (‖V' t‖ ^ 2 - 2 * M_curv ^ 2 * ‖V t‖ ^ 2))
      (Icc 0 1) :=
    hexp_c.mul ((hV'_c.norm.pow 2).sub (continuousOn_const.mul (hV_c.norm.pow 2)))
  have hrhs_c : ContinuousOn
      (fun t => 2 * M_src ^ 2 * (Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2)) (Icc 0 1) :=
    continuousOn_const.mul (hexp_c.mul (hF_c.norm.pow 2))
  have hpt_le : ∀ t ∈ Icc (0 : ℝ) 1,
      Real.exp (lam * ‖γ t‖ ^ 2) * (‖V' t‖ ^ 2 - 2 * M_curv ^ 2 * ‖V t‖ ^ 2) ≤
        2 * M_src ^ 2 * (Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) := by
    intro t ht
    have hc := hcouple t ht
    have hsq : ‖V' t‖ ^ 2 ≤ (M_curv * ‖V t‖ + M_src * ‖F t‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hc 2
    have hcs : (M_curv * ‖V t‖ + M_src * ‖F t‖) ^ 2 ≤
        2 * M_curv ^ 2 * ‖V t‖ ^ 2 + 2 * M_src ^ 2 * ‖F t‖ ^ 2 := by
      nlinarith [sq_nonneg (M_curv * ‖V t‖ - M_src * ‖F t‖)]
    have hmul := mul_le_mul_of_nonneg_left (by linarith :
      ‖V' t‖ ^ 2 - 2 * M_curv ^ 2 * ‖V t‖ ^ 2 ≤ 2 * M_src ^ 2 * ‖F t‖ ^ 2)
      (Real.exp_pos (lam * ‖γ t‖ ^ 2)).le
    linarith [show Real.exp (lam * ‖γ t‖ ^ 2) * (2 * M_src ^ 2 * ‖F t‖ ^ 2) =
      2 * M_src ^ 2 * (Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) by ring]
  have hint_le : (∫ t in (0 : ℝ)..1,
        Real.exp (lam * ‖γ t‖ ^ 2) * (‖V' t‖ ^ 2 - 2 * M_curv ^ 2 * ‖V t‖ ^ 2)) ≤
      2 * M_src ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one
      (hlhs_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      (hrhs_c.intervalIntegrable_of_Icc (μ := volume) zero_le_one) hpt_le
  have hweighted : (lam * κ - 2 * M_curv ^ 2) *
      (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖V t‖ ^ 2) ≤
      2 * M_src ^ 2 * (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) :=
    habs.trans hint_le
  refine ⟨hweighted, ?_⟩
  have hlo_w : Real.exp (lam * r₀ ^ 2) * (∫ t in (0 : ℝ)..1, ‖V t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖V t‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuousOn_const.mul (hV_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume)
        zero_le_one)
      ((hexp_c.mul (hV_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      fun t ht => mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr₀.le (hshell t ht).1 2) hlam_pos.le)) (sq_nonneg _)
  have hhi_w : (∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖F t‖ ^ 2) ≤
      Real.exp (lam * R ^ 2) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on zero_le_one
      ((hexp_c.mul (hF_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      ((continuousOn_const.mul (hF_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume)
        zero_le_one)
      fun t ht => mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hshell t ht).2 2) hlam_pos.le)) (sq_nonneg _)
  have hcomb : (lam * κ - 2 * M_curv ^ 2) * Real.exp (lam * r₀ ^ 2) *
      (∫ t in (0 : ℝ)..1, ‖V t‖ ^ 2) ≤
      2 * M_src ^ 2 * Real.exp (lam * R ^ 2) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_left hlo_w hgap_pos.le
    have h2 := mul_le_mul_of_nonneg_left hhi_w (by positivity : 0 ≤ 2 * M_src ^ 2)
    linarith
  have hden_pos : 0 < (lam * κ - 2 * M_curv ^ 2) * Real.exp (lam * r₀ ^ 2) :=
    mul_pos hgap_pos (Real.exp_pos _)
  have hdiv : (∫ t in (0 : ℝ)..1, ‖V t‖ ^ 2) ≤
      (2 * M_src ^ 2 * Real.exp (lam * R ^ 2) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2)) /
        ((lam * κ - 2 * M_curv ^ 2) * Real.exp (lam * r₀ ^ 2)) :=
    (le_div_iff₀' hden_pos).2 hcomb
  have hexp_sub : Real.exp (lam * R ^ 2) / Real.exp (lam * r₀ ^ 2) =
      Real.exp (lam * (R ^ 2 - r₀ ^ 2)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hrew : (2 * M_src ^ 2 * Real.exp (lam * R ^ 2) * (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2)) /
        ((lam * κ - 2 * M_curv ^ 2) * Real.exp (lam * r₀ ^ 2)) =
      (2 * M_src ^ 2 * Real.exp (lam * (R ^ 2 - r₀ ^ 2)) / (lam * κ - 2 * M_curv ^ 2)) *
        (∫ t in (0 : ℝ)..1, ‖F t‖ ^ 2) := by
    rw [← hexp_sub]
    field_simp [hgap_pos.ne', (Real.exp_pos (lam * r₀ ^ 2)).ne']
  rwa [hrew] at hdiv

/-- Classic **non-analytic `C^∞` flat bump** `φ(r) = exp(-1 / (R₁ - r)²)` for `r < R₁` and `0`
for `r ≥ R₁`, vanishing to infinite order at `r = R₁` and identically on `[R₁, ∞)`. -/
noncomputable def flatBump1D (R₁ r : ℝ) : ℝ :=
  if r < R₁ then Real.exp (-(1 / (R₁ - r) ^ 2)) else 0

theorem flatBump1D_nonneg (R₁ r : ℝ) : 0 ≤ flatBump1D R₁ r := by
  dsimp only [flatBump1D]; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem flatBump1D_pos_of_lt {R₁ r : ℝ} (h : r < R₁) : 0 < flatBump1D R₁ r := by
  simp only [flatBump1D, h, ↓reduceIte]; exact Real.exp_pos _

theorem flatBump1D_eq_zero_of_ge {R₁ r : ℝ} (h : R₁ ≤ r) : flatBump1D R₁ r = 0 := by
  simp only [flatBump1D, not_lt.2 h, ↓reduceIte]

theorem flatBump1D_le_one (R₁ r : ℝ) : flatBump1D R₁ r ≤ 1 := by
  dsimp only [flatBump1D]; split_ifs
  · exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  · exact zero_le_one

/-- Exact global `C⁰` continuity of `flatBump1D R₁` across the non-analytic interface `r = R₁`. -/
theorem flatBump1D_continuous (R₁ : ℝ) : Continuous (flatBump1D R₁) := by
  rw [continuous_iff_continuousAt]
  intro r
  rcases lt_trichotomy r R₁ with hlt | rfl | hgt
  · have hev : flatBump1D R₁ =ᶠ[𝓝 r] fun s => Real.exp (-(1 / (R₁ - s) ^ 2)) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s hs => by
        rw [Set.mem_Iio] at hs
        simp only [flatBump1D, hs, ↓reduceIte]
    have hcont : ContinuousAt (fun s => Real.exp (-(1 / (R₁ - s) ^ 2))) r := by
      have hne : (R₁ - r) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.2 hlt.ne')
      exact Real.continuous_exp.continuousAt.comp
        (((continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2) hne)).neg)
    exact hcont.congr hev.symm
  · rw [Metric.continuousAt_iff]
    intro η hη
    have hη' : 0 < min η 1 := lt_min hη one_pos
    set δ : ℝ := √(min η 1)
    have hδ_pos : 0 < δ := Real.sqrt_pos.2 hη'
    refine ⟨δ, hδ_pos, fun s hs => ?_⟩
    rw [flatBump1D_eq_zero_of_ge le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg (flatBump1D_nonneg r s)]
    by_cases hlt : s < r
    · simp only [flatBump1D, hlt, ↓reduceIte]
      have hdist : r - s < δ := by
        rw [Real.dist_eq] at hs
        linarith [(abs_lt.1 hs).1]
      have hu_gt : 1 / min η 1 < 1 / (r - s) ^ 2 := by
        have hsq : (r - s) ^ 2 < min η 1 := by
          calc (r - s) ^ 2 < δ ^ 2 := pow_lt_pow_left₀ hdist (sub_pos.2 hlt).le two_ne_zero
            _ = min η 1 := Real.sq_sqrt hη'.le
        exact one_div_lt_one_div_of_lt (sq_pos_of_pos (sub_pos.2 hlt)) hsq
      have hexp : Real.exp (-(1 / (r - s) ^ 2)) < min η 1 := by
        rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) hη']
        have hlin := Real.add_one_lt_exp (by positivity : (1 / (r - s) ^ 2 : ℝ) ≠ 0)
        have hinv : (min η 1)⁻¹ = 1 / min η 1 := (one_div _).symm
        linarith
      exact hexp.trans_le (min_le_left _ _)
    · simp only [flatBump1D, hlt, ↓reduceIte]; exact hη
  · have hev : flatBump1D R₁ =ᶠ[𝓝 r] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun s hs =>
        flatBump1D_eq_zero_of_ge (le_of_lt hs)
    exact continuousAt_const.congr hev.symm

/-- **Concrete Non-Analytic `C^∞` Flat-Bump Witness on `nonRadialAnisoCurvedMetric3D`:**
consider the genuinely non-radial, off-diagonal curved 3D background
`g₀ = nonRadialAnisoCurvedMetric3D ε` (`|ε| ≤ 1 / 10`) perturbed inside `‖x‖ < 3 / 4` by the
**non-analytic flat `C^∞` bump** `g₁(x) = g₀(x) + (c * flatBump1D (3 / 4) ‖x‖) • anisoShear01`
(`|c| ≤ 1 / 10`) on `outerShell3D (1 / 2) 1`:
1. **Invisible to ALL outer boundary jets:** `g₁ x = g₀ x` identically on the entire outer collar
   `outerShell3D (3 / 4) 1` (so every radial jet at `S²_1` vanishes identically — `NC-5` and `NC-6`
   boundary-jet peeling at `S²_1` cannot detect `c` at all!);
2. **Seen by the layer stripping of Sections 1 and 3, if the geodesics exist:** assuming minimizing
   collar-crossing `g₀`-geodesics through every depth, along which
   `riemBdryDist g₀ 1 ≤ riemBdryDist g₁ 1`, one has `c = 0`. The existence of these geodesics for
   this `g₀` is part of the assumption and is not proved here. The proof uses the non-analytic
   interface `R₁ = 3 / 4` (with the exact Pythagorean direction `ω₀ = (3/5) e₀ + (4/5) e₂`, `v₀ =
   (12/25) e₀ + (4/5) e₁ - (9/25) e₂`); no radial gauge is needed. -/
theorem nonRadialAnisoCurvedMetric3D_flat_bump_nonlinear_witness_3D
    {ε c : ℝ} (hε : |ε| ≤ 1 / 10) (hc : |c| ≤ 1 / 10) :
    let g₀ := nonRadialAnisoCurvedMetric3D ε
    let Dg₀ := nonRadialAnisoCurvedMetric3DDeriv ε
    let g₁ : EuclideanSpace ℝ (Fin 3) →
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun x => g₀ x + (c * flatBump1D (3 / 4) ‖x‖) • anisoShear01
    (∀ x ∈ outerShell3D (3 / 4) 1, g₁ x = g₀ x) ∧
    ((∀ R₁ : ℝ, (1 / 2 : ℝ) < R₁ → R₁ ≤ 1 →
        ∀ (ω v : EuclideanSpace ℝ (Fin 3)) (r : ℝ),
          ‖ω‖ = 1 → ‖v‖ = 1 → inner ℝ v ω = 0 → (1 / 2 : ℝ) ≤ r → r < R₁ →
          ∃ (τ₁ τ₂ : ℝ) (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
            IsCollarCrossingGeodesic3D g₀ Dg₀ γ γ' γ'' (1 / 2) R₁ 1 τ₁ τ₂ ∧
            γ 0 = r • ω ∧
            γ' 0 = (1 / √(g₀ (γ 0) v v)) • v ∧
            riemBdryDist g₀ 1 (γ (-τ₂)) (γ τ₂) = 2 * τ₂ ∧
            riemBdryDist g₀ 1 (γ (-τ₂)) (γ τ₂) ≤ riemBdryDist g₁ 1 (γ (-τ₂)) (γ τ₂)) →
      c = 0) := by
  dsimp only
  obtain ⟨hs0, hc0, hd0, hlo0, hhi0, hDg0, hconv0, -, -⟩ :=
    quadIndex_nonradial_aniso_convex_foliation_witness_3D hε
  let g₀ := nonRadialAnisoCurvedMetric3D ε
  let g₁ : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
    fun x => g₀ x + (c * flatBump1D (3 / 4) ‖x‖) • anisoShear01
  have hcol : ∀ x ∈ outerShell3D (3 / 4) 1, g₁ x = g₀ x := by
    intro x hx
    ext u w
    simp only [g₁, add_apply, smul_apply, smul_eq_mul, flatBump1D_eq_zero_of_ge hx.1,
      mul_zero, zero_mul, add_zero]
  refine ⟨hcol, fun hcross₀ => ?_⟩
  have hg₁_c : ContinuousOn g₁ (outerShell3D (1 / 2) 1) := by
    have hsh_sub : outerShell3D (1 / 2) 1 ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
      fun x hx => by simpa [Metric.mem_closedBall, dist_zero_right] using hx.2
    have hφ_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 3) =>
        c * flatBump1D (3 / 4) ‖x‖) :=
      continuous_const.mul ((flatBump1D_continuous (3 / 4)).comp continuous_norm)
    refine (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).2
      fun x hx η hη => ?_
    obtain ⟨δ₁, hδ₁, hd1⟩ := (Metric.continuousOn_iff (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).1
      (hc0.mono hsh_sub) x hx (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.continuous_iff.1 hφ_cont x (η / 4) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy hxy => ?_⟩
    have h1 := hd1 y hy (hxy.trans_le (min_le_left _ _))
    have h2 := hd2 y (hxy.trans_le (min_le_right _ _))
    rw [dist_eq_norm
      (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)] at h1 ⊢
    rw [Real.dist_eq] at h2
    have hop : ‖g₁ y - g₁ x‖ ≤ ‖g₀ y - g₀ x‖ +
        2 * |c * flatBump1D (3 / 4) ‖y‖ - c * flatBump1D (3 / 4) ‖x‖| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      simp only [g₁, sub_apply, add_apply, smul_apply, smul_eq_mul, Real.norm_eq_abs]
      have hdec : (g₀ y u w + c * flatBump1D (3 / 4) ‖y‖ * anisoShear01 u w) -
            (g₀ x u w + c * flatBump1D (3 / 4) ‖x‖ * anisoShear01 u w) =
          (g₀ y - g₀ x) u w +
            (c * flatBump1D (3 / 4) ‖y‖ - c * flatBump1D (3 / 4) ‖x‖) * anisoShear01 u w := by
        simp only [sub_apply]; ring
      rw [hdec]
      have hA := ContinuousLinearMap.le_opNorm₂ (g₀ y - g₀ x) u w
      rw [Real.norm_eq_abs] at hA
      have hB : |(c * flatBump1D (3 / 4) ‖y‖ - c * flatBump1D (3 / 4) ‖x‖) *
          anisoShear01 u w| ≤
          2 * |c * flatBump1D (3 / 4) ‖y‖ - c * flatBump1D (3 / 4) ‖x‖| * ‖u‖ * ‖w‖ := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (anisoShear01_abs_le u w)
          (abs_nonneg (c * flatBump1D (3 / 4) ‖y‖ - c * flatBump1D (3 / 4) ‖x‖))
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    linarith
  have hg₁_psd : ∀ x ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), 0 ≤ g₁ x w w := by
    intro x hx w
    simp only [g₁, add_apply, smul_apply, smul_eq_mul]
    have hlo := hlo0 x hx w
    have hb_le : |c * flatBump1D (3 / 4) ‖x‖ * anisoShear01 w w| ≤ (1 / 5) * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (flatBump1D_nonneg (3 / 4) ‖x‖)]
      have h1 : |c| * flatBump1D (3 / 4) ‖x‖ ≤ 1 / 10 := by
        calc |c| * flatBump1D (3 / 4) ‖x‖ ≤ (1 / 10) * 1 :=
              mul_le_mul hc (flatBump1D_le_one _ _) (flatBump1D_nonneg _ _) (by norm_num)
          _ = 1 / 10 := mul_one _
      have h2 := mul_le_mul h1 (anisoShear01_abs_le w w) (abs_nonneg _) (by norm_num)
      linarith [show (1 / 10 : ℝ) * (2 * ‖w‖ * ‖w‖) = (1 / 5) * ‖w‖ ^ 2 by ring]
    linarith [neg_abs_le (c * flatBump1D (3 / 4) ‖x‖ * anisoShear01 w w), sq_nonneg ‖w‖]
  have hsupp : ∃ R₁ : ℝ, (1 / 2 : ℝ) < R₁ ∧ R₁ ≤ 1 ∧
      (∀ r ∈ Icc R₁ 1, flatBump1D (3 / 4) r = 0) ∧
      (∀ δ > 0, ∃ r ∈ Ioo (max (1 / 2) (R₁ - δ)) R₁, 0 < flatBump1D (3 / 4) r) := by
    refine ⟨3 / 4, by norm_num, by norm_num, fun r hr => flatBump1D_eq_zero_of_ge hr.1,
      fun δ hδ => ?_⟩
    set r : ℝ := (max (1 / 2 : ℝ) (3 / 4 - δ) + 3 / 4) / 2
    have hlt : max (1 / 2 : ℝ) (3 / 4 - δ) < 3 / 4 := max_lt (by norm_num) (by linarith)
    exact ⟨r, ⟨by dsimp only [r]; linarith, by dsimp only [r]; linarith⟩,
      flatBump1D_pos_of_lt (by dsimp only [r]; linarith)⟩
  have hA_nn := nonradial_nonlinear_nonanalytic_bump_one_sided_3D
    (φ := flatBump1D (3 / 4)) (A := fun _ => c • anisoShear01)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) hconv0 hs0 hc0 hd0 hlo0 hhi0 hDg0 hg₁_c hg₁_psd
    (flatBump1D_continuous (3 / 4)).continuousOn (fun r _ => flatBump1D_nonneg _ _)
    continuousOn_const (fun _ _ u w => by simp only [smul_apply, anisoShear01_symm u w])
    (fun x _ => by
      ext u w; simp only [g₁, sub_apply, add_apply, smul_apply, smul_eq_mul]; ring)
    hsupp hcross₀
  -- Evaluate at BOTH Pythagorean tangent directions `v₀` (`+96/125`) and `v₁` (`-96/125`) ⊥ `ω₀`
  -- to force `0 ≤ c` AND `c ≤ 0`, hence `c = 0` from one-sided `d_{g₀} ≤ d_{g₁}` ALONE!
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  set e2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  set ω₀ : EuclideanSpace ℝ (Fin 3) := (3 / 5 : ℝ) • e0 + (4 / 5 : ℝ) • e2
  set v₀ : EuclideanSpace ℝ (Fin 3) :=
    (12 / 25 : ℝ) • e0 + (4 / 5 : ℝ) • e1 - (9 / 25 : ℝ) • e2
  set v₁ : EuclideanSpace ℝ (Fin 3) :=
    (12 / 25 : ℝ) • e0 - (4 / 5 : ℝ) • e1 - (9 / 25 : ℝ) • e2
  have he00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e0]
  have he11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e1]
  have he22 : inner ℝ e2 e2 = 1 := by rw [real_inner_self_eq_norm_sq]; simp [e2]
  have he01 : inner ℝ e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he02 : inner ℝ e0 e2 = 0 := by
    simp [e0, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he12 : inner ℝ e1 e2 = 0 := by
    simp [e1, e2, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have he10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, he01]
  have he20 : inner ℝ e2 e0 = 0 := by rw [real_inner_comm, he02]
  have he21 : inner ℝ e2 e1 = 0 := by rw [real_inner_comm, he12]
  have hω₀_norm : ‖ω₀‖ = 1 := by
    have hsq : ‖ω₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [ω₀, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he22, he02, he20]; norm_num
    nlinarith [norm_nonneg ω₀]
  have hω₀_sph : ω₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hω₀_norm
  have hv₀_norm : ‖v₀‖ = 1 := by
    have hsq : ‖v₀‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v₀, inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
        inner_smul_left, inner_smul_right, conj_trivial, he00, he11, he22, he01, he10, he02,
        he20, he12, he21]; norm_num
    nlinarith [norm_nonneg v₀]
  have hv₁_norm : ‖v₁‖ = 1 := by
    have hsq : ‖v₁‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [v₁, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial, he00, he11, he22, he01, he10, he02, he20, he12, he21]; norm_num
    nlinarith [norm_nonneg v₁]
  have hvω₀ : inner ℝ v₀ ω₀ = 0 := by
    simp only [v₀, ω₀, inner_sub_left, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, he00, he22, he02, he20, he10, he12]; norm_num
  have hvω₁ : inner ℝ v₁ ω₀ = 0 := by
    simp only [v₁, ω₀, inner_sub_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial, he00, he22, he02, he20, he10, he12]; norm_num
  have hval₀ := hA_nn ω₀ hω₀_sph v₀ hv₀_norm hvω₀
  have hval₁ := hA_nn ω₀ hω₀_sph v₁ hv₁_norm hvω₁
  have he0_v₀ : inner ℝ e0 v₀ = 12 / 25 := by
    simp only [v₀, inner_sub_right, inner_add_right, inner_smul_right, he00, he01, he02]; norm_num
  have he1_v₀ : inner ℝ e1 v₀ = 4 / 5 := by
    simp only [v₀, inner_sub_right, inner_add_right, inner_smul_right, he10, he11, he12]; norm_num
  have he0_v₁ : inner ℝ e0 v₁ = 12 / 25 := by
    simp only [v₁, inner_sub_right, inner_smul_right, he00, he01, he02]; norm_num
  have he1_v₁ : inner ℝ e1 v₁ = -(4 / 5) := by
    simp only [v₁, inner_sub_right, inner_smul_right, he10, he11, he12]; norm_num
  have hsh_v₀ : anisoShear01 v₀ v₀ = 96 / 125 := by
    rw [anisoShear01_apply]
    change inner ℝ e0 v₀ * inner ℝ e1 v₀ + inner ℝ e1 v₀ * inner ℝ e0 v₀ = 96 / 125
    rw [he0_v₀, he1_v₀]; norm_num
  have hsh_v₁ : anisoShear01 v₁ v₁ = -(96 / 125) := by
    rw [anisoShear01_apply]
    change inner ℝ e0 v₁ * inner ℝ e1 v₁ + inner ℝ e1 v₁ * inner ℝ e0 v₁ = -(96 / 125)
    rw [he0_v₁, he1_v₁]; norm_num
  simp only [smul_apply, smul_eq_mul, hsh_v₀] at hval₀
  simp only [smul_apply, smul_eq_mul, hsh_v₁] at hval₁
  linarith

end

end MathlibExt.Analysis.Scattering.NonRadialCarlemanLayerStripping3D
