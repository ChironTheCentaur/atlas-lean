/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

/-!
# The weighted cap form is the two-sheet kernel form (`BR-13n`, piece `WA3`)

`wa3 : A2Statement → WRatioStatement → WA3Statement`. At each base point the weighted chord
integrals are ray integrals with a matrix factor (`ThinCapAttKernel3D`), whose two sheets become
the kernels `sheetKer` with amplitudes `expJac⁻¹ · entry(W(z, ±u)⁻¹ W(y, ±u'))`; their sum is twice
the kernel of the mean, `expJac⁻¹ · entry(wRatio)`.
-/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.MetricSphereToEuclideanJacobian3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ChordCapFormKernel3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.ThinCapAttA3

lemma abs_entry_le {N : ℕ} (A : Vec N →L[ℝ] Vec N) (i j : Fin N) : |entry A i j| ≤ ‖A‖ := by
  unfold entry
  refine (abs_real_inner_le_norm _ _).trans ?_
  have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have h2 : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  rw [h1, one_mul]
  simpa [h2] using A.le_opNorm (EuclideanSpace.single j (1 : ℝ))

lemma entry_half_add {N : ℕ} (A B : Vec N →L[ℝ] Vec N) (i j : Fin N) :
    entry ((1 / 2 : ℝ) • (A + B)) i j = (1 / 2) * (entry A i j + entry B i j) := by
  simp [entry, inner_add_right, inner_smul_right]
  ring

/-- Norm bounds of a `B`-unit vector, for `c₀ |v|² ≤ B v v ≤ Cg |v|²`. -/
lemma norm_bounds_of_unit {B : E3 →L[ℝ] E3 →L[ℝ] ℝ} {c₀ Cg : ℝ} (hc₀ : 0 < c₀) (hCg : 0 < Cg)
    (hlow : ∀ v, c₀ * ‖v‖ ^ 2 ≤ B v v) (hup : ∀ v, B v v ≤ Cg * ‖v‖ ^ 2) {v : E3}
    (hv : B v v = 1) : (√Cg)⁻¹ ≤ ‖v‖ ∧ ‖v‖ ≤ (√c₀)⁻¹ := by
  have h1 := hlow v
  have h2 := hup v
  rw [hv] at h1 h2
  have hn := norm_nonneg v
  have hsC := Real.sqrt_pos.2 hCg
  have hsc := Real.sqrt_pos.2 hc₀
  constructor
  · rw [← one_div, div_le_iff₀ hsC]
    have h3 : 1 ≤ (‖v‖ * √Cg) ^ 2 := by rw [mul_pow, Real.sq_sqrt hCg.le]; linarith
    have h4 := (one_le_sq_iff_one_le_abs _).1 h3
    rwa [abs_of_nonneg (by positivity)] at h4
  · rw [← one_div, le_div_iff₀ hsc]
    have h3 : (‖v‖ * √c₀) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt hc₀.le]; linarith
    have h4 := (sq_le_one_iff_abs_le_one _).1 h3
    rwa [abs_of_nonneg (by positivity)] at h4

/-- The forward launch time and vector of a nonzero `V`: `t₀ L(V̂) = V` with `t₀ = |V|_g`. -/
lemma launch_time_fwd (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : E3) {V : E3}
    (hs : 0 < √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V))) (hV : V ≠ 0) :
    (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖) • unitLaunch g z (‖V‖⁻¹ • V) = V := by
  rw [unitLaunch, smul_smul, smul_smul]
  have hn : ‖V‖ ≠ 0 := norm_ne_zero_iff.2 hV
  have : √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖ * (√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)))⁻¹ * ‖V‖⁻¹
      = 1 := by
    rw [mul_right_comm _ ‖V‖, mul_inv_cancel₀ hs.ne', one_mul, mul_inv_cancel₀ hn]
  rw [this, one_smul]

lemma launch_time_bwd (g : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ) (z : E3) {V : E3}
    (hs : 0 < √(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V))) (hV : V ≠ 0) :
    (-(√(g z (‖V‖⁻¹ • V) (‖V‖⁻¹ • V)) * ‖V‖)) • unitLaunch g z (-(‖V‖⁻¹ • V)) = V := by
  rw [unitLaunch_neg, smul_neg, neg_smul, neg_neg]
  exact launch_time_fwd g z hs hV

end MathlibExt.Analysis.Scattering.ThinCapAttA3
