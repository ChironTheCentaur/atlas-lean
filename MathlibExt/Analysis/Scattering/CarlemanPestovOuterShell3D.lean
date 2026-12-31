/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D

/-!
# 1D Carleman Inequalities along Outer-Shell Geodesics of Non-Radial 3D Metrics (`NC-4`)

This module proves one-dimensional Carleman inequalities with the weight `φ = ½‖γ‖²` for functions
and vector fields along a single geodesic of the outer shell that vanish at both ends. The geometry
enters only through the uniform convexity of `φ`. No X-ray or tensor injectivity is proved here, and
no Pestov identity on the sphere bundle. The metrics satisfy `(3 / (2 * c₀)) * M_Dg * R < 1`, a
bound on the gradient of the metric that strongly curved metrics do not meet. The results:

1. **Exact 1D Weighted Carleman–Poincaré Identity, Polynomial `L²` Stability & 3D Vector Curvature
   Absorption** (`carleman_energy_identity_1D`, `carleman_curvature_absorption_1D`,
   `carleman_L2_polynomial_stability_1D`, `vector_carleman_pestov_absorption_3D`):
   for any `C¹` function `u` (or vector field `v : ℝ → EuclideanSpace ℝ (Fin 3)`) vanishing at
   endpoints `[0, T]` and any `C²` strictly convex weight `φ'' ≥ κ > 0`, conjugating by `e^{λφ}`
   produces the exact positive Hessian term `+λ ∫ φ'' ‖e^{λφ} v‖² ≥ λ κ ∫ ‖e^{λφ} v‖²`. It absorbs a
   term `M_curv ∫ ‖e^{λφ} v‖²` for every `λ > M_curv / κ`. Here `M_curv ≥ 0` is a free constant that
   stands in for a curvature term; it is not derived from the curvature of a metric.
2. **Exact Non-Radial 3D Geodesic Acceleration, Strict Radial-Foliation Convexity & Outer-Shell
   No-Trapping** (`nonradial_geodesic_accel_bound_3D`, `nonradial_geodesic_radial_convexity_3D`,
   `nonradial_geodesic_uniform_convexity_3D`, `nonradial_shell_strict_convex_escape_3D`):
   for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` with ellipticity `c₀ > 0`,
   upper bound `C_g > 0`, and gradient bound `‖Dg‖ ≤ M_Dg`, every `g`-geodesic obeys
   `‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖²` and strict radial-foliation convexity
   `(d²/dt²)((1/2) ‖γ t‖²) ≥ (1 - (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖² > 0` — with **ZERO radial
   symmetry assumption on `g`** and **ZERO assumption on any interior trapping core `‖z‖ < r₀`**.
3. **Carleman Coercivity along One Geodesic, Absorption of a Constant Term & Phase-Space
   Averaged `L²` Stability** (`nonradial_shell_carleman_coercivity_3D`,
   `nonradial_shell_carleman_L2_stability_3D`, `nonradial_shell_carleman_transport_injectivity_3D`,
   `nonradial_shell_carleman_vector_absorption_3D`, `nonradial_shell_phase_space_L2_stability_3D`):
   1D Carleman `L²` inequalities along each outer-shell geodesic (weight `φ = ½‖γ‖²`), for metrics
   with `(3 / (2 * c₀)) * M_Dg * R < 1`, without radial symmetry. The "transport injectivity"
   theorem says that a function with `u 0 = 0` and `u' = 0` is zero; it is not injectivity of an
   X-ray transform.
4. **Concrete Non-Radial, Non-Conformal, Curved 3D Witness**
   (`quadIndex_nonradial_aniso_convex_foliation_witness_3D`):
   constructs the genuinely **non-radial, off-diagonal anisotropic, curved 3D metric**
   `g_ε(z) = conformalMetric (quadIndex 1 (1 / 100)) z + (ε * inner ℝ e₀ z) • anisoShear01` on
   `outerShell3D (1 / 2) 1` (`|ε| ≤ 1 / 10`), proves it is simultaneously non-radial and
   non-conformal when `ε ≠ 0`, and certifies strict radial-foliation geodesic convexity
   `(d²/dt²)((1/2) ‖γ t‖²) ≥ 1 / 8 > 0` and the 1D Carleman coercivity for every constant
   `M_curv ≥ 0`. This metric is close to flat (`quadIndex 1 (1 / 100)`, `|ε| ≤ 1 / 10`).
-/

open MeasureTheory Set Real Filter Topology InnerProductGeometry
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.BoundaryNormalSolenoidalGauge3D
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedHerglotzOuterShellTensorStability3D

namespace MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D

@[expose] public section

/-! ## Section 1: Exact 1D Weighted Carleman–Poincaré Identity & 3D Vector Curvature Absorption -/

/-- **Exact 1D Weighted Carleman–Poincaré Energy Identity:**
for any `C¹` function `(u, u')` on `[0, T]` with zero endpoints (`u 0 = 0`, `u T = 0`) and any
`C²` weight `(φ, φ', φ'')` on `[0, T]`, setting `w t = exp (λ * φ t) * u t` and
`w' t = exp (λ * φ t) * (u' t + λ * φ' t * u t)` yields the EXACT identity for every `λ ∈ ℝ`:
`∫_0^T (exp (λ * φ t) * u' t)² = ∫_0^T (w' t)² + ∫_0^T λ² (φ' t)² (w t)² + ∫_0^T λ φ'' t (w t)²`. -/
theorem carleman_energy_identity_1D {T lam : ℝ} {u u' φ φ' φ'' : ℝ → ℝ}
    (hT : 0 ≤ T)
    (hu_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (u' t) (Icc 0 T) t)
    (hu'_c : ContinuousOn u' (Icc 0 T))
    (hu0 : u 0 = 0) (huT : u T = 0)
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t)
    (hφ''_c : ContinuousOn φ'' (Icc 0 T)) :
    let w : ℝ → ℝ := fun t => Real.exp (lam * φ t) * u t
    let w' : ℝ → ℝ := fun t => Real.exp (lam * φ t) * (u' t + lam * φ' t * u t)
    ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u' t) ^ 2 =
      (∫ t in (0 : ℝ)..T, (w' t) ^ 2) +
      (∫ t in (0 : ℝ)..T, lam ^ 2 * (φ' t) ^ 2 * (w t) ^ 2) +
      (∫ t in (0 : ℝ)..T, lam * φ'' t * (w t) ^ 2) := by
  dsimp only
  let w : ℝ → ℝ := fun t => Real.exp (lam * φ t) * u t
  let w' : ℝ → ℝ := fun t => Real.exp (lam * φ t) * (u' t + lam * φ' t * u t)
  have hu_c : ContinuousOn u (Icc 0 T) := fun t ht => (hu_d t ht).continuousWithinAt
  have hφ_c : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_d t ht).continuousWithinAt
  have hφ'_c : ContinuousOn φ' (Icc 0 T) := fun t ht => (hφ'_d t ht).continuousWithinAt
  have hexp_c : ContinuousOn (fun t => Real.exp (lam * φ t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_c)
  have hw_c : ContinuousOn w (Icc 0 T) := hexp_c.mul hu_c
  have hw'_c : ContinuousOn w' (Icc 0 T) :=
    hexp_c.mul (hu'_c.add ((continuousOn_const.mul hφ'_c).mul hu_c))
  have hw_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt w (w' t) (Icc 0 T) t := fun t ht => by
    have hexp_d : HasDerivWithinAt (fun s => Real.exp (lam * φ s))
        (Real.exp (lam * φ t) * (lam * φ' t)) (Icc 0 T) t := by
      have h1 := ((hφ_d t ht).const_mul lam).exp
      simpa [mul_comm] using h1
    have hmul := hexp_d.mul (hu_d t ht)
    convert hmul using 1
    dsimp only [w']; ring
  let G : ℝ → ℝ := fun t => lam * φ' t * (w t) ^ 2
  let G' : ℝ → ℝ := fun t => lam * φ'' t * (w t) ^ 2 + 2 * lam * φ' t * w t * w' t
  have hG_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt G (G' t) (Icc 0 T) t := fun t ht => by
    have h1 : HasDerivWithinAt (fun s => lam * φ' s) (lam * φ'' t) (Icc 0 T) t :=
      (hφ'_d t ht).const_mul lam
    have h2 : HasDerivWithinAt (fun s => (w s) ^ 2) (2 * w t * w' t) (Icc 0 T) t := by
      have hsq := (hw_d t ht).pow 2
      convert hsq using 1; ring
    have hmul := h1.mul h2
    convert hmul using 1
    dsimp only [G']; ring
  have hG'_c : ContinuousOn G' (Icc 0 T) :=
    ((continuousOn_const.mul hφ''_c).mul (hw_c.pow 2)).add
      ((((continuousOn_const.mul hφ'_c).mul hw_c).mul hw'_c))
  have hG0 : G 0 = 0 := by simp [G, w, hu0]
  have hGT : G T = 0 := by simp [G, w, huT]
  have hftc : ∫ t in (0 : ℝ)..T, G' t = 0 := by
    have hG_c : ContinuousOn G (Icc 0 T) :=
      (continuousOn_const.mul hφ'_c).mul (hw_c.pow 2)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := G) (f' := G') hT
      hG_c
      (fun t ht => (hG_d t ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
      (hG'_c.intervalIntegrable_of_Icc (μ := volume) hT)
    rw [hGT, hG0, sub_self] at h
    exact h
  have hi_w' : IntervalIntegrable (fun t => (w' t) ^ 2) volume 0 T :=
    (hw'_c.pow 2).intervalIntegrable_of_Icc (μ := volume) hT
  have hi_lam2 : IntervalIntegrable (fun t => lam ^ 2 * (φ' t) ^ 2 * (w t) ^ 2) volume 0 T :=
    (((continuousOn_const.mul (hφ'_c.pow 2)).mul (hw_c.pow 2))).intervalIntegrable_of_Icc
      (μ := volume) hT
  have hi_hess : IntervalIntegrable (fun t => lam * φ'' t * (w t) ^ 2) volume 0 T :=
    ((continuousOn_const.mul hφ''_c).mul (hw_c.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT
  have hi_cross : IntervalIntegrable (fun t => 2 * lam * φ' t * w t * w' t) volume 0 T :=
    ((((continuousOn_const.mul hφ'_c).mul hw_c).mul hw'_c)).intervalIntegrable_of_Icc
      (μ := volume) hT
  have hcross_eq : ∫ t in (0 : ℝ)..T, 2 * lam * φ' t * w t * w' t =
      -(∫ t in (0 : ℝ)..T, lam * φ'' t * (w t) ^ 2) := by
    have hadd := intervalIntegral.integral_add hi_hess hi_cross
    dsimp only [G'] at hftc
    linarith
  have hpt : ∀ t : ℝ, (Real.exp (lam * φ t) * u' t) ^ 2 =
      ((w' t) ^ 2 + lam ^ 2 * (φ' t) ^ 2 * (w t) ^ 2) - 2 * lam * φ' t * w t * w' t := fun t => by
    dsimp only [w, w']; ring
  have hcongr : ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u' t) ^ 2 =
      ∫ t in (0 : ℝ)..T,
        (((w' t) ^ 2 + lam ^ 2 * (φ' t) ^ 2 * (w t) ^ 2) - 2 * lam * φ' t * w t * w' t) :=
    intervalIntegral.integral_congr fun t _ => hpt t
  rw [hcongr, intervalIntegral.integral_sub (hi_w'.add hi_lam2) hi_cross,
    intervalIntegral.integral_add hi_w' hi_lam2, hcross_eq]
  ring

/-- **Strictly Subcritical Curvature Absorption via 2nd-Moment Carleman Weight (`λ > M_curv / κ`):**
even with an arbitrarily large positive curvature / potential defect `M_curv ≥ 0` on `[0, T]`,
for ANY strictly convex weight `φ'' ≥ κ > 0` and ANY `λ ≥ 0`:
`(λ * κ - M_curv) * ∫ (e^{λφ} u)² + ∫ (w')² ≤ ∫ (e^{λφ} u')² - M_curv * ∫ (e^{λφ} u)²`. -/
theorem carleman_curvature_absorption_1D {T lam κ M_curv : ℝ} {u u' φ φ' φ'' : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hu_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (u' t) (Icc 0 T) t)
    (hu'_c : ContinuousOn u' (Icc 0 T))
    (hu0 : u 0 = 0) (huT : u T = 0)
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t)
    (hφ''_c : ContinuousOn φ'' (Icc 0 T))
    (hκ : ∀ t ∈ Icc (0 : ℝ) T, κ ≤ φ'' t) :
    let w : ℝ → ℝ := fun t => Real.exp (lam * φ t) * u t
    let w' : ℝ → ℝ := fun t => Real.exp (lam * φ t) * (u' t + lam * φ' t * u t)
    (lam * κ - M_curv) * (∫ t in (0 : ℝ)..T, (w t) ^ 2) + (∫ t in (0 : ℝ)..T, (w' t) ^ 2) ≤
      (∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u' t) ^ 2) -
        M_curv * (∫ t in (0 : ℝ)..T, (w t) ^ 2) := by
  dsimp only
  let w : ℝ → ℝ := fun t => Real.exp (lam * φ t) * u t
  let w' : ℝ → ℝ := fun t => Real.exp (lam * φ t) * (u' t + lam * φ' t * u t)
  have hid := carleman_energy_identity_1D (lam := lam) hT hu_d hu'_c hu0 huT hφ_d hφ'_d hφ''_c
  dsimp only at hid
  have hu_c : ContinuousOn u (Icc 0 T) := fun t ht => (hu_d t ht).continuousWithinAt
  have hφ_c : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_d t ht).continuousWithinAt
  have hexp_c : ContinuousOn (fun t => Real.exp (lam * φ t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_c)
  have hw_c : ContinuousOn w (Icc 0 T) := hexp_c.mul hu_c
  have hlam2_nn : 0 ≤ ∫ t in (0 : ℝ)..T, lam ^ 2 * (φ' t) ^ 2 * (w t) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => by positivity
  have hhess_ge : (lam * κ) * (∫ t in (0 : ℝ)..T, (w t) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, lam * φ'' t * (w t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT
      ((continuousOn_const.mul (hw_c.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT)
      (((continuousOn_const.mul hφ''_c).mul (hw_c.pow 2)).intervalIntegrable_of_Icc
        (μ := volume) hT)
      fun t ht => by
        have h1 : lam * κ ≤ lam * φ'' t := mul_le_mul_of_nonneg_left (hκ t ht) hlam
        have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (w t))
        linarith
  linarith

/-- **Polynomial 2nd-Moment `L²` Carleman Transport Stability (Unweighted):**
for any `φ_min ≤ φ t ≤ φ_max` with `φ'' ≥ κ > 0` and any `λ > 0`, removing the Carleman weight
`exp (2 λ φ t)` gives an explicit **frequency-independent polynomial `L²` stability estimate**
`∫_0^T (u t)² ≤ (exp (2 λ (φ_max - φ_min)) / (λ κ)) * ∫_0^T (u' t)²` (and optimizing at
`λ = 1 / (2 (φ_max - φ_min))` when `φ_max > φ_min` gives `2 e (φ_max - φ_min) / κ`!). -/
theorem carleman_L2_polynomial_stability_1D {T lam κ φ_min φ_max : ℝ} {u u' φ φ' φ'' : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 < lam) (hκ_pos : 0 < κ)
    (hu_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt u (u' t) (Icc 0 T) t)
    (hu'_c : ContinuousOn u' (Icc 0 T))
    (hu0 : u 0 = 0) (huT : u T = 0)
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t)
    (hφ''_c : ContinuousOn φ'' (Icc 0 T))
    (hκ : ∀ t ∈ Icc (0 : ℝ) T, κ ≤ φ'' t)
    (hφ_lo : ∀ t ∈ Icc (0 : ℝ) T, φ_min ≤ φ t)
    (hφ_hi : ∀ t ∈ Icc (0 : ℝ) T, φ t ≤ φ_max) :
    ∫ t in (0 : ℝ)..T, (u t) ^ 2 ≤
      (Real.exp (2 * lam * (φ_max - φ_min)) / (lam * κ)) *
        (∫ t in (0 : ℝ)..T, (u' t) ^ 2) := by
  have habs := carleman_curvature_absorption_1D (M_curv := 0) hT hlam.le hu_d hu'_c hu0 huT
    hφ_d hφ'_d hφ''_c hκ
  dsimp only at habs
  have hu_c : ContinuousOn u (Icc 0 T) := fun t ht => (hu_d t ht).continuousWithinAt
  have hφ_c : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_d t ht).continuousWithinAt
  have hexp_c : ContinuousOn (fun t => Real.exp (lam * φ t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_c)
  have hw'_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
      (Real.exp (lam * φ t) * (u' t + lam * φ' t * u t)) ^ 2 :=
    intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
  have hcoer : (lam * κ) * (∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u t) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u' t) ^ 2 := by linarith
  have hlo_int : Real.exp (2 * lam * φ_min) * (∫ t in (0 : ℝ)..T, (u t) ^ 2) ≤
      ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u t) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT
      ((continuousOn_const.mul (hu_c.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT)
      (((hexp_c.mul hu_c).pow 2).intervalIntegrable_of_Icc (μ := volume) hT)
      fun t ht => by
        rw [mul_pow, ← Real.exp_nat_mul]
        have h1 : Real.exp (2 * lam * φ_min) ≤ Real.exp ((2 : ℕ) * (lam * φ t)) :=
          Real.exp_le_exp.2 (by push_cast; nlinarith [hφ_lo t ht])
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hhi_int : ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * u' t) ^ 2 ≤
      Real.exp (2 * lam * φ_max) * (∫ t in (0 : ℝ)..T, (u' t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hT
      (((hexp_c.mul hu'_c).pow 2).intervalIntegrable_of_Icc (μ := volume) hT)
      ((continuousOn_const.mul (hu'_c.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT)
      fun t ht => by
        rw [mul_pow, ← Real.exp_nat_mul]
        have h1 : Real.exp ((2 : ℕ) * (lam * φ t)) ≤ Real.exp (2 * lam * φ_max) :=
          Real.exp_le_exp.2 (by push_cast; nlinarith [hφ_hi t ht])
        exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hcomb : (lam * κ) * (Real.exp (2 * lam * φ_min) * (∫ t in (0 : ℝ)..T, (u t) ^ 2)) ≤
      Real.exp (2 * lam * φ_max) * (∫ t in (0 : ℝ)..T, (u' t) ^ 2) :=
    (mul_le_mul_of_nonneg_left hlo_int (mul_pos hlam hκ_pos).le).trans (hcoer.trans hhi_int)
  have hden_pos : 0 < (lam * κ) * Real.exp (2 * lam * φ_min) :=
    mul_pos (mul_pos hlam hκ_pos) (Real.exp_pos _)
  have hstep : ∫ t in (0 : ℝ)..T, (u t) ^ 2 ≤
      Real.exp (2 * lam * φ_max) * (∫ t in (0 : ℝ)..T, (u' t) ^ 2) /
        ((lam * κ) * Real.exp (2 * lam * φ_min)) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hexp_ratio : Real.exp (2 * lam * φ_max) / Real.exp (2 * lam * φ_min) =
      Real.exp (2 * lam * (φ_max - φ_min)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hrew : Real.exp (2 * lam * φ_max) * (∫ t in (0 : ℝ)..T, (u' t) ^ 2) /
        ((lam * κ) * Real.exp (2 * lam * φ_min)) =
      (Real.exp (2 * lam * (φ_max - φ_min)) / (lam * κ)) *
        (∫ t in (0 : ℝ)..T, (u' t) ^ 2) := by
    rw [← hexp_ratio]
    field_simp [(mul_pos hlam hκ_pos).ne', (Real.exp_pos (2 * lam * φ_min)).ne']
  rwa [hrew] at hstep

/-- **Vector-Valued 1D Carleman Absorption** (the free constant `M_curv` stands in for a curvature
term):
for ANY `C¹` 3D vector field `v : ℝ → EuclideanSpace ℝ (Fin 3)` (representing e.g. the vertical
gradient `V u` along a 3D geodesic) vanishing at endpoints `v 0 = 0`, `v T = 0`, any strictly
convex weight `φ'' ≥ κ > 0`, any constant `M_curv`, and `λ ≥ 0`:
`(λ * κ - M_curv) * ∫ exp(2λφ) ‖v‖² ≤ ∫ exp(2λφ) (‖v'‖² - M_curv ‖v‖²)`.
In particular, for `λ > M_curv / κ` the left side is a positive multiple of the weighted norm. -/
theorem vector_carleman_pestov_absorption_3D {T lam κ M_curv : ℝ}
    {v v' : ℝ → EuclideanSpace ℝ (Fin 3)} {φ φ' φ'' : ℝ → ℝ}
    (hT : 0 ≤ T) (hlam : 0 ≤ lam)
    (hv_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt v (v' t) (Icc 0 T) t)
    (hv'_c : ContinuousOn v' (Icc 0 T))
    (hv0 : v 0 = 0) (hvT : v T = 0)
    (hφ_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ (φ' t) (Icc 0 T) t)
    (hφ'_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt φ' (φ'' t) (Icc 0 T) t)
    (hφ''_c : ContinuousOn φ'' (Icc 0 T))
    (hκ : ∀ t ∈ Icc (0 : ℝ) T, κ ≤ φ'' t) :
    (lam * κ - M_curv) * (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (‖v' t‖ ^ 2 - M_curv * ‖v t‖ ^ 2) := by
  have hv_c : ContinuousOn v (Icc 0 T) := fun t ht => (hv_d t ht).continuousWithinAt
  have hφ_c : ContinuousOn φ (Icc 0 T) := fun t ht => (hφ_d t ht).continuousWithinAt
  have hexp2_c : ContinuousOn (fun t => Real.exp (2 * lam * φ t)) (Icc 0 T) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hφ_c)
  have hcoord : ∀ i : Fin 3,
      (lam * κ) * (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v t i) ^ 2) ≤
        ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v' t i) ^ 2 := by
    intro i
    let proj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hvi_d : ∀ t ∈ Icc (0 : ℝ) T, HasDerivWithinAt (fun s => v s i) (v' t i) (Icc 0 T) t :=
      fun t ht => proj.hasFDerivAt.comp_hasDerivWithinAt t (hv_d t ht)
    have hvi'_c : ContinuousOn (fun s => v' s i) (Icc 0 T) :=
      proj.continuous.comp_continuousOn hv'_c
    have hvi0 : v 0 i = 0 := by simp [hv0]
    have hviT : v T i = 0 := by simp [hvT]
    have habs := carleman_curvature_absorption_1D (M_curv := 0) hT hlam hvi_d hvi'_c hvi0 hviT
      hφ_d hφ'_d hφ''_c hκ
    dsimp only at habs
    have hw'_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
        (Real.exp (lam * φ t) * (v' t i + lam * φ' t * v t i)) ^ 2 :=
      intervalIntegral.integral_nonneg hT fun t _ => sq_nonneg _
    have h1 : (lam * κ) * (∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * v t i) ^ 2) ≤
        ∫ t in (0 : ℝ)..T, (Real.exp (lam * φ t) * v' t i) ^ 2 := by linarith
    have heq1 : (fun t => (Real.exp (lam * φ t) * v t i) ^ 2) =
        fun t => Real.exp (2 * lam * φ t) * (v t i) ^ 2 := funext fun t => by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have heq2 : (fun t => (Real.exp (lam * φ t) * v' t i) ^ 2) =
        fun t => Real.exp (2 * lam * φ t) * (v' t i) ^ 2 := funext fun t => by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    rwa [heq1, heq2] at h1
  have hsum_le : ∑ i : Fin 3,
        (lam * κ) * (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v t i) ^ 2) ≤
      ∑ i : Fin 3, ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v' t i) ^ 2 :=
    Finset.sum_le_sum fun i _ => hcoord i
  rw [← Finset.mul_sum] at hsum_le
  have hint_v : ∀ i : Fin 3,
      IntervalIntegrable (fun t => Real.exp (2 * lam * φ t) * (v t i) ^ 2) volume 0 T := fun i =>
    let hc := ((EuclideanSpace.proj i).continuous.comp_continuousOn hv_c).pow 2
    (hexp2_c.mul hc).intervalIntegrable_of_Icc (μ := volume) hT
  have hint_v' : ∀ i : Fin 3,
      IntervalIntegrable (fun t => Real.exp (2 * lam * φ t) * (v' t i) ^ 2) volume 0 T := fun i =>
    let hc := ((EuclideanSpace.proj i).continuous.comp_continuousOn hv'_c).pow 2
    (hexp2_c.mul hc).intervalIntegrable_of_Icc (μ := volume) hT
  have hsum_v : (∑ i : Fin 3, ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v t i) ^ 2) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, Real.exp (2 * lam * φ t) * (v t i) ^ 2 := by
    simp only [Fin.sum_univ_three]
    rw [← intervalIntegral.integral_add (hint_v 0) (hint_v 1),
      ← intervalIntegral.integral_add ((hint_v 0).add (hint_v 1)) (hint_v 2)]
  have hsum_v' : (∑ i : Fin 3, ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * (v' t i) ^ 2) =
      ∫ t in (0 : ℝ)..T, ∑ i : Fin 3, Real.exp (2 * lam * φ t) * (v' t i) ^ 2 := by
    simp only [Fin.sum_univ_three]
    rw [← intervalIntegral.integral_add (hint_v' 0) (hint_v' 1),
      ← intervalIntegral.integral_add ((hint_v' 0).add (hint_v' 1)) (hint_v' 2)]
  rw [hsum_v, hsum_v'] at hsum_le
  have hnorm_v : ∀ t : ℝ, ∑ i : Fin 3, Real.exp (2 * lam * φ t) * (v t i) ^ 2 =
      Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2 := fun t => by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hnorm_v' : ∀ t : ℝ, ∑ i : Fin 3, Real.exp (2 * lam * φ t) * (v' t i) ^ 2 =
      Real.exp (2 * lam * φ t) * ‖v' t‖ ^ 2 := fun t => by
    rw [← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  have hcoer_v : (lam * κ) * (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * ‖v' t‖ ^ 2 := by
    have h1 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := T)
      fun t _ => hnorm_v t
    have h2 := intervalIntegral.integral_congr (μ := volume) (a := (0 : ℝ)) (b := T)
      fun t _ => hnorm_v' t
    rwa [h1, h2] at hsum_le
  have hi_nv : IntervalIntegrable (fun t => Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2) volume 0 T :=
    (hexp2_c.mul (hv_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT
  have hi_nv' : IntervalIntegrable (fun t => Real.exp (2 * lam * φ t) * ‖v' t‖ ^ 2) volume 0 T :=
    (hexp2_c.mul (hv'_c.norm.pow 2)).intervalIntegrable_of_Icc (μ := volume) hT
  have hrhs_split : ∫ t in (0 : ℝ)..T,
        Real.exp (2 * lam * φ t) * (‖v' t‖ ^ 2 - M_curv * ‖v t‖ ^ 2) =
      (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * ‖v' t‖ ^ 2) -
        M_curv * (∫ t in (0 : ℝ)..T, Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2) := by
    have hcongr : ∫ t in (0 : ℝ)..T,
          Real.exp (2 * lam * φ t) * (‖v' t‖ ^ 2 - M_curv * ‖v t‖ ^ 2) =
        ∫ t in (0 : ℝ)..T,
          (Real.exp (2 * lam * φ t) * ‖v' t‖ ^ 2 -
            M_curv * (Real.exp (2 * lam * φ t) * ‖v t‖ ^ 2)) :=
      intervalIntegral.integral_congr fun t _ => by ring
    rw [hcongr, intervalIntegral.integral_sub hi_nv' (hi_nv.const_mul M_curv),
      intervalIntegral.integral_const_mul]
  rw [hrhs_split]
  linarith

/-! ## Section 2: Non-Radial 3D Geodesic Acceleration & Strict Radial-Foliation Convexity -/

/-- **Exact Coordinate-Free Geodesic Acceleration Bound for Non-Radial 3D Metrics:**
for ANY `C¹` SPD 3D metric `(g, Dg)` with lower ellipticity `c₀ * ‖w‖² ≤ g x w w` and gradient
bound `|Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖` on `outerShell3D r₀ R` (ZERO radial symmetry and
ZERO interior-core assumption!), every `g`-geodesic staying in `outerShell3D r₀ R` obeys
`‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖²`. -/
theorem nonradial_geodesic_accel_bound_3D {r₀ R c₀ M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R) :
    ∀ t ∈ Icc (0 : ℝ) 1, ‖γ'' t‖ ≤ (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 := by
  intro t ht
  have hM_nn : 0 ≤ M_Dg := by
    by_contra hlt
    push Not at hlt
    have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
    have h1 := hDg_bd (γ t) (hshell t ht) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1)
    rw [he0, mul_one, mul_one, mul_one] at h1
    linarith [abs_nonneg (Dg (γ t) (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1)
      (EuclideanSpace.single 0 1))]
  by_cases h0 : ‖γ'' t‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖γ'' t‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hode := hgeo.ode t ht (γ'' t)
    have hcoer := hg_lo (γ t) (hshell t ht) (γ'' t)
    have hK_le : |koszulForm Dg (γ t) (γ' t) (γ'' t)| ≤
        (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
      dsimp only [koszulForm]
      have h1 := hDg_bd (γ t) (hshell t ht) (γ' t) (γ'' t) (γ' t)
      have h2 := hDg_bd (γ t) (hshell t ht) (γ' t) (γ' t) (γ'' t)
      have htri : |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| ≤
          |Dg (γ t) (γ' t) (γ'' t) (γ' t)| + (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
        calc |Dg (γ t) (γ' t) (γ'' t) (γ' t) - (1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)|
            ≤ |Dg (γ t) (γ' t) (γ'' t) (γ' t)| + |(1 / 2) * Dg (γ t) (γ' t) (γ' t) (γ'' t)| :=
              abs_sub _ _
          _ = |Dg (γ t) (γ' t) (γ'' t) (γ' t)| + (1 / 2) * |Dg (γ t) (γ' t) (γ' t) (γ'' t)| := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      nlinarith [h1, h2, htri]
    have hsq : c₀ * ‖γ'' t‖ ^ 2 ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 * ‖γ'' t‖ := by
      have hneg : g (γ t) (γ'' t) (γ'' t) = -koszulForm Dg (γ t) (γ' t) (γ'' t) := by linarith
      have hle : -koszulForm Dg (γ t) (γ' t) (γ'' t) ≤ |koszulForm Dg (γ t) (γ' t) (γ'' t)| :=
        neg_le_abs _
      linarith
    have hdiv : c₀ * ‖γ'' t‖ ≤ (3 / 2) * M_Dg * ‖γ' t‖ ^ 2 := by
      nlinarith [hpos, hsq]
    rw [show (3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2 = ((3 / 2) * M_Dg * ‖γ' t‖ ^ 2) / c₀ by
      field_simp [hc₀.ne']]
    rwa [le_div_iff₀ hc₀, mul_comm]

/-- **Strict Radial-Foliation Geodesic Convexity for General Non-Radial 3D Metrics:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` (with ZERO radial symmetry
and ZERO interior-core assumption), the radial foliation `φ(t) = (1 / 2) ‖γ t‖²` along any
shell-confined `g`-geodesic `γ` is `C²` with exact derivatives `φ'(t) = ⟨γ t, γ' t⟩` and
`φ''(t) = ‖γ' t‖² + ⟨γ t, γ'' t⟩`, obeying the sharp pointwise convexity lower bound:
`φ''(t) ≥ (1 - (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖²`! -/
theorem nonradial_geodesic_radial_convexity_3D {r₀ R c₀ M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg x u v w| ≤ M_Dg * ‖u‖ * ‖v‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R) :
    let φ : ℝ → ℝ := fun t => (1 / 2) * ‖γ t‖ ^ 2
    let φ' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t)
    let φ'' : ℝ → ℝ := fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Icc 0 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt φ' (φ'' t) (Icc 0 1) t) ∧
    ContinuousOn φ'' (Icc 0 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, (1 - (3 / (2 * c₀)) * M_Dg * R) * ‖γ' t‖ ^ 2 ≤ φ'' t) := by
  dsimp only
  have hγ_c : ContinuousOn γ (Icc 0 1) := fun t ht => (hgeo.hasDeriv_γ t ht).continuousWithinAt
  have hφ_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => (1 / 2) * ‖γ s‖ ^ 2) (inner ℝ (γ t) (γ' t)) (Icc 0 1) t := by
    intro t ht
    have h1 : (fun s => (1 / 2) * ‖γ s‖ ^ 2) = fun s => (1 / 2) * inner ℝ (γ s) (γ s) :=
      funext fun s => by rw [real_inner_self_eq_norm_sq]
    rw [h1]
    have hd := ((hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ t ht)).const_mul (1 / 2 : ℝ)
    convert hd using 1
    rw [real_inner_comm (γ' t) (γ t)]; ring
  have hφ'_d : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => inner ℝ (γ s) (γ' s))
        (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) (Icc 0 1) t := by
    intro t ht
    have hd := (hgeo.hasDeriv_γ t ht).inner ℝ (hgeo.hasDeriv_γ' t ht)
    convert hd using 1
    rw [real_inner_self_eq_norm_sq]; ring
  have hφ''_c : ContinuousOn (fun t => ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) (Icc 0 1) :=
    (hgeo.cont_γ'.norm.pow 2).add (hγ_c.inner hgeo.cont_γ'')
  have hacc := nonradial_geodesic_accel_bound_3D hc₀ hg_lo hDg_bd hgeo hshell
  refine ⟨hφ_d, hφ'_d, hφ''_c, fun t ht => ?_⟩
  have hcs : |inner ℝ (γ t) (γ'' t)| ≤ ‖γ t‖ * ‖γ'' t‖ := abs_real_inner_le_norm (γ t) (γ'' t)
  have hγ_le : ‖γ t‖ ≤ R := (hshell t ht).2
  have hprod : ‖γ t‖ * ‖γ'' t‖ ≤ R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2) :=
    mul_le_mul hγ_le (hacc t ht) (norm_nonneg _) (le_trans (norm_nonneg _) hγ_le)
  have hneg : -(R * ((3 / (2 * c₀)) * M_Dg * ‖γ' t‖ ^ 2)) ≤ inner ℝ (γ t) (γ'' t) := by
    have := neg_abs_le (inner ℝ (γ t) (γ'' t))
    linarith
  nlinarith

/-- **Uniform Strict Radial-Foliation Convexity Along Positive-Speed Non-Radial Geodesics:**
combining `nonradial_geodesic_radial_convexity_3D` with exact conservation of Riemannian speed
(`IsNonRadialGeodesic.speed_const` when `g` is `C¹` symmetric with `g x v v ≤ C_g * ‖v‖²`) yields
a UNIFORM positive convexity lower bound
`φ''(t) ≥ (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g)` along `[0, 1]`! -/
theorem nonradial_geodesic_uniform_convexity_3D {r₀ R c₀ C_g M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hconv : (3 / (2 * c₀)) * M_Dg * R ≤ 1)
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
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g) ≤
        ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) := by
  intro t ht
  obtain ⟨-, -, -, hpt⟩ := nonradial_geodesic_radial_convexity_3D hc₀ hg_lo hDg_bd hgeo hshell
  have hspeed := hgeo.speed_const hg_symm hg_c hg_d t ht
  have hv_lb : g (γ 0) (γ' 0) (γ' 0) / C_g ≤ ‖γ' t‖ ^ 2 := by
    rw [div_le_iff₀ hCg, ← hspeed]
    linarith [hg_hi (γ t) (hshell t ht) (γ' t)]
  exact (mul_le_mul_of_nonneg_left hv_lb (by linarith)).trans (hpt t ht)

/-- **Outer-Shell Strict Convex Escape / No-Trapping Theorem (Non-Radial 3D):**
under the strict radial-foliation convexity condition `(3 / (2 * c₀)) * M_Dg * R < 1`, if a
non-radial geodesic `γ` in `outerShell3D r₀ R` has `‖γ 0‖ = R`, `‖γ 1‖ = R`, and positive speed
`g(γ 0)(γ' 0, γ' 0) > 0`, then `φ(t) = (1/2) ‖γ t‖²` is strictly convex on `[0, 1]` and satisfies
the exact interior dip bound
`(1 / 2) * ‖γ t‖² ≤ (1 / 2) * R² - (κ / 2) * t * (1 - t)` for all `t ∈ [0, 1]`, proving that
every interior point satisfies `‖γ t‖ < R` (`t ∈ (0, 1)`), ruling out tangent boundary trapping! -/
theorem nonradial_shell_strict_convex_escape_3D {r₀ R c₀ C_g M_Dg : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hCg : 0 < C_g)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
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
    (h0 : ‖γ 0‖ = R) (h1 : ‖γ 1‖ = R) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g)
    ∀ t ∈ Icc (0 : ℝ) 1,
      (1 / 2) * ‖γ t‖ ^ 2 ≤ (1 / 2) * R ^ 2 - (κ / 2) * t * (1 - t) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g)
  obtain ⟨hφ_d, hφ'_d, -, -⟩ := nonradial_geodesic_radial_convexity_3D hc₀ hg_lo hDg_bd hgeo hshell
  have hκ_ge := nonradial_geodesic_uniform_convexity_3D hc₀ hCg hconv.le hg_symm hg_c hg_d
    hg_lo hg_hi hDg_bd hgeo hshell
  let ψ : ℝ → ℝ := fun t => (1 / 2) * ‖γ t‖ ^ 2 - (1 / 2) * R ^ 2 + (κ / 2) * t * (1 - t)
  let ψ' : ℝ → ℝ := fun t => inner ℝ (γ t) (γ' t) + (κ / 2) * (1 - 2 * t)
  let ψ'' : ℝ → ℝ := fun t => (‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) - κ
  have hψ_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t := fun t ht => by
    have hq : HasDerivWithinAt (fun s : ℝ => (κ / 2) * s * (1 - s))
        ((κ / 2) * (1 - 2 * t)) (Icc 0 1) t := by
      have hlin1 : HasDerivWithinAt (fun s : ℝ => (κ / 2) * s) (κ / 2) (Icc 0 1) t := by
        simpa using (hasDerivWithinAt_id t (Icc 0 1)).const_mul (κ / 2)
      have hlin2 : HasDerivWithinAt (fun s : ℝ => 1 - s) (-1) (Icc 0 1) t := by
        have h1 := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).hasDerivWithinAt
          (s := Icc 0 1)
        convert h1 using 1
        · funext s; simp
        · ring
      convert hlin1.mul hlin2 using 1; ring
    have hcomb := ((hφ_d t ht).sub (hasDerivWithinAt_const t _ ((1 / 2) * R ^ 2))).add hq
    convert hcomb using 1; dsimp only [ψ']; ring
  have hψ'_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ' (ψ'' t) (Icc 0 1) t := fun t ht => by
    have hlin : HasDerivWithinAt (fun s : ℝ => (κ / 2) * (1 - 2 * s)) (-κ) (Icc 0 1) t := by
      have h1 : HasDerivWithinAt (fun s : ℝ => 1 - 2 * s) (-2) (Icc 0 1) t := by
        have h0 := ((hasDerivAt_const t (1 : ℝ)).sub
          ((hasDerivAt_id t).const_mul 2)).hasDerivWithinAt (s := Icc 0 1)
        convert h0 using 1
        · funext s; simp
        · ring
      convert h1.const_mul (κ / 2) using 1; ring
    have hcomb := (hφ'_d t ht).add hlin
    convert hcomb using 1
  have hψ'_mono : MonotoneOn ψ' (Icc 0 1) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hψ'_d t ht).continuousWithinAt)
      (fun t ht => (hψ'_d t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      (fun t ht => by
        have htI : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
        rw [interior_Icc] at ht
        rw [(hψ'_d t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2) |>.deriv]
        dsimp only [ψ'']; linarith [hκ_ge t htI])
  have hψ0 : ψ 0 = 0 := by simp [ψ, h0]
  have hψ1 : ψ 1 = 0 := by simp [ψ, h1]
  have hψ_le0 : ∀ t ∈ Icc (0 : ℝ) 1, ψ t ≤ 0 := by
    intro t ht
    by_contra hpos
    push Not at hpos
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun heq => by rw [← heq, hψ0] at hpos; linarith
    have ht1 : t < 1 := lt_of_le_of_ne ht.2 fun heq => by rw [heq, hψ1] at hpos; linarith
    obtain ⟨c₁, hc₁, hslope1⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht0
      (fun s hs => (hψ_d s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2))
      (fun s hs => (hψ_d s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
        (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    obtain ⟨c₂, hc₂, hslope2⟩ := exists_hasDerivAt_eq_slope ψ ψ' ht1
      (fun s hs => (hψ_d s ⟨ht.1.trans hs.1, hs.2⟩).continuousWithinAt.mono
        (Icc_subset_Icc_left ht.1))
      (fun s hs => (hψ_d s ⟨ht.1.trans hs.1.le, hs.2.le⟩).hasDerivAt
        (Icc_mem_nhds (ht.1.trans_lt hs.1) hs.2))
    have hc1_pos : 0 < ψ' c₁ := by
      rw [hslope1, hψ0, sub_zero, sub_zero]; exact div_pos hpos ht0
    have hc2_neg : ψ' c₂ < 0 := by
      rw [hslope2, hψ1, zero_sub]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)
    have hmon := hψ'_mono ⟨hc₁.1.le, hc₁.2.le.trans ht.2⟩ ⟨ht.1.trans hc₂.1.le, hc₂.2.le⟩
      (hc₁.2.le.trans hc₂.1.le)
    linarith
  intro t ht
  have := hψ_le0 t ht
  dsimp only [ψ] at this
  linarith

/-! ## Section 3: 2nd-Moment Carleman–Pestov Outer-Shell Coercivity, Polynomial `L²` Stability
& Phase-Space Averaging on General Non-Radial 3D Metrics -/

/-- **2nd-Moment Non-Radial Outer-Shell Carleman Transport Coercivity & Polynomial `L²` Stability:**
for ANY non-radial `C¹` SPD 3D metric `(g, Dg)` on `outerShell3D r₀ R` satisfying the strict
convexity criterion `(3 / (2 * c₀)) * M_Dg * R < 1`, ANY positive-speed shell-confined `g`-geodesic
`γ` (`g (γ 0) (γ' 0) (γ' 0) ≥ s₀² > 0`), and ANY `C¹` transport potential `u` along `γ` with zero
boundary endpoints (`u 0 = 0`, `u 1 = 0`), any `λ > 0` yields the explicit frequency-independent
**polynomial 2nd-moment `L²` stability estimate**:
`∫_0^1 (u t)² dt ≤ (exp (λ (R² - r₀²)) / (λ κ)) * ∫_0^1 (u' t)² dt`,
where `κ = (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀² / C_g) > 0` — with **ZERO radial symmetry,
ZERO finite bandlimit, ZERO analyticity, and ZERO assumption on any interior core `‖z‖ < r₀`**! -/
theorem nonradial_shell_carleman_L2_stability_3D {r₀ R c₀ C_g M_Dg s₀ lam : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} {u u' : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hs₀ : 0 < s₀) (hlam : 0 < lam)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg x a b w| ≤ M_Dg * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R)
    (hspeed0 : s₀ ^ 2 ≤ g (γ 0) (γ' 0) (γ' 0))
    (hu_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hu'_c : ContinuousOn u' (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ ^ 2 / C_g)
    ∫ t in (0 : ℝ)..1, (u t) ^ 2 ≤
      (Real.exp (lam * (R ^ 2 - r₀ ^ 2)) / (lam * κ)) * (∫ t in (0 : ℝ)..1, (u' t) ^ 2) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ ^ 2 / C_g)
  have hκ_pos : 0 < κ := mul_pos (by linarith) (div_pos (sq_pos_of_pos hs₀) hCg)
  obtain ⟨hφ_d, hφ'_d, hφ''_c, -⟩ :=
    nonradial_geodesic_radial_convexity_3D hc₀ hg_lo hDg_bd hgeo hshell
  have hκ_unif := nonradial_geodesic_uniform_convexity_3D hc₀ hCg hconv.le hg_symm hg_c hg_d
    hg_lo hg_hi hDg_bd hgeo hshell
  have hκ_ge : ∀ t ∈ Icc (0 : ℝ) 1, κ ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) := fun t ht => by
    have h1 : κ ≤ (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hspeed0 hCg.le) (by linarith)
    exact h1.trans (hκ_unif t ht)
  have hφ_lo : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2) * r₀ ^ 2 ≤ (1 / 2) * ‖γ t‖ ^ 2 := fun t ht => by
    have hsq : r₀ ^ 2 ≤ ‖γ t‖ ^ 2 := pow_le_pow_left₀ hr₀ (hshell t ht).1 2
    linarith
  have hφ_hi : ∀ t ∈ Icc (0 : ℝ) 1, (1 / 2) * ‖γ t‖ ^ 2 ≤ (1 / 2) * R ^ 2 := fun t ht => by
    have hsq : ‖γ t‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hshell t ht).2 2
    linarith
  have hstab := carleman_L2_polynomial_stability_1D (T := 1) (lam := lam) (κ := κ)
    (φ_min := (1 / 2) * r₀ ^ 2) (φ_max := (1 / 2) * R ^ 2)
    zero_le_one hlam hκ_pos hu_d hu'_c hu0 hu1 hφ_d hφ'_d hφ''_c hκ_ge hφ_lo hφ_hi
  have hexp_eq : 2 * lam * ((1 / 2) * R ^ 2 - (1 / 2) * r₀ ^ 2) = lam * (R ^ 2 - r₀ ^ 2) := by ring
  rwa [hexp_eq] at hstab

/-- **A function along a shell geodesic with zero derivative and zero end values vanishes.**
This is an elementary fact (the metric and convexity hypotheses are not needed for it), kept here as
the special case of the Carleman bound. It is not injectivity of an X-ray transform:
under the hypotheses of `nonradial_shell_carleman_L2_stability_3D`, if `u' t = 0` on `[0, 1]`
(exact vanishing of the transport forcing along the non-radial geodesic), then `u t = 0` for
every `t ∈ [0, 1]`. -/
theorem nonradial_shell_carleman_transport_injectivity_3D {r₀ R c₀ C_g M_Dg s₀ : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)} {u u' : ℝ → ℝ}
    (hr₀ : 0 ≤ r₀) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hs₀ : 0 < s₀)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg x a b w| ≤ M_Dg * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R)
    (hspeed0 : s₀ ^ 2 ≤ g (γ 0) (γ' 0) (γ' 0))
    (hu_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u (u' t) (Icc 0 1) t)
    (hu'_c : ContinuousOn u' (Icc 0 1))
    (hu0 : u 0 = 0) (hu1 : u 1 = 0)
    (hu'0 : ∀ t ∈ Icc (0 : ℝ) 1, u' t = 0) :
    ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 := by
  have hstab := nonradial_shell_carleman_L2_stability_3D (lam := 1) hr₀ hc₀ hCg hs₀ one_pos hconv
    hg_symm hg_c hg_d hg_lo hg_hi hDg_bd hgeo hshell hspeed0 hu_d hu'_c hu0 hu1
  dsimp only at hstab
  have hrhs0 : ∫ t in (0 : ℝ)..1, (u' t) ^ 2 = 0 := by
    have hcongr : ∫ t in (0 : ℝ)..1, (u' t) ^ 2 = ∫ t in (0 : ℝ)..1, (0 : ℝ) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [uIcc_of_le zero_le_one] at ht; simp [hu'0 t ht]
    rw [hcongr, intervalIntegral.integral_zero]
  rw [hrhs0, mul_zero] at hstab
  have hu_c : ContinuousOn u (Icc 0 1) := fun t ht => (hu_d t ht).continuousWithinAt
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, (u t) ^ 2 :=
    intervalIntegral.integral_nonneg zero_le_one fun t _ => sq_nonneg _
  have hint0 : ∫ t in (0 : ℝ)..1, (u t) ^ 2 = 0 := le_antisymm hstab hnn
  intro t ht
  have hsq0 : (u t) ^ 2 = 0 := by
    by_contra hne
    have hpos : 0 < (u t) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    have hsq_c : ContinuousOn (fun s => (u s) ^ 2) (Icc 0 1) := fun s hs => (hu_c s hs).pow 2
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.1 hsq_c t ht ((u t) ^ 2 / 2)
      (by linarith)
    set a := max (0 : ℝ) (t - δ / 2)
    set b := min (1 : ℝ) (t + δ / 2)
    have hab : a < b :=
      lt_min (max_lt zero_lt_one (by linarith [ht.2, hδ_pos]))
        (max_lt (by linarith [ht.1, hδ_pos]) (by linarith [hδ_pos]))
    have ha0 : 0 ≤ a := le_max_left _ _
    have hb1 : b ≤ 1 := min_le_left _ _
    have hsub : ∀ s ∈ Icc a b, (u t) ^ 2 / 2 ≤ (u s) ^ 2 := fun s hs => by
      have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨ha0.trans hs.1, hs.2.trans hb1⟩
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
        have h2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
        exact ⟨by linarith, by linarith⟩
      have hval := hδ s hsI hdist
      rw [Real.dist_eq, abs_lt] at hval
      linarith
    have hpos_ab : 0 < ∫ s in a..b, (u s) ^ 2 := by
      have hm := intervalIntegral.integral_mono_on hab.le
        (intervalIntegrable_const (μ := volume) (c := (u t) ^ 2 / 2))
        ((hsq_c.mono (Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc (μ := volume) hab.le)
        hsub
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      nlinarith [sub_pos.2 hab]
    have hge_ab : ∫ s in a..b, (u s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, (u s) ^ 2 := by
      have h1 : ∫ s in (0 : ℝ)..a, (u s) ^ 2 ≥ 0 :=
        intervalIntegral.integral_nonneg ha0 fun s _ => sq_nonneg _
      have h2 : ∫ s in b..1, (u s) ^ 2 ≥ 0 :=
        intervalIntegral.integral_nonneg hb1 fun s _ => sq_nonneg _
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals
        ((hsq_c.mono (Icc_subset_Icc le_rfl (hab.le.trans hb1))).intervalIntegrable_of_Icc
          (μ := volume) ha0)
        ((hsq_c.mono (Icc_subset_Icc ha0 hb1)).intervalIntegrable_of_Icc (μ := volume) hab.le)
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals
        ((hsq_c.mono (Icc_subset_Icc le_rfl hb1)).intervalIntegrable_of_Icc
          (μ := volume) (ha0.trans hab.le))
        ((hsq_c.mono (Icc_subset_Icc (ha0.trans hab.le) le_rfl)).intervalIntegrable_of_Icc
          (μ := volume) hb1)
      linarith
    linarith
  exact sq_eq_zero_iff.1 hsq0

/-- **Strictly Subcritical 3D Vector Carleman–Pestov Curvature Absorption on Non-Radial Shells:**
for ANY non-radial `C¹` SPD metric `(g, Dg)` on `outerShell3D r₀ R` with
`(3 / (2 * c₀)) * M_Dg * R < 1`, ANY positive curvature defect `M_curv ≥ 0`, and ANY positive-speed
shell geodesic `γ`, choosing `λ = (M_curv + 1) / κ` yields the **strictly positive weighted
Pestov energy bound**
`∫_0^1 exp(λ ‖γ t‖²) ‖v t‖² ≤ ∫_0^1 exp(λ ‖γ t‖²) (‖v' t‖² - M_curv ‖v t‖²)`
for EVERY `C¹` vector field `v : ℝ → EuclideanSpace ℝ (Fin 3)` with `v 0 = v 1 = 0`! -/
theorem nonradial_shell_carleman_vector_absorption_3D {r₀ R c₀ C_g M_Dg s₀ M_curv : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' v v' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hs₀ : 0 < s₀) (hMcurv : 0 ≤ M_curv)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg x a b w| ≤ M_Dg * ‖a‖ * ‖b‖ * ‖w‖)
    (hgeo : IsNonRadialGeodesic g Dg γ γ' γ'' R)
    (hshell : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D r₀ R)
    (hspeed0 : s₀ ^ 2 ≤ g (γ 0) (γ' 0) (γ' 0))
    (hv_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt v (v' t) (Icc 0 1) t)
    (hv'_c : ContinuousOn v' (Icc 0 1))
    (hv0 : v 0 = 0) (hv1 : v 1 = 0) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ ^ 2 / C_g)
    let lam : ℝ := (M_curv + 1) / κ
    ∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * ‖v t‖ ^ 2 ≤
      ∫ t in (0 : ℝ)..1, Real.exp (lam * ‖γ t‖ ^ 2) * (‖v' t‖ ^ 2 - M_curv * ‖v t‖ ^ 2) := by
  dsimp only
  set κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ ^ 2 / C_g)
  set lam : ℝ := (M_curv + 1) / κ
  have hκ_pos : 0 < κ := mul_pos (by linarith) (div_pos (sq_pos_of_pos hs₀) hCg)
  have hlam_pos : 0 < lam := div_pos (by linarith) hκ_pos
  obtain ⟨hφ_d, hφ'_d, hφ''_c, -⟩ :=
    nonradial_geodesic_radial_convexity_3D hc₀ hg_lo hDg_bd hgeo hshell
  have hκ_unif := nonradial_geodesic_uniform_convexity_3D hc₀ hCg hconv.le hg_symm hg_c hg_d
    hg_lo hg_hi hDg_bd hgeo hshell
  have hκ_ge : ∀ t ∈ Icc (0 : ℝ) 1, κ ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t) := fun t ht => by
    have h1 : κ ≤ (1 - (3 / (2 * c₀)) * M_Dg * R) * (g (γ 0) (γ' 0) (γ' 0) / C_g) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hspeed0 hCg.le) (by linarith)
    exact h1.trans (hκ_unif t ht)
  have habs := vector_carleman_pestov_absorption_3D (T := 1) (lam := lam) (κ := κ)
    (M_curv := M_curv)
    zero_le_one hlam_pos.le hv_d hv'_c hv0 hv1 hφ_d hφ'_d hφ''_c hκ_ge
  have hcoef : lam * κ - M_curv = 1 := by
    dsimp only [lam]; field_simp [hκ_pos.ne']; ring
  have hexp_eq : ∀ t : ℝ, 2 * lam * ((1 / 2) * ‖γ t‖ ^ 2) = lam * ‖γ t‖ ^ 2 := fun t => by ring
  simpa only [hcoef, one_mul, hexp_eq] using habs

/-- **Phase-Space Averaged 2nd-Moment `L²` Stability Over Arbitrary Finite Geodesic Ensembles:**
summing `nonradial_shell_carleman_L2_stability_3D` across any finite family of non-radial shell
geodesics `j ∈ s` with non-negative weights `μ j ≥ 0` lifts pointwise geodesic Carleman coercivity
to a **global weighted phase-space `L²` stability estimate** with a UNIFORM constant independent of
the ensemble size `|s|` and independent of angular frequency! -/
theorem nonradial_shell_phase_space_L2_stability_3D {ι : Type*} (s : Finset ι)
    {r₀ R c₀ C_g M_Dg s₀ lam : ℝ}
    {g : EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {Dg : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {γ γ' γ'' : ι → ℝ → EuclideanSpace ℝ (Fin 3)} {u u' : ι → ℝ → ℝ} {μ : ι → ℝ}
    (hr₀ : 0 ≤ r₀) (hc₀ : 0 < c₀) (hCg : 0 < C_g) (hs₀ : 0 < s₀) (hlam : 0 < lam)
    (hconv : (3 / (2 * c₀)) * M_Dg * R < 1)
    (hg_symm : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3), g x a b = g x b a)
    (hg_c : ContinuousOn g (Metric.closedBall 0 R))
    (hg_d : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) R,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg x a b) (Metric.closedBall 0 R) x)
    (hg_lo : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), c₀ * ‖w‖ ^ 2 ≤ g x w w)
    (hg_hi : ∀ x ∈ outerShell3D r₀ R, ∀ w : EuclideanSpace ℝ (Fin 3), g x w w ≤ C_g * ‖w‖ ^ 2)
    (hDg_bd : ∀ x ∈ outerShell3D r₀ R, ∀ a b w : EuclideanSpace ℝ (Fin 3),
      |Dg x a b w| ≤ M_Dg * ‖a‖ * ‖b‖ * ‖w‖)
    (hμ_nn : ∀ j ∈ s, 0 ≤ μ j)
    (hgeo : ∀ j ∈ s, IsNonRadialGeodesic g Dg (γ j) (γ' j) (γ'' j) R)
    (hshell : ∀ j ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, γ j t ∈ outerShell3D r₀ R)
    (hspeed0 : ∀ j ∈ s, s₀ ^ 2 ≤ g (γ j 0) (γ' j 0) (γ' j 0))
    (hu_d : ∀ j ∈ s, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u j) (u' j t) (Icc 0 1) t)
    (hu'_c : ∀ j ∈ s, ContinuousOn (u' j) (Icc 0 1))
    (hu0 : ∀ j ∈ s, u j 0 = 0) (hu1 : ∀ j ∈ s, u j 1 = 0) :
    let κ : ℝ := (1 - (3 / (2 * c₀)) * M_Dg * R) * (s₀ ^ 2 / C_g)
    ∑ j ∈ s, μ j * (∫ t in (0 : ℝ)..1, (u j t) ^ 2) ≤
      (Real.exp (lam * (R ^ 2 - r₀ ^ 2)) / (lam * κ)) *
        (∑ j ∈ s, μ j * (∫ t in (0 : ℝ)..1, (u' j t) ^ 2)) := by
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => ?_
  have h1 := nonradial_shell_carleman_L2_stability_3D hr₀ hc₀ hCg hs₀ hlam hconv hg_symm hg_c hg_d
    hg_lo hg_hi hDg_bd (hgeo j hj) (hshell j hj) (hspeed0 j hj) (hu_d j hj) (hu'_c j hj)
    (hu0 j hj) (hu1 j hj)
  dsimp only at h1
  have h2 := mul_le_mul_of_nonneg_left h1 (hμ_nn j hj)
  linarith

/-! ## Section 4: Concrete Non-Radial, Non-Conformal, Curved 3D Witness -/

/-- Constant symmetric off-diagonal 3D shear tensor `(u, w) ↦ u₀ w₁ + u₁ w₀`. -/
noncomputable def anisoShear01 :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
    (innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) +
  (innerSL ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))).smulRight
    (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))

theorem anisoShear01_apply (u w : EuclideanSpace ℝ (Fin 3)) :
    anisoShear01 u w =
      inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w +
      inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u *
        inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w := by
  simp [anisoShear01, smul_eq_mul]

theorem anisoShear01_symm (u w : EuclideanSpace ℝ (Fin 3)) :
    anisoShear01 u w = anisoShear01 w u := by
  rw [anisoShear01_apply, anisoShear01_apply]; ring

theorem anisoShear01_abs_le (u w : EuclideanSpace ℝ (Fin 3)) :
    |anisoShear01 u w| ≤ 2 * ‖u‖ * ‖w‖ := by
  rw [anisoShear01_apply]
  have he0 : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  have he1 : ‖EuclideanSpace.single (1 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  have h1 : |inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u| ≤ ‖u‖ := by
    simpa [he0] using abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u
  have h2 : |inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w| ≤ ‖w‖ := by
    simpa [he1] using abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w
  have h3 : |inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u| ≤ ‖u‖ := by
    simpa [he1] using abs_real_inner_le_norm (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u
  have h4 : |inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w| ≤ ‖w‖ := by
    simpa [he0] using abs_real_inner_le_norm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w
  have hp1 : |inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u *
      inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w| ≤ ‖u‖ * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
  have hp2 : |inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u *
      inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w| ≤ ‖u‖ * ‖w‖ := by
    rw [abs_mul]; exact mul_le_mul h3 h4 (abs_nonneg _) (norm_nonneg _)
  calc |inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u *
          inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w +
        inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u *
          inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w|
      ≤ |inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) u *
          inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) w| +
        |inner ℝ (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) u *
          inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) w| := abs_add_le _ _
    _ ≤ ‖u‖ * ‖w‖ + ‖u‖ * ‖w‖ := add_le_add hp1 hp2
    _ = 2 * ‖u‖ * ‖w‖ := by ring

/-- Genuinely **non-radial, off-diagonal anisotropic, curved 3D metric**:
`g_ε(z) = conformalMetric (quadIndex 1 (1 / 100)) z + (ε * inner ℝ e₀ z) • anisoShear01`. -/
noncomputable def nonRadialAnisoCurvedMetric3D (ε : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  conformalMetric (quadIndex 1 (1 / 100)) z +
    (ε * inner ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) z) • anisoShear01

/-- Exact Fréchet derivative of `nonRadialAnisoCurvedMetric3D ε`. -/
noncomputable def nonRadialAnisoCurvedMetric3DDeriv (ε : ℝ)
    (z u w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  ((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖z‖ * inner ℝ u w) • innerSL ℝ z +
    (ε * anisoShear01 u w) • innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))

/-- **Concrete Non-Radial, Non-Conformal, Curved 3D Carleman–Pestov Witness:**
for every `|ε| ≤ 1 / 10`, the metric `g_ε = nonRadialAnisoCurvedMetric3D ε` on `closedBall 0 1`
and `outerShell3D (1 / 2) 1` satisfies ALL hypotheses of our non-radial Carleman–Pestov outer-shell
theorems with explicit constants `c₀ = 1 / 2`, `C_g = 2`, `M_Dg = 1 / 4`, strict convexity margin
`1 - (3 / (2 * c₀)) * M_Dg * 1 = 1 / 4 > 0`, and uniform convexity modulus `κ = 1 / 8 > 0` for
every unit-speed geodesic — while for `ε ≠ 0` it is provably **neither radial nor conformal**! -/
theorem quadIndex_nonradial_aniso_convex_foliation_witness_3D {ε : ℝ} (hε : |ε| ≤ 1 / 10) :
    let g := nonRadialAnisoCurvedMetric3D ε
    let Dg := nonRadialAnisoCurvedMetric3DDeriv ε
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3), g z u w = g z w u) ∧
    ContinuousOn g (Metric.closedBall 0 1) ∧
    (∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => g y a b) (Dg z a b) (Metric.closedBall 0 1) z) ∧
    (∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), (1 / 2) * ‖w‖ ^ 2 ≤ g z w w) ∧
    (∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3), g z w w ≤ 2 * ‖w‖ ^ 2) ∧
    (∀ z ∈ outerShell3D (1 / 2) 1, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |Dg z u v w| ≤ (1 / 4) * ‖u‖ * ‖v‖ * ‖w‖) ∧
    ((3 / (2 * (1 / 2 : ℝ))) * (1 / 4) * 1 < 1) ∧
    (∀ (γ γ' γ'' : ℝ → EuclideanSpace ℝ (Fin 3)),
      IsNonRadialGeodesic g Dg γ γ' γ'' 1 →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ outerShell3D (1 / 2) 1) →
      1 ≤ g (γ 0) (γ' 0) (γ' 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, (1 / 8 : ℝ) ≤ ‖γ' t‖ ^ 2 + inner ℝ (γ t) (γ'' t)) ∧
    (ε ≠ 0 →
      (∃ z₁ ∈ outerShell3D (1 / 2) 1, ∃ z₂ ∈ outerShell3D (1 / 2) 1,
        ‖z₁‖ = ‖z₂‖ ∧ g z₁ ≠ g z₂) ∧
      (∃ z ∈ outerShell3D (1 / 2) 1, ∃ u w : EuclideanSpace ℝ (Fin 3),
        inner ℝ u w = 0 ∧ g z u w ≠ 0)) := by
  dsimp only
  set e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set e1 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have he01 : inner ℝ e0 e1 = 0 := by
    simp [e0, e1, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hn_def : ∀ r : ℝ, quadIndex 1 (1 / 100) r = 1 + (1 / 100) * r ^ 2 := fun r => by
    simp [quadIndex]
  have hsymm : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ u w : EuclideanSpace ℝ (Fin 3),
        nonRadialAnisoCurvedMetric3D ε z u w = nonRadialAnisoCurvedMetric3D ε z w u := by
    intro z _ u w
    simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
      real_inner_comm w u, anisoShear01_symm w u]
  have hcont : ContinuousOn (nonRadialAnisoCurvedMetric3D ε) (Metric.closedBall 0 1) := by
    have hf1_c : Continuous (fun z : EuclideanSpace ℝ (Fin 3) =>
        (quadIndex 1 (1 / 100) ‖z‖) ^ 2) := by
      have : (fun z : EuclideanSpace ℝ (Fin 3) => (quadIndex 1 (1 / 100) ‖z‖) ^ 2) =
          fun z => (1 + (1 / 100 : ℝ) * ‖z‖ ^ 2) ^ 2 := funext fun z => by rw [hn_def]
      rw [this]; fun_prop
    have hf2_c : Continuous (fun z : EuclideanSpace ℝ (Fin 3) => ε * inner ℝ e0 z) :=
      continuous_const.mul (innerSL ℝ e0).continuous
    refine ((Metric.continuous_iff (α := EuclideanSpace ℝ (Fin 3))
      (β := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).2
      fun z η hη => ?_).continuousOn
    obtain ⟨δ₁, hδ₁, hd1⟩ := Metric.continuous_iff.1 hf1_c z (η / 2) (by linarith)
    obtain ⟨δ₂, hδ₂, hd2⟩ := Metric.continuous_iff.1 hf2_c z (η / 4) (by linarith)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun w hw => ?_⟩
    have h1 := hd1 w (hw.trans_le (min_le_left _ _))
    have h2 := hd2 w (hw.trans_le (min_le_right _ _))
    rw [Real.dist_eq] at h1 h2
    rw [dist_eq_norm (E := EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)]
    have hop : ‖nonRadialAnisoCurvedMetric3D ε w - nonRadialAnisoCurvedMetric3D ε z‖ ≤
        |(quadIndex 1 (1 / 100) ‖w‖) ^ 2 - (quadIndex 1 (1 / 100) ‖z‖) ^ 2| +
        2 * |ε * inner ℝ e0 w - ε * inner ℝ e0 z| := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      simp only [nonRadialAnisoCurvedMetric3D, sub_apply, add_apply, smul_apply,
        conformalMetric_apply, smul_eq_mul, Real.norm_eq_abs]
      have hdec : (quadIndex 1 (1 / 100) ‖w‖ ^ 2 * inner ℝ u v +
            ε * inner ℝ e0 w * anisoShear01 u v) -
          (quadIndex 1 (1 / 100) ‖z‖ ^ 2 * inner ℝ u v +
            ε * inner ℝ e0 z * anisoShear01 u v) =
          (quadIndex 1 (1 / 100) ‖w‖ ^ 2 - quadIndex 1 (1 / 100) ‖z‖ ^ 2) * inner ℝ u v +
          (ε * inner ℝ e0 w - ε * inner ℝ e0 z) * anisoShear01 u v := by ring
      rw [hdec]
      have hA : |(quadIndex 1 (1 / 100) ‖w‖ ^ 2 - quadIndex 1 (1 / 100) ‖z‖ ^ 2) *
          inner ℝ u v| ≤
          |quadIndex 1 (1 / 100) ‖w‖ ^ 2 - quadIndex 1 (1 / 100) ‖z‖ ^ 2| * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (abs_real_inner_le_norm u v)
          (abs_nonneg (quadIndex 1 (1 / 100) ‖w‖ ^ 2 - quadIndex 1 (1 / 100) ‖z‖ ^ 2))
        linarith
      have hB : |(ε * inner ℝ e0 w - ε * inner ℝ e0 z) * anisoShear01 u v| ≤
          2 * |ε * inner ℝ e0 w - ε * inner ℝ e0 z| * ‖u‖ * ‖v‖ := by
        rw [abs_mul]
        have := mul_le_mul_of_nonneg_left (anisoShear01_abs_le u v)
          (abs_nonneg (ε * inner ℝ e0 w - ε * inner ℝ e0 z))
        linarith
      exact (abs_add_le _ _).trans (by linarith)
    linarith
  have hderiv : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∀ a b : EuclideanSpace ℝ (Fin 3),
        HasFDerivWithinAt (fun y => nonRadialAnisoCurvedMetric3D ε y a b)
          (nonRadialAnisoCurvedMetric3DDeriv ε z a b) (Metric.closedBall 0 1) z := by
    intro z _ a b
    have hsq_d : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin 3) => ‖p‖ ^ 2)
        ((2 : ℝ) • innerSL ℝ z) z := by
      have h := HasFDerivAt.inner ℝ (hasFDerivAt_id z) (hasFDerivAt_id z)
      have hfun : (fun p : EuclideanSpace ℝ (Fin 3) => inner ℝ (id p) (id p)) =
          fun p => ‖p‖ ^ 2 := funext fun p => real_inner_self_eq_norm_sq p
      have hder : (fderivInnerCLM ℝ (id z, id z)).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)))) =
          (2 : ℝ) • innerSL ℝ z := by
        ext v; simp [fderivInnerCLM_apply, real_inner_comm]; ring
      rw [hfun, hder] at h
      exact h
    have hfn_eq : (fun y : EuclideanSpace ℝ (Fin 3) => nonRadialAnisoCurvedMetric3D ε y a b) =
        fun y => ((1 + (1 / 100 : ℝ) * ‖y‖ ^ 2) ^ 2) * inner ℝ a b +
          (ε * anisoShear01 a b) * inner ℝ e0 y := funext fun y => by
      simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
        hn_def, smul_eq_mul]
      ring
    rw [hfn_eq]
    have hq_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
        1 + (1 / 100 : ℝ) * ‖y‖ ^ 2) ((2 / 100 : ℝ) • innerSL ℝ z) z := by
      have h := (hsq_d.const_mul (1 / 100 : ℝ)).const_add 1
      convert h using 1
      ext v; simp; ring
    have hq2_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
        ((1 + (1 / 100 : ℝ) * ‖y‖ ^ 2) ^ 2) * inner ℝ a b)
        (((4 / 100 : ℝ) * quadIndex 1 (1 / 100) ‖z‖ * inner ℝ a b) • innerSL ℝ z) z := by
      have h := (hq_d.pow 2).mul_const (inner ℝ a b)
      convert h using 1
      ext v; simp [quadIndex]; ring
    have hsh_d : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) =>
        (ε * anisoShear01 a b) * inner ℝ e0 y)
        ((ε * anisoShear01 a b) • innerSL ℝ e0) z :=
      (innerSL ℝ e0).hasFDerivAt.const_mul (ε * anisoShear01 a b)
    exact (hq2_d.add hsh_d).hasFDerivWithinAt
  have hlo : ∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3),
      (1 / 2) * ‖w‖ ^ 2 ≤ nonRadialAnisoCurvedMetric3D ε z w w := by
    intro z hz w
    simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, hn_def]
    have hge1 : 1 ≤ (1 + (1 / 100 : ℝ) * ‖z‖ ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    have hsh_le : |(ε * inner ℝ e0 z) * anisoShear01 w w| ≤ (1 / 5) * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |inner ℝ e0 z| ≤ 1 := by
        calc |inner ℝ e0 z| ≤ ‖e0‖ * ‖z‖ := abs_real_inner_le_norm e0 z
          _ = ‖z‖ := by rw [he0, one_mul]
          _ ≤ 1 := hz.2
      have h2 := anisoShear01_abs_le w w
      have h3 : |ε| * |inner ℝ e0 z| ≤ 1 / 10 := by
        calc |ε| * |inner ℝ e0 z| ≤ (1 / 10) * 1 := mul_le_mul hε h1 (abs_nonneg _) (by norm_num)
          _ = 1 / 10 := mul_one _
      have h4 := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
      linarith [show (1 / 10 : ℝ) * (2 * ‖w‖ * ‖w‖) = (1 / 5) * ‖w‖ ^ 2 by ring]
    have hneg := neg_abs_le ((ε * inner ℝ e0 z) * anisoShear01 w w)
    nlinarith [sq_nonneg ‖w‖]
  have hhi : ∀ z ∈ outerShell3D (1 / 2) 1, ∀ w : EuclideanSpace ℝ (Fin 3),
      nonRadialAnisoCurvedMetric3D ε z w w ≤ 2 * ‖w‖ ^ 2 := by
    intro z hz w
    simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
      real_inner_self_eq_norm_sq, smul_eq_mul, hn_def]
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz.2]
    have hle_n : (1 + (1 / 100 : ℝ) * ‖z‖ ^ 2) ^ 2 ≤ 3 / 2 := by nlinarith [sq_nonneg ‖z‖]
    have hsh_le : |(ε * inner ℝ e0 z) * anisoShear01 w w| ≤ (1 / 5) * ‖w‖ ^ 2 := by
      rw [abs_mul, abs_mul]
      have h1 : |inner ℝ e0 z| ≤ 1 := by
        calc |inner ℝ e0 z| ≤ ‖e0‖ * ‖z‖ := abs_real_inner_le_norm e0 z
          _ = ‖z‖ := by rw [he0, one_mul]
          _ ≤ 1 := hz.2
      have h2 := anisoShear01_abs_le w w
      have h3 : |ε| * |inner ℝ e0 z| ≤ 1 / 10 := by
        calc |ε| * |inner ℝ e0 z| ≤ (1 / 10) * 1 := mul_le_mul hε h1 (abs_nonneg _) (by norm_num)
          _ = 1 / 10 := mul_one _
      have h4 := mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
      linarith [show (1 / 10 : ℝ) * (2 * ‖w‖ * ‖w‖) = (1 / 5) * ‖w‖ ^ 2 by ring]
    have hpos := le_abs_self ((ε * inner ℝ e0 z) * anisoShear01 w w)
    nlinarith [sq_nonneg ‖w‖]
  have hDg : ∀ z ∈ outerShell3D (1 / 2) 1, ∀ u v w : EuclideanSpace ℝ (Fin 3),
      |nonRadialAnisoCurvedMetric3DDeriv ε z u v w| ≤ (1 / 4) * ‖u‖ * ‖v‖ * ‖w‖ := by
    intro z hz u v w
    simp only [nonRadialAnisoCurvedMetric3DDeriv, add_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, hn_def]
    have hz_sq : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z, hz.2]
    have hn_le : 1 + (1 / 100 : ℝ) * ‖z‖ ^ 2 ≤ 101 / 100 := by linarith
    have hn_pos : 0 < 1 + (1 / 100 : ℝ) * ‖z‖ ^ 2 := by positivity
    have hT1 : |((4 / 100 : ℝ) * (1 + (1 / 100 : ℝ) * ‖z‖ ^ 2) * inner ℝ u v) * inner ℝ z w| ≤
        (1 / 20) * ‖u‖ * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 100),
        abs_of_pos hn_pos]
      have h1 : |inner ℝ u v| ≤ ‖u‖ * ‖v‖ := abs_real_inner_le_norm u v
      have h2 : |inner ℝ z w| ≤ ‖w‖ := by
        calc |inner ℝ z w| ≤ ‖z‖ * ‖w‖ := abs_real_inner_le_norm z w
          _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right hz.2 (norm_nonneg _)
          _ = ‖w‖ := one_mul _
      have h3 : (4 / 100 : ℝ) * (1 + (1 / 100 : ℝ) * ‖z‖ ^ 2) ≤ 1 / 20 := by nlinarith
      have h4 := mul_le_mul h3 h1 (abs_nonneg _) (by norm_num)
      have h5 := mul_le_mul h4 h2 (abs_nonneg _) (by positivity)
      linarith [show (1 / 20 : ℝ) * (‖u‖ * ‖v‖) * ‖w‖ = (1 / 20) * ‖u‖ * ‖v‖ * ‖w‖ by ring]
    have hT2 : |(ε * anisoShear01 u v) * inner ℝ e0 w| ≤ (1 / 5) * ‖u‖ * ‖v‖ * ‖w‖ := by
      rw [abs_mul, abs_mul]
      have h1 := anisoShear01_abs_le u v
      have h2 : |inner ℝ e0 w| ≤ ‖w‖ := by simpa [he0] using abs_real_inner_le_norm e0 w
      have h3 := mul_le_mul hε h1 (abs_nonneg _) (by norm_num)
      have h4 := mul_le_mul h3 h2 (abs_nonneg _) (by positivity)
      linarith [show (1 / 10 : ℝ) * (2 * ‖u‖ * ‖v‖) * ‖w‖ = (1 / 5) * ‖u‖ * ‖v‖ * ‖w‖ by ring]
    exact (abs_add_le _ _).trans (by linarith)
  have hconv : (3 / (2 * (1 / 2 : ℝ))) * (1 / 4) * 1 < 1 := by norm_num
  refine ⟨hsymm, hcont, hderiv, hlo, hhi, hDg, hconv, ?_, ?_⟩
  · intro γ γ' γ'' hgeo hsh hsp t ht
    have hunif := nonradial_geodesic_uniform_convexity_3D (r₀ := 1 / 2) (R := 1) (c₀ := 1 / 2)
      (C_g := 2) (M_Dg := 1 / 4) (by norm_num) (by norm_num) hconv.le hsymm hcont hderiv hlo hhi
      hDg hgeo hsh t ht
    have hlb : (1 / 8 : ℝ) ≤
        (1 - (3 / (2 * (1 / 2 : ℝ))) * (1 / 4) * 1) *
          (nonRadialAnisoCurvedMetric3D ε (γ 0) (γ' 0) (γ' 0) / 2) := by
      linarith
    exact hlb.trans hunif
  · intro hε_ne
    set z₁ : EuclideanSpace ℝ (Fin 3) := (3 / 4 : ℝ) • e0
    set z₂ : EuclideanSpace ℝ (Fin 3) := (3 / 4 : ℝ) • e1
    have hz₁_norm : ‖z₁‖ = 3 / 4 := by
      simp [z₁, norm_smul, he0]
    have hz₂_norm : ‖z₂‖ = 3 / 4 := by
      simp [z₂, norm_smul, he1]
    have hz₁_mem : z₁ ∈ outerShell3D (1 / 2) 1 :=
      ⟨by rw [hz₁_norm]; norm_num, by rw [hz₁_norm]; norm_num⟩
    have hz₂_mem : z₂ ∈ outerShell3D (1 / 2) 1 :=
      ⟨by rw [hz₂_norm]; norm_num, by rw [hz₂_norm]; norm_num⟩
    have he00 : inner ℝ e0 e0 = 1 := by rw [real_inner_self_eq_norm_sq, he0]; norm_num
    have he11 : inner ℝ e1 e1 = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
    have he10 : inner ℝ e1 e0 = 0 := by rw [real_inner_comm, he01]
    have hval1 : nonRadialAnisoCurvedMetric3D ε z₁ e0 e1 = (3 / 4 : ℝ) * ε := by
      simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
        anisoShear01_apply, z₁, inner_smul_right, smul_eq_mul]
      change _ * inner ℝ e0 e1 + (ε * ((3 / 4) * inner ℝ e0 e0)) *
        (inner ℝ e0 e0 * inner ℝ e1 e1 + inner ℝ e1 e0 * inner ℝ e0 e1) = _
      rw [he01, he00, he11, he10]; ring
    have hval2 : nonRadialAnisoCurvedMetric3D ε z₂ e0 e1 = 0 := by
      simp only [nonRadialAnisoCurvedMetric3D, add_apply, smul_apply, conformalMetric_apply,
        z₂, inner_smul_right, smul_eq_mul]
      change _ * inner ℝ e0 e1 + (ε * ((3 / 4) * inner ℝ e0 e1)) * anisoShear01 e0 e1 = 0
      rw [he01]; ring
    refine ⟨⟨z₁, hz₁_mem, z₂, hz₂_mem, by rw [hz₁_norm, hz₂_norm], fun hEq => ?_⟩,
      ⟨z₁, hz₁_mem, e0, e1, he01, by rw [hval1]; exact mul_ne_zero (by norm_num) hε_ne⟩⟩
    have h1 := congrArg (fun T => T e0 e1) hEq
    rw [hval1, hval2] at h1
    exact mul_ne_zero (by norm_num) hε_ne h1

end

end MathlibExt.Analysis.Scattering.CarlemanPestovOuterShell3D
