/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D
public import MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

/-! # Bridge: the conformal volume inequality for `g₁ = (1 + f) g₀`

The conformal volume results of `CurvedHerglotzConformalVolume3D` are stated for `g₁ = c² g₀` with
the boundary distance `confBdryDist n R c` and the volume `confVolume n R c`. The non-radial
conformal series writes the same metric as `conformalPerturbMetric n f = (1 + f) g₀`, with the
boundary distance `riemBdryDist` and the volume `riemVol3D λ R = ∫_{‖x‖≤R} (√λ)³`. This file
identifies the two for `c = √(1 + f)` and `λ = (1 + f) n²`.

## Main results

* `riemBdryDist_conformalPerturbMetric`: `riemBdryDist (conformalPerturbMetric n f) R x y =
  confBdryDist n R √(1 + f) x y`, for `n ≥ 0` on `[0, R]` and `1 + f ≥ 0` on the ball.
* `confVolume_sqrt_eq_riemVol3D`: `confVolume n R √(1 + f) = riemVol3D ((1 + f) n²) R`, and
  `confVolume_one_eq_riemVol3D`: `confVolume n R 1 = riemVol3D (n²) R`.
* `conformalPerturb_riemVol3D_ge`: if `d_{g₁} ≥ d_{g₀}` on boundary pairs, then
  `riemVol3D (n²) R ≤ riemVol3D ((1 + f) n²) R`.
* `conformalPerturb_eq_zero_of_riemVol3D_le`: if in addition
  `riemVol3D ((1 + f) n²) R ≤ riemVol3D (n²) R`, then `f ≡ 0` on the closed ball.

## What it does not claim

This is NOT boundary rigidity. The equality case keeps its EQUAL-VOLUME HYPOTHESIS, now in the
`riemVol3D` form in which the Santaló comparison of B2d-santalo states its conclusion; discharging
it from `d_{g₁} = d_{g₀}` needs that comparison's hypotheses (Santaló exit-time representations of
both unit coballs on a common boundary set, equal exit times), which are not proved here.
`g₀` is radial and simple, and the space is `ℝ³`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D

open MeasureTheory Set Real
open MathlibExt.Analysis.Scattering.HerglotzRadialBoundaryRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzGeodesicXRayRigidity3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalSliceArea3D
  MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolume3D
  MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
  MathlibExt.Analysis.Scattering.NonRadialConformalGeodesicShooting3D
  MathlibExt.Analysis.Scattering.NonRadialConformalLiouvilleSantalo3D

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem riemLen_conformalPerturbMetric {n : ℝ → ℝ} {R : ℝ} {f : V → ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (hf : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z)
    (κ : AdmissibleRadialCurve R x y) :
    riemLen (conformalPerturbMetric n f) κ.γ κ.γ' =
      geodesicXRayIntegral n (fun z => √(1 + f z)) κ.γ κ.γ' := by
  refine intervalIntegral.integral_congr fun t ht => ?_
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
  have hb := κ.in_ball t ht'
  have hn0 : 0 ≤ n ‖κ.γ t‖ := hnn ‖κ.γ t‖ ⟨norm_nonneg _, hb⟩
  have hf0 : 0 ≤ 1 + f (κ.γ t) := hf _ (mem_closedBall_zero_iff.2 hb)
  simp only
  rw [conformalPerturbMetric_apply, real_inner_self_eq_norm_sq,
    show (1 + f (κ.γ t)) * n ‖κ.γ t‖ ^ 2 * ‖κ.γ' t‖ ^ 2 =
      (1 + f (κ.γ t)) * (n ‖κ.γ t‖ * ‖κ.γ' t‖) ^ 2 by ring,
    Real.sqrt_mul hf0, Real.sqrt_sq (mul_nonneg hn0 (norm_nonneg _))]
  ring

/-- The boundary distance of `(1 + f) g₀` is the conformal boundary distance of `√(1 + f)`. -/
theorem riemBdryDist_conformalPerturbMetric {n : ℝ → ℝ} {R : ℝ} {f : V → ℝ} {x y : V}
    (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) (hf : ∀ z ∈ Metric.closedBall (0 : V) R, 0 ≤ 1 + f z) :
    riemBdryDist (conformalPerturbMetric n f) R x y =
      confBdryDist n R (fun z => √(1 + f z)) x y := by
  simp only [riemBdryDist, confBdryDist]
  congr 1
  ext L
  constructor <;> rintro ⟨κ, rfl⟩
  · exact ⟨κ, (riemLen_conformalPerturbMetric hnn hf κ).symm⟩
  · exact ⟨κ, riemLen_conformalPerturbMetric hnn hf κ⟩

/-- The volume of `(1 + f) g₀` in the two notations. -/
theorem confVolume_sqrt_eq_riemVol3D {n : ℝ → ℝ} {R : ℝ} (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r)
    {f : E3 → ℝ} (hf : ∀ z ∈ Metric.closedBall (0 : E3) R, 0 ≤ 1 + f z) :
    confVolume n R (fun z => √(1 + f z)) = riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R := by
  rw [confVolume_eq_integral_sqrt hnn (fun z => Real.sqrt_nonneg _), riemVol3D]
  refine setIntegral_congr_fun measurableSet_closedBall fun z hz => ?_
  rw [Real.sq_sqrt (hf z hz)]

theorem confVolume_one_eq_riemVol3D {n : ℝ → ℝ} {R : ℝ} (hnn : ∀ r ∈ Icc 0 R, 0 ≤ n r) :
    confVolume n R (fun _ => 1) = riemVol3D (fun z => n ‖z‖ ^ 2) R := by
  rw [confVolume_eq_integral_sqrt hnn (fun _ => zero_le_one), riemVol3D]
  simp only [one_pow, one_mul]

/-- **Volume inequality for `g₁ = (1 + f) g₀`.** -/
theorem conformalPerturb_riemVol3D_ge {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {f : E3 → ℝ} (hfc : Continuous f)
    (hf : ∀ z ∈ Metric.closedBall (0 : E3) R, 0 ≤ 1 + f z)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ riemBdryDist (conformalPerturbMetric n f) R x y) :
    riemVol3D (fun z => n ‖z‖ ^ 2) R ≤ riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  rw [← confVolume_one_eq_riemVol3D hnn, ← confVolume_sqrt_eq_riemVol3D hnn hf]
  exact conformal_volume_ge hR h (by fun_prop) (fun z => Real.sqrt_nonneg _)
    fun x hx y hy => (hd x hx y hy).trans_eq (riemBdryDist_conformalPerturbMetric hnn hf)

/-- **Equality case for `g₁ = (1 + f) g₀`, under the equal-volume hypothesis** in the `riemVol3D`
form. -/
theorem conformalPerturb_eq_zero_of_riemVol3D_le {n : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (h : IsSimpleHerglotzRadial n R) {f : E3 → ℝ} (hfc : Continuous f)
    (hf : ∀ z ∈ Metric.closedBall (0 : E3) R, 0 ≤ 1 + f z)
    (hd : ∀ x ∈ Metric.sphere (0 : E3) R, ∀ y ∈ Metric.sphere (0 : E3) R,
      radialBdryDist n R x y ≤ riemBdryDist (conformalPerturbMetric n f) R x y)
    (hvol : riemVol3D (fun z => (1 + f z) * n ‖z‖ ^ 2) R ≤ riemVol3D (fun z => n ‖z‖ ^ 2) R) :
    ∀ z ∈ Metric.closedBall (0 : E3) R, f z = 0 := by
  have hnn := index_nonneg_of_strictMono hR h.cont (h.strictMono hR)
  rw [← confVolume_one_eq_riemVol3D hnn, ← confVolume_sqrt_eq_riemVol3D hnn hf] at hvol
  have h1 := conformal_eq_one_of_volume_le hR h (by fun_prop) (fun z => Real.sqrt_nonneg _)
    (fun x hx y hy => (hd x hx y hy).trans_eq (riemBdryDist_conformalPerturbMetric hnn hf)) hvol
  intro z hz
  have := h1 z hz
  have hs := Real.sq_sqrt (hf z hz)
  rw [this] at hs
  linarith

end MathlibExt.Analysis.Scattering.CurvedHerglotzConformalVolumeBridge3D
