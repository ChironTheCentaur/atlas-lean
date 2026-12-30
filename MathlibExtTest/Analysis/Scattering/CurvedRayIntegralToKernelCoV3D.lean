/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D
import MathlibExtTest.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# Tests for `CurvedRayIntegralToKernelCoV3D` (`BR-11a-4`)

The split with the change of variables fires on the Euclidean family with the bounded weight
`cos t`. Polar coordinates give `∫_{B_1} 1 = ∫_{S²} ∫_0^1 t² dt dω`. Negative control: without the
radial density `t²`, the sphere-ray integral of `1` over `(0, 1)` is `3 |B_1|`, not `|B_1|`, so
the weight `|w|⁻²` of the kernel cannot be dropped. Axiom guards.
-/

open MeasureTheory Set Metric Filter Topology
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The bounded weight `W(z, ω, t) = cos t`. -/
noncomputable def cosWeight : E3 × E3 × ℝ → ℝ := fun x => Real.cos x.2.2

/-- The split and the change of variables fire on the Euclidean family with weight `cos t`. -/
example : ∃ V : Set (E3 × E3), IsOpen V ∧ ((0 : E3), (0 : E3)) ∈ V ∧ ∃ ψ : E3 × E3 → E3,
    ∃ ρ > 0, ∀ z ∈ ball (0 : E3) ρ, ∀ f : E3 → ℝ, Measurable f → (∃ m, ∀ y, |f y| ≤ m) →
      ∫ ω : sphere (0 : E3) 1, (∫ t in Ioo 0 ρ, cosWeight (z, (ω : E3), t) *
          f (expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, t • ω)))
        ∂(volume : Measure E3).toSphere =
      ∫ y in (fun w => expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) '' ball 0 ρ,
        curvedKernel euclid (fun q t => (q.1 + t • q.2, q.2)) cosWeight ψ (z, y) * f y := by
  obtain ⟨V, hV, h0, ψ, -, -, -, -, -, -, -, -, -, ρ, hρ, h⟩ :=
    exists_curvedKernel_split_cov euclid_family (z₀ := 0) (by simp) (W := cosWeight) (B := 1)
      (fun ω _ => by unfold cosWeight; fun_prop) (by unfold cosWeight; fun_prop)
      (fun x => Real.abs_cos_le_one _)
  exact ⟨V, hV, h0, ψ, ρ, hρ, fun z hz f hf hb => (h z hz).2 f hf hb⟩

/-- Polar coordinates fire on the indicator of the unit ball. -/
example : ∫ x, (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) x =
    ∫ ω : sphere (0 : E3) 1, (∫ t in Ioi (0 : ℝ),
      t ^ 2 * (ball (0 : E3) 1).indicator (fun _ => (1 : ℝ)) (t • (ω : E3)))
      ∂(volume : Measure E3).toSphere :=
  integral_eq_integral_sphere_Ioi
    ((integrable_indicator_iff measurableSet_ball).2 (integrableOn_const measure_ball_lt_top.ne))

/-! ## Negative control: the radial density is load-bearing -/

/-- Without the density `t²`, the sphere-ray integral of `1` is `3 |B_1|`. -/
theorem sphere_ray_one_eq :
    ∫ _ : sphere (0 : E3) 1, (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ)) ∂(volume : Measure E3).toSphere =
      3 * (volume : Measure E3).real (ball 0 1) := by
  simp [integral_const, Measure.toSphere_real_apply_univ, finrank_euclideanSpace]

/-- ... which is not `|B_1| = ∫_{B_1} 1`. -/
example : ∫ _ : sphere (0 : E3) 1, (∫ _ in Ioo (0 : ℝ) 1, (1 : ℝ))
      ∂(volume : Measure E3).toSphere ≠ ∫ _ in ball (0 : E3) 1, (1 : ℝ) := by
  rw [sphere_ray_one_eq, setIntegral_const, smul_eq_mul, mul_one]
  have : 0 < (volume : Measure E3).real (ball 0 1) :=
    by rw [measureReal_def]
       exact ENNReal.toReal_pos (measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  intro h; linarith

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_eq_integral_sphere_Ioi' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_eq_integral_sphere_Ioi

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_ball_eq_integral_sphere_Ioo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_ball_eq_integral_sphere_Ioo

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.integral_sphere_ray_eq_curvedKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphere_ray_eq_curvedKernel

/--
info: 'MathlibExt.Analysis.Scattering.CurvedRayIntegralToKernelCoV3D.exists_curvedKernel_split_cov' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_curvedKernel_split_cov
