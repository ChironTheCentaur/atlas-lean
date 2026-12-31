/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
import MathlibExt.Analysis.Scattering.ThinCapInvExp3D
import MathlibExtTest.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# Tests for `ThinCapInvExp3D` (thin-cap route, piece `A2`)

* Smoke tests: the cubic lemmas fire on `t ↦ t³`; `exists_a2_data` fires on the Euclidean
  geodesic family of the `GeodesicExpMapKernelSplit3D` tests at `x₁ = 0`.
* Negative control: `t ↦ t²` is not cubic at `0`, so the cubic hypothesis is a real restriction
  (its second derivative is `2 ≠ 0`).
* Axiom guards for every theorem of the module.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapInvExp3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## Smoke tests -/

lemma cube_bound : ∀ y ∈ ball (0 : ℝ) 1, ‖y ^ 3‖ ≤ 1 * ‖y - 0‖ ^ 3 := fun y _ => by
  simp [norm_pow]

/-- `t ↦ t³` has zero second derivative at `0`. -/
example : fderiv ℝ (fderiv ℝ (fun y : ℝ => y ^ 3)) 0 = 0 :=
  fderiv_fderiv_eq_zero_of_cubic (by fun_prop) zero_le_one one_pos cube_bound

/-- and zero first derivative. -/
example : HasFDerivAt (fun y : ℝ => y ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 :=
  (hasFDerivAt_zero_of_cubic zero_le_one one_pos cube_bound).2

/-- `exists_a2_data` fires on the Euclidean family at `x₁ = 0`. -/
example : ∃ (ψ : E3 × E3 → E3) (ρ₁ CJ : ℝ), 0 < ρ₁ ∧ 0 ≤ CJ ∧ SmallInvExp 0 ψ ∧
    AmpBounds 0 ρ₁ CJ 1
      (fun p => (expJac euclid (fun q t => (q.1 + t • q.2, q.2)) (p.1, ψ p))⁻¹) ∧
    (∀ z ∈ ball (0 : E3) ρ₁, ∀ w ∈ ball (0 : E3) ρ₁,
      (z, w) ∈ ball (0 : E3 × E3) 1 ∧
      0 < expJac euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w) ∧
      ψ (z, expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, w)) = w) ∧
    ∀ z ∈ ball (0 : E3) ρ₁, ∀ y ∈ ball (0 : E3) ρ₁, (z, ψ (z, y)) ∈ ball (0 : E3 × E3) 1 ∧
      expMap euclid (fun q t => (q.1 + t • q.2, q.2)) (z, ψ (z, y)) = y :=
  exists_a2_data euclid_family (by simp) (fderiv_const_apply _)

/-! ## Negative control -/

/-- **The cubic hypothesis is a real restriction**: `t²` admits no bound `t² ≤ c |t|³` on any
ball around `0`. -/
example : ¬ ∃ c r : ℝ, 0 < r ∧ ∀ y ∈ ball (0 : ℝ) r, ‖y ^ 2‖ ≤ c * ‖y - 0‖ ^ 3 := by
  rintro ⟨c, r, hr, h⟩
  set y := min (r / 2) (1 / (2 * (|c| + 1)))
  have hy : 0 < y := lt_min (by positivity) (by positivity)
  have hyr : y ∈ ball (0 : ℝ) r := by
    rw [mem_ball, dist_zero_right, Real.norm_of_nonneg hy.le]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h1 := h y hyr
  simp only [sub_zero, norm_pow, Real.norm_of_nonneg hy.le] at h1
  have hyc : y * (|c| + 1) ≤ 1 / 2 := by
    have := min_le_right (r / 2) (1 / (2 * (|c| + 1)))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have : y ^ 2 ≤ |c| * y ^ 3 := h1.trans (by gcongr; exact le_abs_self c)
  nlinarith [abs_nonneg c, pow_pos hy 2, pow_pos hy 3]

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.hasFDerivAt_zero_of_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_zero_of_cubic

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.fderiv_fderiv_eq_zero_of_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_fderiv_eq_zero_of_cubic

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.exists_christoffel_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_christoffel_cubic

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.exists_expG_cubic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_expG_cubic

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.exists_expG_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_expG_small

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.mem_ball_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_ball_pair

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.exists_inv_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_inv_small

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.exists_a2_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_a2_data

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapInvExp3D.a2_of_familyNearRest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms a2_of_familyNearRest
