/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapInvExp3D
public import MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D

/-!
# Tests for `ThinCapInvExp3D` (thin-cap route, piece `A2`)

* Smoke tests: the cubic lemmas fire on `t ↦ t³`; `exists_a2_data` fires on the Euclidean
  geodesic family (copied from the `GeodesicExpMapKernelSplit3D` tests) at `x₁ = 0`.
* Negative control: `t ↦ t²` is not cubic at `0`, so the cubic hypothesis is a real restriction
  (its second derivative is `2 ≠ 0`).
* Axiom guards for every theorem of the module.
-/

open Set Metric
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.ThinCapInvExp3D

open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ## The Euclidean geodesic family

Copied from `MathlibExtTest/Analysis/Scattering/GeodesicExpMapKernelSplit3D.lean`, which is not a
`module` and so cannot be imported here. -/

/-- The Euclidean metric, as a constant metric field. -/
noncomputable def euclid : E3 → E3 →L[ℝ] E3 →L[ℝ] ℝ := fun _ => conformalMetric (fun _ => 1) 0

lemma euclid_coercive (x : E3) : IsCoercive (euclid x) :=
  ⟨1, one_pos, fun u => by
    simp [euclid, conformalMetric_apply, sq]⟩

set_option maxSynthPendingDepth 2 in
lemma christoffel_euclid (x v : E3) : christoffel euclid (metricDeriv euclid) x v = 0 := by
  rw [christoffel_metricDeriv_eq (euclid_coercive x)]
  have : fderiv ℝ euclid x = 0 := fderiv_const_apply _
  simp [koszulLin, this]

/-- The Euclidean geodesic family `t ↦ (x + t v, v)` on launch data in `ball 0 1`, times in
`(-2, 2)`. -/
lemma euclid_family : IsGeodesicFamily euclid univ (closedBall 0 4) (closedBall 0 3) 1 2
    (fun q t => (q.1 + t • q.2, q.2)) (ball 0 1) where
  isOpen_W := isOpen_univ
  contDiffOn_g := contDiff_const.contDiffOn
  coercive x _ := euclid_coercive x
  isCompact_C := isCompact_closedBall 0 4
  C_subset _ _ := ⟨trivial, trivial⟩
  δ_pos := one_pos
  ball_subset z hz := by
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall, dist_zero_right] at hz
    rw [dist_zero_right]; linarith
  isOpen_P := isOpen_ball
  init q _ := by simp
  deriv q _ s _ := by
    have h1 : HasDerivAt (fun t : ℝ => q.1 + t • q.2) q.2 s := by
      simpa using ((hasDerivAt_id s).smul_const q.2).const_add q.1
    have := h1.prodMk (hasDerivAt_const s q.2)
    simpa [geodesicField, christoffel_euclid] using this
  mem q hq s hs := by
    have hq' : ‖q‖ < 1 := by simpa using hq
    have h1 : ‖q.1‖ ≤ ‖q‖ := norm_fst_le q
    have h2 : ‖q.2‖ ≤ ‖q‖ := norm_snd_le q
    have hs' : |s| ≤ 2 := abs_le.2 ⟨hs.1.le, hs.2.le⟩
    rw [mem_closedBall, dist_zero_right]
    refine norm_prod_le_iff.2 ⟨?_, by linarith⟩
    calc ‖q.1 + s • q.2‖ ≤ ‖q.1‖ + |s| * ‖q.2‖ := by
          simpa [norm_smul] using norm_add_le q.1 (s • q.2)
      _ ≤ 3 := by nlinarith [abs_nonneg s, norm_nonneg q.2]
  one_lt := one_lt_two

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
