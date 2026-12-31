/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExitTimeChart3D

/-!
# Tests for `ExitTimeChart3D` (nonlinear rigidity, wiring 2)

* Non-vacuity: the Euclidean metric on the unit sphere meets every hypothesis (`NormalExpSetting`
  and tangent convexity, its Christoffel symbol being `0`), and the instance's `Uq` is nonempty,
  so `ExitTimeHyp` really holds on a nonempty region.
* The Taylor tool on a cubic.
* A negative control: the tangent convexity hypothesis is strict and load-bearing (it fails for
  `v = 0`, which is why the base band has `0 < ν₁`).
* The audit of axioms.
-/

open Set Metric
open scoped ContDiff
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.ExitTimeChart3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.ExitTimeChart3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
def euclid : Metric3 := fun _ => innerSL ℝ

lemma euclid_apply (x u w : E3) : euclid x u w = inner ℝ u w := innerSL_apply_apply _ _ _

lemma euclid_lower (x v : E3) : 1 * ‖v‖ ^ 2 ≤ euclid x v v := by
  rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

lemma euclid_symm (x u w : E3) : euclid x u w = euclid x w u := by
  rw [euclid_apply, euclid_apply, real_inner_comm]

/-- The Euclidean metric meets `NormalExpSetting` on the unit sphere with `ρ = 1/4`, `V = 1`. -/
theorem euclid_setting : NormalExpSetting euclid 1 (1 / 4) 1 where
  ρ_pos := by norm_num
  three_ρ_lt := by norm_num
  smooth := contDiff_const
  nhd := ⟨univ, isOpen_univ, subset_univ _, fun x _ =>
    ⟨isCoercive_of_lower one_pos (euclid_lower x), euclid_symm x⟩⟩
  speed := fun p hp => by
    have hp0 : p ≠ 0 := by rintro rfl; simp at hp
    have h1 := inwardUnitMetricNormal3D_unit one_pos (euclid_symm p) (euclid_lower p) hp0
    have h2 := euclid_lower p (inwardUnitMetricNormal3D euclid p)
    rw [h1] at h2
    nlinarith [norm_nonneg (inwardUnitMetricNormal3D euclid p)]

/-- The Euclidean Christoffel symbol vanishes. -/
lemma christoffel_euclid (z v : E3) : christoffel euclid (metricDeriv euclid) z v = 0 := by
  have h0 : fderiv ℝ euclid z = 0 := by
    change fderiv ℝ (fun _ : E3 => innerSL ℝ) z = 0
    exact fderiv_const_apply _
  have hk : ∀ w, koszulForm (metricDeriv euclid) z v w = 0 := fun w => by
    simp [koszulForm, metricDeriv_apply, h0]
  have hs := christoffel_metricDeriv_spec' (g := euclid)
    (isCoercive_of_lower one_pos (euclid_lower z)) v (christoffel euclid (metricDeriv euclid) z v)
  rw [hk, add_zero, euclid_apply, real_inner_self_eq_norm_sq] at hs
  exact norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hs)

/-- Tangent convexity of the Euclidean unit sphere. -/
lemma euclid_conv : ∀ z v : E3, ‖z‖ = 1 → v ≠ 0 → inner ℝ z v = 0 →
    0 < ‖v‖ ^ 2 + inner ℝ z (christoffel euclid (metricDeriv euclid) z v) := by
  intro z v _ hv _
  rw [christoffel_euclid, inner_zero_right, add_zero]
  exact pow_pos (norm_pos_iff.2 hv) 2

/-- A point of the base band `‖ω‖ ∈ [1/2, 1]` on the unit sphere. -/
lemma base_nonempty : (baseSet 1 (1 / 2) 1).Nonempty := by
  refine ⟨(EuclideanSpace.single 0 1, EuclideanSpace.single 1 1), ?_, ?_, ?_, ?_⟩
  · simp
  · simp [EuclideanSpace.inner_single_left]
  · simp; norm_num
  · simp

/-- **Non-vacuity.** For the Euclidean unit sphere the instance exists with a nonempty `Uq`. -/
example : ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₀ t₁ κ : ℝ),
    ExitTimeHyp α Uq r₀ t₁ κ ∧ Uq.Nonempty := by
  obtain ⟨K, hX, η, e, hc, α, Uq, r₀, t₁, κ, hE, hsub, -⟩ :=
    exists_exitTimeHyp euclid_setting (ν₁ := 1 / 2) (ν₂ := 1) (by norm_num) (by norm_num)
      euclid_conv
  exact ⟨α, Uq, r₀, t₁, κ, hE, base_nonempty.mono hsub⟩

/-- The Taylor tool on `u³`: `t³ = 0 + 0·t + t² ∫₀¹ (1 - s) 6 s t ds`. -/
example (t : ℝ) : t ^ 3 = 0 ^ 3 + 3 * 0 ^ 2 * t + t ^ 2 *
    ∫ s in (0 : ℝ)..1, (1 - s) * (6 * (s * t)) := by
  have := taylor_two (f := fun u => u ^ 3) (f' := fun u => 3 * u ^ 2) (f'' := fun u => 6 * u)
    (δ := |t| + 1) (t := t)
    (fun u _ => by simpa using hasDerivAt_pow 3 u)
    (fun u _ => by convert (hasDerivAt_pow 2 u).const_mul 3 using 1; push_cast; ring)
    (by fun_prop) (by linarith)
  simpa using this

/-! ## Negative control -/

/-- The convexity hypothesis is strict and fails at `v = 0`: the base band needs `0 < ν₁`. -/
example : ¬ (0 < ‖(0 : E3)‖ ^ 2 +
    inner ℝ (EuclideanSpace.single 0 1 : E3) (christoffel euclid (metricDeriv euclid)
      (EuclideanSpace.single 0 1) 0)) := by
  rw [christoffel_euclid]
  simp

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeChart3D.exists_exitTimeHyp' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exitTimeHyp

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeChart3D.exists_exitTimeHyp_of_tubeChart' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exitTimeHyp_of_tubeChart

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeChart3D.dt2_levelAlong_base_pos' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dt2_levelAlong_base_pos

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeChart3D.dt_levelAlong_zero' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dt_levelAlong_zero

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeChart3D.taylor_two' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms taylor_two

end MathlibExtTest.Analysis.Scattering.ExitTimeChart3D
