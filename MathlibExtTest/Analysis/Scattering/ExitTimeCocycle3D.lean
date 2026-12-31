/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ExitTimeCocycle3D

/-!
# Tests for `ExitTimeCocycle3D` (nonlinear rigidity, wiring 2: bridge and flow property)

* Non-vacuity of the bridge: the Euclidean metric with zero derivative field is `FoliationConvex`
  on `[1, 1]` (margin `1`), and `exists_exitTimeHyp_of_foliationConvex` then gives exit-time data
  on a nonempty region, with no `hconv` passed by hand.
* The semigroup law on a constant field (`x + (s + t) v`), checked against the closed form.
* A negative control: the semigroup law is not the reversed law `Φ_t Φ_s = Φ_{s - t}`.
* The audit of axioms.
-/

open Set Metric
open scoped ContDiff NNReal
open MathlibExt.Analysis.Scattering.OuterShellSemigeodesicGauge3D
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.GeodesicFlowSmooth3D
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D (koszulForm)
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.SUVEdgeExitTime3D
open MathlibExt.Analysis.Scattering.ExitTimeChart3D
open MathlibExt.Analysis.Scattering.ExitTimeCocycle3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D

noncomputable section

namespace MathlibExtTest.Analysis.Scattering.ExitTimeCocycle3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The Euclidean metric, as a constant metric field. -/
def euclid : Metric3 := fun _ => innerSL ℝ

lemma euclid_apply (x u w : E3) : euclid x u w = inner ℝ u w := innerSL_apply_apply _ _ _

lemma euclid_lower (x v : E3) : 1 * ‖v‖ ^ 2 ≤ euclid x v v := by
  rw [euclid_apply, real_inner_self_eq_norm_sq, one_mul]

lemma euclid_symm (x u w : E3) : euclid x u w = euclid x w u := by
  rw [euclid_apply, euclid_apply, real_inner_comm]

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

/-- The zero field is the true derivative field of the constant metric. -/
lemma euclid_deriv : IsDerivField euclid (fun _ _ _ => 0) := fun _ _ _ =>
  hasFDerivAt_const _ _

/-- **The Euclidean metric is foliation convex** on `[1, 1]`, margin `1`. -/
lemma euclid_foliation : FoliationConvex euclid (fun _ _ _ => 0) 1 1 := by
  refine ⟨1, one_pos, fun τ _ _ z v a _ _ hv ha => ?_⟩
  have h0 := ha a
  simp only [koszulForm, zero_apply, sub_zero, mul_zero, add_zero,
    euclid_apply, real_inner_self_eq_norm_sq] at h0 hv
  have : a = 0 := norm_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h0)
  rw [this, inner_zero_right, add_zero, hv]

lemma base_nonempty : (baseSet 1 (1 / 2) 1).Nonempty := by
  refine ⟨(EuclideanSpace.single 0 1, EuclideanSpace.single 1 1), ?_, ?_, ?_, ?_⟩
  · simp
  · simp [EuclideanSpace.inner_single_left]
  · simp; norm_num
  · simp

/-- **Non-vacuity of the bridge.** From `FoliationConvex` alone (no `hconv` by hand), exit-time
data on a nonempty region. -/
example : ∃ (α : Coord Q3 → ℝ → ℝ) (Uq : Set Q3) (r₀ t₁ κ : ℝ),
    ExitTimeHyp α Uq r₀ t₁ κ ∧ Uq.Nonempty := by
  obtain ⟨K, hX, η, e, hc, α, Uq, r₀, t₁, κ, hE, hsub, -⟩ :=
    exists_exitTimeHyp_of_foliationConvex euclid_setting euclid_foliation euclid_deriv
      (by norm_num) (ν₁ := 1 / 2) (ν₂ := 1) (by norm_num) (by norm_num)
  exact ⟨α, Uq, r₀, t₁, κ, hE, base_nonempty.mono hsub⟩

/-- The constant field `v` is Lipschitz. -/
lemma lip_const (v : E3) : LipschitzWith 0 (fun _ : E3 => v) := LipschitzWith.const v

/-- The flow of a constant field, in closed form. -/
lemma biFlow_const (v x : E3) (t : ℝ) : biFlow (lip_const v) x t = x + t • v := by
  have hu := ODE_solution_unique_univ (v := fun _ => fun _ : E3 => v) (s := fun _ => univ)
    (K := 0) (t₀ := 0) (f := fun t => biFlow (lip_const v) x t) (g := fun t => x + t • v)
    (fun _ => (lip_const v).lipschitzOnWith)
    (fun t => ⟨hasDerivAt_biFlow (lip_const v) x t, mem_univ _⟩)
    (fun t => ⟨by simpa using ((hasDerivAt_id t).smul_const v).const_add x, mem_univ _⟩)
    (by simp [biFlow_zero])
  exact congrFun hu t

/-- The semigroup law against the closed form. -/
example (v x : E3) (s t : ℝ) :
    biFlow (lip_const v) (biFlow (lip_const v) x s) t = x + (s + t) • v := by
  rw [biFlow_add, biFlow_const]

/-- The semigroup law is not the "reversed" law `Φ_t Φ_s = Φ_{s - t}` (negative control). -/
example : biFlow (lip_const (EuclideanSpace.single 0 1 : E3))
    (biFlow (lip_const (EuclideanSpace.single 0 1)) 0 1) 1 ≠
      biFlow (lip_const (EuclideanSpace.single 0 1 : E3)) 0 (1 - 1) := by
  rw [biFlow_add, biFlow_const, biFlow_const]
  intro h
  have := congrArg (fun y : E3 => y 0) h
  norm_num at this

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.exists_exitTimeHyp_of_pairHyp' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exitTimeHyp_of_pairHyp

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.exists_exitTimeHyp_of_pairHyp'' depends
 on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_exitTimeHyp_of_pairHyp'

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.hconv_of_unitMargin' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hconv_of_unitMargin

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.geodX_cocycle' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms geodX_cocycle

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.exitTime_flow_of_chart' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exitTime_flow_of_chart

/--
info: 'MathlibExt.Analysis.Scattering.ExitTimeCocycle3D.biFlow_add' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms biFlow_add

end MathlibExtTest.Analysis.Scattering.ExitTimeCocycle3D
