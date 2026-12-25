/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MetricIsometryFlow

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.MetricIsometryFlow
open MathlibExt.Analysis.Scattering.MetricGeodesicFlow3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open scoped RealInnerProductSpace

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.comp_apply_eq_self' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms comp_apply_eq_self

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.inner_coLift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_coLift

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.inner_neg_posGrad' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_neg_posGrad

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.differentiableAt_of_contDiffAt_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiableAt_of_contDiffAt_two

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.differentiableAt_fderiv_of_contDiffAt_two' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differentiableAt_fderiv_of_contDiffAt_two

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.half_inner_fderiv_metric' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_inner_fderiv_metric

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.hasDerivAt_coLift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_coLift

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.metricHam_coLift' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricHam_coLift

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.coLift_metricFlow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms coLift_metricFlow

/--
info: 'MathlibExt.Analysis.Scattering.MetricIsometryFlow.map_metricExp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_metricExp

/-! ## Non-vacuity: the scaling isometry `Ψ = 2 • id` from `g = I` to `ĝ = I / 4` -/

/-- The constant operator field `c • I`. -/
noncomputable def cstField (c : ℝ) : Ed 3 → Ed 3 →L[ℝ] Ed 3 :=
  fun _ => c • ContinuousLinearMap.id ℝ (Ed 3)

lemma isCometric_cstField {c : ℝ} (hc : 0 < c) : IsCometric (cstField c) where
  smooth := contDiff_const
  symm := fun _ u w => by simp [cstField, real_inner_smul_left, real_inner_smul_right]
  pos := fun _ u hu => by
    simp only [cstField, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact mul_pos hc (pow_pos (norm_pos_iff.mpr hu) 2)

lemma cstField_comp {a b : ℝ} (h : a * b = 1) (x : Ed 3) :
    (cstField a x).comp (cstField b x) = ContinuousLinearMap.id ℝ (Ed 3) := by
  ext u; simp [cstField, smul_smul, mul_comm b a, h]

/-- The scaling map `Ψ = 2 • id`. -/
noncomputable def dbl : Ed 3 →L[ℝ] Ed 3 := (2 : ℝ) • ContinuousLinearMap.id ℝ (Ed 3)

lemma pb_dbl : ∀ y ∈ (Set.univ : Set (Ed 3)), ∀ u u' : Ed 3,
    ⟪cstField 1 y u, u'⟫ = ⟪cstField (1 / 4) (dbl y) (fderiv ℝ dbl y u), fderiv ℝ dbl y u'⟫ := by
  intro y _ u u'
  simp only [ContinuousLinearMap.fderiv, cstField, dbl, smul_apply,
    ContinuousLinearMap.id_apply, real_inner_smul_left, real_inner_smul_right, smul_smul]
  ring

/-- Every structural hypothesis of `hasDerivAt_coLift` holds for the scaling isometry, so the
theorem applies to every geodesic of `g = I`. -/
example (q : ℝ → Phase 3) (t : ℝ) (hq : HasDerivAt q (hamField (metricHam (cstField 1)) (q t)) t) :
    HasDerivAt (fun s => coLift (cstField 1) (cstField (1 / 4)) dbl (q s))
      (hamField (metricHam (cstField 4)) (coLift (cstField 1) (cstField (1 / 4)) dbl (q t))) t :=
  hasDerivAt_coLift (isCometric_cstField one_pos) (isCometric_cstField one_pos)
    (isCometric_cstField (by norm_num)) (isCometric_cstField (by norm_num))
    (cstField_comp (by norm_num)) (cstField_comp (by norm_num)) (cstField_comp (by norm_num))
    (cstField_comp (by norm_num)) isOpen_univ (fun _ _ => dbl.contDiff.contDiffAt) pb_dbl hq
    (Set.mem_univ _)
