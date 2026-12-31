/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FarInteractions3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FarInteractions3D`

* The named hypothesis is inhabited: the zero kernel family satisfies `TrueNormalKernelDecay`
  for every relation `far`, and `hoff_far` applies to it.
* The control fires on a concrete instance (`Q = E = S = 1`).
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D
open MathlibExt.Analysis.Scattering.FarInteractions3D
open MathlibExt.Analysis.Scattering.ScatBoxPartition3D (Idx)
open MeasureTheory Real

theorem zero_decay (R κ : ℝ) (far : Idx → Idx → Prop) :
    TrueNormalKernelDecay R far (fun _ _ _ _ => 0) (fun _ _ _ _ => 0) 0 κ 1 := fun _ _ _ =>
  { c_pos := one_pos
    A_nonneg := by simp
    meas := measurable_const
    meas' := fun _ => measurable_const
    deriv := fun _ _ _ => hasFDerivAt_const _ _
    le := fun _ _ => by simp
    le' := fun _ _ _ => by simp }

example (s : Finset Idx) (w : Idx → Lp (α := E3) ℂ 2)
    (U : ℝ) (hSU : ∑ j ∈ s, ‖w j‖ ^ 2 ≤ 1 * U) :=
  hoff_far (R := 1) (κ := 1) (D := 1) (τ := 1) le_rfl one_pos one_pos le_rfl one_pos zero_le_one
    (by norm_num) s (fun _ _ => False) (fun _ _ h => h.elim) (zero_decay 1 1 _) w hSU

example (Co : ℝ) : ∃ R : ℝ, 1 ≤ R ∧ ¬ (1 * 1 * 1 ≤ Co ^ 2 * 1 / R ^ 2) :=
  hoff_fails_without_decay one_pos one_pos one_pos Co

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.wK_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.wK_pos

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.countConst_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.countConst_pos

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.finite_box_schur'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.finite_box_schur

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.exp_far_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.exp_far_le

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.far_sum_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.far_sum_le

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.far_h1_sum'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.far_h1_sum

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.far_h1_sum_kernel'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.far_h1_sum_kernel

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.sq_mul_exp_neg_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.sq_mul_exp_neg_le

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_of_decay'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_of_decay

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.wSq_nonneg'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.wSq_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_far'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_far

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_add'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_add

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_fails_without_decay'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_fails_without_decay

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.invChart_eq_chartChange'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.invChart_eq_chartChange

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_sub_eq_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_sub_eq_chart

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.wK_mul_exp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.wK_mul_exp

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_far_tau'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.hoff_far_tau

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.x_mem_near'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.x_mem_near

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.rpow_le_near'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.rpow_le_near

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.weight_le_near'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.weight_le_near

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_near_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_near_le

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.near_ratio_unbounded'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.near_ratio_unbounded

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.dsc_le_chart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.dsc_le_chart

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_sub_base_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.abs_inv_sub_base_le

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.dsc_ge_half_dscB'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.dsc_ge_half_dscB

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.chart_ge_dscB_of_far'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.chart_ge_dscB_of_far

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.chart_ge_dscB_phiOf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.chart_ge_dscB_phiOf

/--
info: 'MathlibExt.Analysis.Scattering.FarInteractions3D.chart_le_dsc'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FarInteractions3D.chart_le_dsc
