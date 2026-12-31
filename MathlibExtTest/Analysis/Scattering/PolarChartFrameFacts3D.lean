/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

/-! Axiom guards for `PolarChartFrameFacts3D`, and an interface check for the coframe. -/

open MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.ynorm_le_of_angle'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ynorm_le_of_angle

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.fderiv_apply_eq_chrVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_apply_eq_chrVec

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.fderiv_apply_cov'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_apply_cov

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.polarCapChart_frame_compat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCapChart_frame_compat

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.isCoframe_polarCapChart'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCoframe_polarCapChart

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.contDiffOn_polarCoframe'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffOn_polarCoframe

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.angle_axis_eq_gnomAngle'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms angle_axis_eq_gnomAngle

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.tan_gnomAngle'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tan_gnomAngle

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.abs_y_le_of_angle'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_y_le_of_angle

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.xc_le_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_le_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.y_sq_lt_of_mem_region'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms y_sq_lt_of_mem_region

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.region_subset_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms region_subset_box

/--
info: 'MathlibExt.Analysis.Scattering.PolarChartFrameFacts3D.witness_region_subset_box'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_region_subset_box

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D
  MathlibExt.Analysis.Scattering.KillingScatFrameBridge3D in
/-- Interface check: the coframe feeds the unique continuation of `KillingScatFrameBridge3D`
on the region of the witness chart. -/
example (hUc : IsPreconnected witnessChart.region) (F : ℝ) {v : E3 → Vec3C}
    (hv : ContDiffOn ℝ 2 v witnessChart.region)
    (hdsF : ∀ z ∈ witnessChart.region, witnessChart.dsF F v z = 0) {W : Set E3} (hW : IsOpen W)
    (hWU : W ⊆ witnessChart.region) (hWne : W.Nonempty) (hv0 : ∀ z ∈ W, v z = 0) :
    ∀ z ∈ witnessChart.region, v z = 0 :=
  isCoframe_polarCapChart.dsF_uniqueContinuation witnessChart.isOpen_region hUc subset_rfl
    (fun i => contDiffOn_polarCoframe i) F hv hdsF hW hWU hWne hv0
