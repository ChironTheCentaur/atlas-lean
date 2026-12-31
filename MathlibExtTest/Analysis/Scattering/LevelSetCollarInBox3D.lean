/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

/-! Axiom guards for `LevelSetCollarInBox3D`, and an interface check: the witness gap collar
feeds `collar_poincare`. -/

open MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.xM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xM_le

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.norm_sq_sub_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.lt_norm_iff_gap_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_norm_iff_gap_pos

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.gapCollar_subset_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gapCollar_subset_box

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.measurableSet_gapCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_gapCollar

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.hbig_gapBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hbig_gapBox

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.collarInBox_gapCollar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collarInBox_gapCollar

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.fderiv_gap_frame0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_gap_frame0

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.exists_frame_gap_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_frame_gap_bound

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_W₀' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_W₀

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_hbig' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_hbig

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witnessGapCollarGeom' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessGapCollarGeom

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_gapCollar_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_gapCollar_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_region_ynorm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_region_ynorm

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
  MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D in
/-- End-to-end interface check: `collar_poincare` applies to the coordinate-gap witness collar. -/
example (ν F : ℝ) (hF : 0 < F) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hv0 : ∀ p ∈ (witnessGapCollarGeom ν).S₂ \ (witnessGapCollarGeom ν).A, v p = 0)
    (hfin : ∫⁻ p in (witnessGapCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂gapWitnessChart.measureF ν ≠ ⊤)
    (hsmall : (witnessGapCollarGeom ν).Clin * Fintype.card (witnessGapCollarGeom ν).ι *
      (((witnessGapCollarGeom ν).J * ENNReal.ofReal (2 * Real.exp
        (-(2 * (F * (witnessGapCollarGeom ν).cone) * (witnessGapCollarGeom ν).L)))) * 9 + 2 * ((witnessGapCollarGeom ν).J *
        ENNReal.ofReal (2 / (F * (witnessGapCollarGeom ν).cone) ^ 2)) *
        ENNReal.ofReal (27 * (witnessGapCollarGeom ν).ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in (witnessGapCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂gapWitnessChart.measureF ν ≤
      2 * ((witnessGapCollarGeom ν).Clin * Fintype.card (witnessGapCollarGeom ν).ι *
        (2 * ((witnessGapCollarGeom ν).J *
          ENNReal.ofReal (2 / (F * (witnessGapCollarGeom ν).cone) ^ 2))) *
        ∫⁻ p in (witnessGapCollarGeom ν).S₂,
          (9 * ‖gapWitnessChart.dsF F v p‖ₑ) ^ 2 ∂gapWitnessChart.measureF ν) :=
  collar_poincare (witnessGapCollarGeom ν) hF hv hv0 hfin hsmall
