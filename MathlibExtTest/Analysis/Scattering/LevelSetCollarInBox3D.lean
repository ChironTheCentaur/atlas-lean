/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

/-! Axiom guards for `LevelSetCollarInBox3D`, and an interface check: the witness outer collar
feeds `collar_poincare`. -/

open MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.xM_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xM_le

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.norm_sq_sub_eq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_sub_eq

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.lt_norm_iff_gap_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_norm_iff_gap_pos

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.lt_gap_of_mem_bigBox' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lt_gap_of_mem_bigBox

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.measurableSet_outerCollar'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms measurableSet_outerCollar

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.vanish_bigBox_diff_outerCollar'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms vanish_bigBox_diff_outerCollar

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.collarInBox_outerCollar'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collarInBox_outerCollar

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.hbig_of_lt_X₀' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hbig_of_lt_X₀

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.fderiv_gap_frame0' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_gap_frame0

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.exists_frame_gap_bound'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_frame_gap_bound

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_X₀' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_X₀

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_hbig' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_hbig

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_hreg' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_hreg

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witnessOuterCollarGeom'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessOuterCollarGeom

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_vanish' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_vanish

/--
info: 'MathlibExt.Analysis.Scattering.LevelSetCollarInBox3D.witness_outerCollar_nonempty'
  depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_outerCollar_nonempty

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
  MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D in
/-- End-to-end interface check: `collar_poincare` applies to the outer witness collar, with its
collar hypothesis from `v = 0` beyond `Σ₂`. -/
example (ν F : ℝ) (hF : 0 < F) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hSig : ∀ w, 0 < xc 1 1 (1 / 10) w →
      1 + 1 / 10 ≤ ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 10) w‖ → v w = 0)
    (hfin : ∫⁻ p in (witnessOuterCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂outerWitnessChart.measureF ν ≠ ⊤)
    (hsmall : (witnessOuterCollarGeom ν).Clin * Fintype.card (witnessOuterCollarGeom ν).ι *
      (((witnessOuterCollarGeom ν).J * ENNReal.ofReal (2 * Real.exp
        (-(2 * (F * (witnessOuterCollarGeom ν).cone) * (witnessOuterCollarGeom ν).L)))) * 9 +
        2 * ((witnessOuterCollarGeom ν).J *
        ENNReal.ofReal (2 / (F * (witnessOuterCollarGeom ν).cone) ^ 2)) *
        ENNReal.ofReal (27 * (witnessOuterCollarGeom ν).ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in (witnessOuterCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂outerWitnessChart.measureF ν ≤
      2 * ((witnessOuterCollarGeom ν).Clin * Fintype.card (witnessOuterCollarGeom ν).ι *
        (2 * ((witnessOuterCollarGeom ν).J *
          ENNReal.ofReal (2 / (F * (witnessOuterCollarGeom ν).cone) ^ 2))) *
        ∫⁻ p in (witnessOuterCollarGeom ν).S₂,
          (9 * ‖outerWitnessChart.dsF F v p‖ₑ) ^ 2 ∂outerWitnessChart.measureF ν) :=
  collar_poincare (witnessOuterCollarGeom ν) hF hv (witness_vanish hSig ν) hfin hsmall
