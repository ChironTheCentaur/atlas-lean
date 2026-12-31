/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

/-! Axiom guards for `PolarCapCollarGeom3D`. -/

open MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.hasDerivAt_flowMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_flowMap

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.det_flowD'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms det_flowD

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.flow_bounds'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flow_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.injOn_flowMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms injOn_flowMap

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.push_flowMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms push_flowMap

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.gammaX_polarCap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gammaX_polarCap

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.exists_Γs_bound'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_Γs_bound

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.polarCollarGeom'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCollarGeom

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.polarCollarGeomFamily'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarCollarGeomFamily

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.norm_Ψ_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_sq

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.hbig_of_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hbig_of_sq

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.witness_hbig'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_hbig

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.witnessCollarGeom'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessCollarGeom

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.witnessCollarGeom_A_nonempty'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessCollarGeom_A_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D.witnessCollarGeom_volume_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessCollarGeom_volume_pos

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
  MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D in
/-- End-to-end interface check: `collar_poincare` applies to the witness collar as is. -/
example (ν F : ℝ) (hF : 0 < F) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hv0 : ∀ p ∈ (witnessCollarGeom ν).S₂ \ (witnessCollarGeom ν).A, v p = 0)
    (hfin : ∫⁻ p in (witnessCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂witnessChart.measureF ν ≠ ⊤)
    (hsmall : (witnessCollarGeom ν).Clin * Fintype.card (witnessCollarGeom ν).ι *
      (((witnessCollarGeom ν).J * ENNReal.ofReal (2 * Real.exp
        (-(2 * (F * (witnessCollarGeom ν).cone) * (witnessCollarGeom ν).L)))) * 9 +
        2 * ((witnessCollarGeom ν).J *
        ENNReal.ofReal (2 / (F * (witnessCollarGeom ν).cone) ^ 2)) *
        ENNReal.ofReal (27 * (witnessCollarGeom ν).ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in (witnessCollarGeom ν).A, ‖v p‖ₑ ^ 2 ∂witnessChart.measureF ν ≤
      2 * ((witnessCollarGeom ν).Clin * Fintype.card (witnessCollarGeom ν).ι *
        (2 * ((witnessCollarGeom ν).J *
          ENNReal.ofReal (2 / (F * (witnessCollarGeom ν).cone) ^ 2))) *
        ∫⁻ p in (witnessCollarGeom ν).S₂,
          (9 * ‖witnessChart.dsF F v p‖ₑ) ^ 2 ∂witnessChart.measureF ν) :=
  collar_poincare (witnessCollarGeom ν) hF hv hv0 hfin hsmall
