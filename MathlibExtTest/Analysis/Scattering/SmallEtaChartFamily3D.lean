/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D

/-! Axiom guards for `SmallEtaChartFamily3D`, and interface checks: the `η = 1/1000` witness
collar feeds `collar_poincare`, and `ChartClassBounds` gives `hbig` at every `η ≤ η₀`. -/

namespace MathlibExtTest.Analysis.Scattering.SmallEtaChartFamily3D

open MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.one_sub_cosC' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_sub_cosC

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.half_le_cosC' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms half_le_cosC

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.ySq_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ySq_le

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.X₀_family' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms X₀_family

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.hbig_family' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hbig_family

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.region_subset_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms region_subset_lt

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.hreg_family' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hreg_family

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.chr_shiftW' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_shiftW

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.Γs_le_uniform' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Γs_le_uniform

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.flowMap_mem_halfPlane' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flowMap_mem_halfPlane

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.sgn_select' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sgn_select

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.lateralSectorCollarGeom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateralSectorCollarGeom

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.LateralSectorCollar' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LateralSectorCollar

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.lateral_vanish' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateral_vanish

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.ChartClassBounds.cos_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartClassBounds.cos_pos

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.ChartClassBounds.ySq' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartClassBounds.ySq

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.ChartClassBounds.hbig' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartClassBounds.hbig

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.ChartClassBounds.region_lt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChartClassBounds.region_lt

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.cosC_nonpos_of_large' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cosC_nonpos_of_large

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.not_hbig_fixed_margin' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_hbig_fixed_margin

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witness_classBounds' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_classBounds

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witness_family_hbig' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witness_family_hbig

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witnessFamilyGeom' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessFamilyGeom

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witnessY_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessY_pos

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witnessFamilyGeom_volume_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessFamilyGeom_volume_pos

/--
info: 'MathlibExt.Analysis.Scattering.SmallEtaChartFamily3D.witnessFamily_vanish' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms witnessFamily_vanish

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
  MathlibExt.Analysis.Scattering.ScatCollarPoincare3D
  MathlibExt.Analysis.Scattering.PolarCapScatChart3D in
/-- End-to-end interface check: `collar_poincare` applies to the `η = 1/1000` witness collar of
the family, with its collar hypothesis from `v = 0` beyond `Σ₂`. -/
example (ν F : ℝ) (hF : 0 < F) {v : E3 → Vec3C} (hv : ContDiff ℝ 1 v)
    (hSig : ∀ w, 0 < xc 1 1 (1 / 1000) w →
      1 + 3 * (1 / 1000) ≤ ‖Ψ (LinearIsometryEquiv.refl ℝ E3) 1 1 (1 / 1000) w‖ → v w = 0)
    (hfin : ∫⁻ p in (witnessFamilyGeom ν).A, ‖v p‖ₑ ^ 2 ∂familyWitnessChart.measureF ν ≠ ⊤)
    (hsmall : (witnessFamilyGeom ν).Clin * Fintype.card (witnessFamilyGeom ν).ι *
      (((witnessFamilyGeom ν).J * ENNReal.ofReal (2 * Real.exp
        (-(2 * (F * (witnessFamilyGeom ν).cone) * (witnessFamilyGeom ν).L)))) * 9 +
        2 * ((witnessFamilyGeom ν).J *
        ENNReal.ofReal (2 / (F * (witnessFamilyGeom ν).cone) ^ 2)) *
        ENNReal.ofReal (27 * (witnessFamilyGeom ν).ΓB) ^ 2) ≤ 2⁻¹) :
    ∫⁻ p in (witnessFamilyGeom ν).A, ‖v p‖ₑ ^ 2 ∂familyWitnessChart.measureF ν ≤
      2 * ((witnessFamilyGeom ν).Clin * Fintype.card (witnessFamilyGeom ν).ι *
        (2 * ((witnessFamilyGeom ν).J *
          ENNReal.ofReal (2 / (F * (witnessFamilyGeom ν).cone) ^ 2))) *
        ∫⁻ p in (witnessFamilyGeom ν).S₂,
          (9 * ‖familyWitnessChart.dsF F v p‖ₑ) ^ 2 ∂familyWitnessChart.measureF ν) :=
  collar_poincare (witnessFamilyGeom ν) hF hv (witnessFamily_vanish hSig ν) hfin hsmall

open MathlibExt.Analysis.Scattering.PolarCapScatChart3D
  MathlibExt.Analysis.Scattering.PolarCapCollarGeom3D in
/-- Interface check: the witness class bounds give `hbig` at a smaller `η = 1/5000`, with the
margin `ℓ = 1/1000` (`ℓ² ≤ Λ η`). -/
example : ∀ w ∈ bigBox 1 1 (1 / 5000) (1 / 1000) (1 / 5000 + 0) ((1 + 3) * (1 / 5000))
    √(1 / cosC 1 1 (1 / 5000) (3 * (1 / 5000)) ^ 2 - 1),
    ‖Ψ (LinearIsometryEquiv.refl ℝ _) 1 1 (1 / 5000) w‖ < 1 + 250 * (1 / 5000) :=
  witness_classBounds.hbig (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
    (by norm_num)

end MathlibExtTest.Analysis.Scattering.SmallEtaChartFamily3D
