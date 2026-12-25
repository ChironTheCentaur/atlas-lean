/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D

/-! Axiom checks for `SeparatePatchRegionCurrent3D` (separate-patch adjacent-face stability, rungs SS4-SS5). -/


/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.ae_coord_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.ae_coord_ne

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_le_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_le_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.band_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_band

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_cutX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_cutX

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_cutY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.contDiff_cutY

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.continuous_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.continuous_coord

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutX_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.cutY_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_bdry

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_eq_zero_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_eq_zero_of_bdry

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_subset_reflO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.edgeN_subset_reflO

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.eq_zero_of_ae_oddRefl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.eq_zero_of_ae_oddRefl

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.exists_region_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.exists_region_current

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.inner_b3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.inner_b3

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isBounded_edgeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isBounded_edgeN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isOpen_edgeN' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isOpen_edgeN

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isOpen_reflO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.isOpen_reflO

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.norm_h1ValLp_le_of_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.norm_h1ValLp_le_of_ae

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.reflO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.reflO

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.reflRegion_reflO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.reflRegion_reflO

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.tsupport_band_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.tsupport_band_subset

/-- info: 'MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.vanishesBoxBdryR_of_bdry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.SeparatePatchRegionCurrent3D.vanishesBoxBdryR_of_bdry
