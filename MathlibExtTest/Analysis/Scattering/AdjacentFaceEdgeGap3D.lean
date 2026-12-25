/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D

/-! Axiom checks for `AdjacentFaceEdgeGap3D` (SS2: the two affine layers from edge gaps). -/

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_edgeF_product_bound_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_edgeF_product_bound_of_gap

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_abs_edgeProd_le_of_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_abs_edgeProd_le_of_gap

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.abs_edgeProd_one_le_of_scales' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.abs_edgeProd_one_le_of_scales

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_layersClose_of_edgeGap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.exists_layersClose_of_edgeGap

/-- info: 'MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.edgeGapLe_of_localDtNClose' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.AdjacentFaceEdgeGap3D.edgeGapLe_of_localDtNClose
