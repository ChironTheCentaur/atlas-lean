/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN

set_option autoImplicit false

/-! # Axiom verification tests for `Calderon2DEndToEndDtN` (AH59) -/

open MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.corner_trace_dirichlet_solvable_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms corner_trace_dirichlet_solvable_2D

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.laplacian_mollify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_mollify

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.caccioppoli_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms caccioppoli_2D

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.isWeakSol_mem_H1Box2_with_smooth_cluster' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isWeakSol_mem_H1Box2_with_smooth_cluster

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.hasEqualWeakH1DtN2D_implies_exteriorDataSubset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasEqualWeakH1DtN2D_implies_exteriorDataSubset

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.liouville_2d_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_2d_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.calderon_2d_end_to_end_dtn_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_2d_end_to_end_dtn_H1

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.calderon_2d_nonvacuous_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_2d_nonvacuous_witness

/--
info: 'MathlibExt.Analysis.Scattering.Calderon2DEndToEndDtN.calderon_2d_end_to_end_dtn_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_2d_end_to_end_dtn_capstone
