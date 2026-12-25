/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoundaryLensMatch3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.BoundaryLensMatch3D

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.hasDerivAt_flow_coord0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_flow_coord0

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.inward_of_chord_mem_closure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inward_of_chord_mem_closure

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.isClosed_segIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isClosed_segIn

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.faceSign_false' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms faceSign_false

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.chord_mem_closure_of_lens' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chord_mem_closure_of_lens

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.mem_metricExpDomain_of_segIn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_metricExpDomain_of_segIn

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.invFunOn_lensMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms invFunOn_lensMap

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.lensMap_lensMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lensMap_lensMap

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.bijOn_lensMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bijOn_lensMap

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.fderiv_apply_of_eq_on_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_apply_of_eq_on_line

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.eb_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eb_apply

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.decomp_eb' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decomp_eb

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.liftL_props' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms liftL_props

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.exists_inverse_liftL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_inverse_liftL

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.isNonTrappingBand_of_nonTrappingOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isNonTrappingBand_of_nonTrappingOn

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.openCube_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms openCube_mono

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.clmMetric_mulVec' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms clmMetric_mulVec

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.travelTime_eq_of_riemDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms travelTime_eq_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.exitPoint_eq_of_boundaryDist_eq_tangential' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exitPoint_eq_of_boundaryDist_eq_tangential

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.exitPoint_eq_of_riemDist_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exitPoint_eq_of_riemDist_eq

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.closure_subset_isoRegion_and_bijOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms closure_subset_isoRegion_and_bijOn

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.isoMap_eq_self_of_mem_frontier' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isoMap_eq_self_of_mem_frontier

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.bijOn_of_bijOn_closure_of_fix' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bijOn_of_bijOn_closure_of_fix

/--
info: 'MathlibExt.Analysis.Scattering.BoundaryLensMatch3D.exists_isometry_of_riemDist_eq_face' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_isometry_of_riemDist_eq_face
