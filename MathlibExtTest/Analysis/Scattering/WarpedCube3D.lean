/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.WarpedCube3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.WarpedCube3D

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.contDiff_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_k0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.isCometric_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.isCometric_kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isCometric_kg

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kg_comp_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kg_comp_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kG_comp_kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kG_comp_kg

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kG_apply

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.fderiv_kG_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_kG_apply

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.posGrad_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms posGrad_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.cf_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cf_pos

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kG_apply'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kG_apply'

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kG_coord_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kG_coord_sq

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.isMetricCubeConvex_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isMetricCubeConvex_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.not_stays_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_stays_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kG_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kG_e0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.metricHam_kG_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricHam_kG_e0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.hamField_kG_e0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hamField_kG_e0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.metricFlow_kG_line' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms metricFlow_kG_line

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.bncNorm_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncNorm_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.bncMap_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bncMap_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.fderiv_bncMap_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_bncMap_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.chartTan_kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartTan_kg

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.dNor_kH' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dNor_kH

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kH_convex' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kH_convex

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.norm_tanPart_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_tanPart_le

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.norm_emb_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_emb_le

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.shiftM_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shiftM_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.shiftM_kg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shiftM_kg

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.chartTan_congr_G' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chartTan_congr_G

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.hconvb_kG' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hconvb_kG

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.k0_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k0_pos

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.contDiff_k0'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_k0'

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.hasDerivAt_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_k0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.deriv_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms deriv_k0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.k0_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k0_mono

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.k0_strict' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k0_strict

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.kg_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kg_k0

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.analyticOnNhd_mk' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_mk

/--
info: 'MathlibExt.Analysis.Scattering.WarpedCube3D.analyticOnNhd_kg_k0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms analyticOnNhd_kg_k0
