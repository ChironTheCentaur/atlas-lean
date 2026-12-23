/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FibreSphericalHarmonicsComplete3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.polyL2_mem_harmUpTo_of_isHomogeneous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyL2_mem_harmUpTo_of_isHomogeneous

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.polyL2_mem_harmUpTo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polyL2_mem_harmUpTo

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.iSup_harmL2_topologicalClosure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms iSup_harmL2_topologicalClosure

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.isHilbertSum_harmL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isHilbertSum_harmL2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.hasSum_starProjection_harmL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_starProjection_harmL2

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.hasSum_polyL2_sphProjPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_polyL2_sphProjPoly

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.tendsto_sum_polyL2_sphProjPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_sum_polyL2_sphProjPoly

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.integral_sphProj_mul_sphProj_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_sphProj_mul_sphProj_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.sphProjPoly_eq_zero_of_totalDegree_lt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphProjPoly_eq_zero_of_totalDegree_lt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.toL2_eq_sum_of_sphProjPoly_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms toL2_eq_sum_of_sphProjPoly_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.totalDegree_sum_sphProjPoly_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms totalDegree_sum_sphProjPoly_le
