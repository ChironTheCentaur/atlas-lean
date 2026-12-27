/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D

/-!
# Tests and axiom guards for `PartialDirectionBornWedge3D` (AH11)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.ball_subset_ewaldWedge3D_orthCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ball_subset_ewaldWedge3D_orthCaps

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.wedgeConst3D_orthCapBall_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms wedgeConst3D_orthCapBall_eq

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.norm_spectralProj_wedge_le_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_spectralProj_wedge_le_born

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.tight_partial_wedge_born_inWedge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_partial_wedge_born_inWedge_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.tight_partial_wedge_pythagorean_decomposition_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_partial_wedge_pythagorean_decomposition_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.tight_partial_wedge_visible_lipschitz_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_partial_wedge_visible_lipschitz_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.tight_orthCaps_inscribed_ball_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tight_orthCaps_inscribed_ball_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.tightBornCapConst_le_bornCapConst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tightBornCapConst_le_bornCapConst

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.norm_farFieldData_sub_le_tightBornCapRate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldData_sub_le_tightBornCapRate

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.lab_benchmark_orthCaps_k10_epsHalf_delta1e3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lab_benchmark_orthCaps_k10_epsHalf_delta1e3

/--
info: 'MathlibExt.Analysis.Scattering.PartialDirectionBornWedge3D.partial_direction_born_wedge_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms partial_direction_born_wedge_3D_capstone
