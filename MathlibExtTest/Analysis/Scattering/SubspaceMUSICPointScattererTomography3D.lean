/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D

/-!
# Subspace MUSIC for point scatterers: API and axiom checks

Verifies that every theorem of
`MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D` depends only on the
standard Lean axioms
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D

open MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.msrOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msrOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.msrOp_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msrOp_entry

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.tpair_msrOp_symm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tpair_msrOp_symm

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.exists_tpair_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_tpair_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.range_msrOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms range_msrOp

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.noiseSubspace_eq_ker_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseSubspace_eq_ker_adjoint

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.noiseProj_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseProj_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.SteeringIndep.linIndep_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms SteeringIndep.linIndep_comp

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.music_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms music_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.music_card_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms music_card_le

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.noiseProj_eq_zero_of_card_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noiseProj_eq_zero_of_card_eq

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.vdm_linearIndepOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vdm_linearIndepOn

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.vdm_steeringIndep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vdm_steeringIndep

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.node_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms node_pow

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.msrOp_phaseSteer_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms msrOp_phaseSteer_entry

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.node_injOn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms node_injOn

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.phaseSteer_add_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseSteer_add_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.phaseSteer_add_alias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseSteer_add_alias

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.phaseSteer_music_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms phaseSteer_music_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.music_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms music_witness_3D

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.norm_adjoint_apply_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_adjoint_apply_le

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.exists_music_gap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_music_gap

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.norm_proj_le_of_mem_range' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_proj_le_of_mem_range

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.norm_noiseProj_sub_le_proj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_noiseProj_sub_le_proj

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.exists_noise_ratio_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_noise_ratio_pos

/--
info: 'MathlibExt.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D.music_threshold_separates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms music_threshold_separates

end MathlibExtTest.Analysis.Scattering.SubspaceMUSICPointScattererTomography3D
