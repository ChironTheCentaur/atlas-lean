/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

set_option autoImplicit false

/-! # Axiom verification tests for `NonVacuousPartialDataCalderon3D` (AH57) -/

open MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.specApprox3DC_package' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms specApprox3DC_package

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.rotated_cgo_forward_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotated_cgo_forward_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.rotated_cgo_dual_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rotated_cgo_dual_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.nonvacuous_partial_data_fourier_cone_zero_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_partial_data_fourier_cone_zero_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.nonvacuous_partial_data_calderon_uniqueness_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_partial_data_calderon_uniqueness_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.nonvacuous_partial_data_calderon_3D_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_partial_data_calderon_3D_witness

/--
info: 'MathlibExt.Analysis.Scattering.NonVacuousPartialDataCalderon3D.nonvacuous_partial_data_calderon_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonvacuous_partial_data_calderon_3D_capstone
