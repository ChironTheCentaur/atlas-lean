/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

set_option autoImplicit false

/-! # Axiom verification tests for `RoughCalderonEndToEnd3D` (AH55) -/

open MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.abs_mollify3D_sub_le_C1_alpha' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_mollify3D_sub_le_C1_alpha

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_cgo_fin_quasimode_exists_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_cgo_fin_quasimode_exists_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.fourier_liouvillePotentialReal_eq_distLiouvilleFourier3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_liouvillePotentialReal_eq_distLiouvilleFourier3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_weak_dtn_to_dist_fourier_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_weak_dtn_to_dist_fourier_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.dist_liouville_plancherel_energy_identity_C1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dist_liouville_plancherel_energy_identity_C1

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.fourier_tail_holder_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_tail_holder_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_c1_alpha_calderon_uniqueness_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_c1_alpha_calderon_uniqueness_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_c1_alpha_calderon_log_stability_3D_H1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_c1_alpha_calderon_log_stability_3D_H1

/--
info: 'MathlibExt.Analysis.Scattering.RoughCalderonEndToEnd3D.rough_calderon_end_to_end_3D_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rough_calderon_end_to_end_3D_capstone
