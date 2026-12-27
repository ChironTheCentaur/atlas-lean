/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT

/-!
# Axiom and regression checks for `CalderonLiouvilleEIT` (AH1)
-/

@[expose] public section

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.divCondOpND_real_eq_zero_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms divCondOpND_real_eq_zero_iff

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.box_cond_alessandrini_identity_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms box_cond_alessandrini_identity_ND

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.boxBoundaryFluxND_liouville_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxBoundaryFluxND_liouville_eq

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.liouville_potential_to_cond_L2_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_potential_to_cond_L2_stability_ND

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.calderon_sylvester_uhlmann_uniqueness_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_sylvester_uhlmann_uniqueness_ND

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.calderon_alessandrini_log_stability_ND' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_alessandrini_log_stability_ND

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.calderon_bukhgeim_uniqueness_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_bukhgeim_uniqueness_2D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.calderon_bukhgeim_log_stability_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_bukhgeim_log_stability_2D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.ac_calderon_2D_elem_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ac_calderon_2D_elem_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT.calderon_eit_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_eit_closed_form_capstone
