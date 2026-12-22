/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D

/-!
# Calderón Conductivity via the Liouville Gauge (3D): API & Axiom Checks

Verifies the theorems of `MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D`
and confirms they depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.CalderonConductivitySchrodinger3D

open MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.mul_div_self_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mul_div_self_cancel

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pd

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.continuous_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pd

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mul

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.pd_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_add

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.laplacian_eq_sum_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms laplacian_eq_sum_pd

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.pd_sq_mul_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sq_mul_pd

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.condOp_sq_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condOp_sq_eq

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.contDiff_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.condOp_eq_sqrt_mul_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condOp_eq_sqrt_mul_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.conductivity_iff_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conductivity_iff_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.picone_energy_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms picone_energy_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.eq_one_of_condOp_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_one_of_condOp_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.condOp_ratio_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms condOp_ratio_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.picone_liouville_energy_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms picone_liouville_energy_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.liouvillePotential_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePotential_injective

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.liouvillePotential_eq_zero_of_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePotential_eq_zero_of_far

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.continuous_liouvillePotential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_liouvillePotential

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.memLp_liouvilleContrast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_liouvilleContrast

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.contrastExt_liouvilleContrast_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contrastExt_liouvilleContrast_ae

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.calderon_liouville_cgo_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_liouville_cgo_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.calderon_liouville_cgo_log_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms calderon_liouville_cgo_log_stability

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.liouvillePotential_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePotential_one

/--
info: 'MathlibExt.Analysis.Scattering.CalderonConductivitySchrodinger3D.exists_nontrivial_liouville_conductivity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_nontrivial_liouville_conductivity

end MathlibExtTest.Analysis.Scattering.CalderonConductivitySchrodinger3D
