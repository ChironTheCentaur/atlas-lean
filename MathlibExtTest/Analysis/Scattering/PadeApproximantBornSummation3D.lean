/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D

/-!
# Axiom-Hygiene Tests for `PadeApproximantBornSummation3D`

Verifies that every theorem of the [1/1] Padé Born summation module (Track Y, rung Y2) depends
solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PadeApproximantBornSummation3D

open MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeDen_mul_series_sub_num' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeDen_mul_series_sub_num

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeRat_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeRat_one

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_geometric

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeRat_geometric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeRat_geometric

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_geometric_resonance' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_geometric_resonance

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_born

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.born_partial_sum_error' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms born_partial_sum_error

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.hasSum_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasSum_born

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.not_summable_born' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_summable_born

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_born_continuation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_born_continuation

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_stability

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_stability_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_stability_sharp

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeField_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeField_eq

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeField_solves_diag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeField_solves_diag

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeField_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeField_unique

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.matrix_conj_pow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms matrix_conj_pow

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.eigenBornTerm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenBornTerm_eq

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.padeResolvent_solves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms padeResolvent_solves

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.componentwise_pade_not_resolvent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms componentwise_pade_not_resolvent

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.scalarBornSystem_bornFieldTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarBornSystem_bornFieldTerm

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.scalarBornSystem_bornTerm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarBornSystem_bornTerm

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.scalarBornSystem_coeffs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarBornSystem_coeffs

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_scalarSystem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_scalarSystem

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.scalarBornSystem_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarBornSystem_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.pade11_scalarSystem_eq_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pade11_scalarSystem_eq_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D.scalarSystem_born_not_summable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms scalarSystem_born_not_summable

end MathlibExtTest.Analysis.Scattering.PadeApproximantBornSummation3D
