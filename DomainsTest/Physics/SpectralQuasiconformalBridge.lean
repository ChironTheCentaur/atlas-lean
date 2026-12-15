/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Physics.SpectralQuasiconformalBridge

/-!
# Bridge 2, Rung 4 (Domain Capstone): API & Axiom Checks

Verifies the headline theorems of `Domains.Physics.SpectralQuasiconformalBridge` and confirms they
depend only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace DomainsTest.Physics.SpectralQuasiconformalBridge

open Domains.Physics.SpectralQuasiconformalBridge

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.diagEntry_andersonOpEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms diagEntry_andersonOpEquiv

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.norm_planarAndersonOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_planarAndersonOp_le

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.planarAnderson_exact_checkerboard_two_paving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarAnderson_exact_checkerboard_two_paving

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.planarAnderson_pureState_kinetic_annihilation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarAnderson_pureState_kinetic_annihilation

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.planarAnderson_offSpectrum_resolvent_paving' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarAnderson_offSpectrum_resolvent_paving

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.planarAnderson_kadisonSinger_ae' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planarAnderson_kadisonSinger_ae

/--
info: 'Domains.Physics.SpectralQuasiconformalBridge.bridge2_spectral_quasiconformal_fock_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bridge2_spectral_quasiconformal_fock_capstone

end DomainsTest.Physics.SpectralQuasiconformalBridge
