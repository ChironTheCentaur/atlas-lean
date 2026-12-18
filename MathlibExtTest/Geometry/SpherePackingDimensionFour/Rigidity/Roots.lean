/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Roots

/-! Axiom audit of
`MathlibExt.Geometry.SpherePackingDimensionFour.Rigidity.Roots`:
every theorem uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`. -/

/--
info:
'D4Packing.Rigidity.U2_gram'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.U2_gram

/--
info:
'D4Packing.Rigidity.U2_norm'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.U2_norm

/--
info:
'D4Packing.Rigidity.U2_neg'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.U2_neg

/--
info:
'D4Packing.Rigidity.negIdx_invol'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.negIdx_invol

/--
info:
'D4Packing.Rigidity.U2_mom2'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.U2_mom2

/--
info:
'D4Packing.Rigidity.U2_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.U2_sub

/--
info:
'D4Packing.Rigidity.adjZ_irrefl'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.adjZ_irrefl

/--
info:
'D4Packing.Rigidity.adjZ_symm'
depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.adjZ_symm

/--
info:
'D4Packing.Rigidity.adjZ_degree'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.adjZ_degree

/--
info:
'D4Packing.Rigidity.hexagon_closes'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.hexagon_closes

/--
info:
'D4Packing.Rigidity.psi_phi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.psi_phi

/--
info:
'D4Packing.Rigidity.phi_psi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.phi_psi

/--
info:
'D4Packing.Rigidity.adjZ_phi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.Rigidity.adjZ_phi
