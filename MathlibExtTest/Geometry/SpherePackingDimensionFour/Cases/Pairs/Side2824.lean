/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Side2824

/-!
# Scalar side conditions of `(28,24)` and Proposition 6.2: statements and axiom pins

`Side2824.cert2824F_of` and `Side2824.cert2724F_of` give the fields `Cert2824F` and `Cert2724F`
from one `MarkedCertF` per deposit file (the statement's caps, the file's mark bounds), through
`ChordSide.certF'` and the sixteen scalar side theorems. All use only the standard axioms.
-/

@[expose] public section

open D4Packing.CasePairsData D4Packing.CasePairs

/--
info: 'D4Packing.CasePairsData.ChordSide.certF' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordSide.certF

/--
info: 'D4Packing.CasePairsData.ChordSide.certF'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordSide.certF'

/--
info: 'D4Packing.CasePairsData.ChordSide.domainsContain' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordSide.domainsContain

/--
info: 'D4Packing.CasePairsData.ChordSide.cap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChordSide.cap_le

/--
info: 'D4Packing.CasePairsData.Side2824.cert2824F_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.cert2824F_of

/--
info: 'D4Packing.CasePairsData.Side2824.cert2724F_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.cert2724F_of

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_1

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_2

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_3

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_4

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_5' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_5

/--
info: 'D4Packing.CasePairsData.Side2824.c2824_6' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2824_6

/--
info: 'D4Packing.CasePairsData.Side2824.c2724A_2_115246' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724A_2_115246

/--
info: 'D4Packing.CasePairsData.Side2824.c2724A_2_14' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724A_2_14

/--
info: 'D4Packing.CasePairsData.Side2824.c2724A_2_16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724A_2_16

/--
info: 'D4Packing.CasePairsData.Side2824.c2724A_2_18' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724A_2_18

/--
info: 'D4Packing.CasePairsData.Side2824.c2724A_2_20' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724A_2_20

/--
info: 'D4Packing.CasePairsData.Side2824.c2724B_2_22' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724B_2_22

/--
info: 'D4Packing.CasePairsData.Side2824.c2724B_2_24' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724B_2_24

/--
info: 'D4Packing.CasePairsData.Side2824.c2724B_2_26' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724B_2_26

/--
info: 'D4Packing.CasePairsData.Side2824.c2724B_2_28' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724B_2_28

/--
info: 'D4Packing.CasePairsData.Side2824.c2724C' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Side2824.c2724C
