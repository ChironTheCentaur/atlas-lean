/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.Cases.Pairs.Ordinary.OrdinarySide

/-!
# Side conditions of the 23 ordinary pairs: statements and axiom pins

Every pair of `stdPairs` has its `OrdSide` (the list below is compared with `stdPairs` by `decide`),
and the generic lemmas use only the standard axioms.
-/

@[expose] public section

open D4Packing.CasePairs D4Packing.CasePairs.Ordinary

/-- The pairs below are exactly `stdPairs`, in its order. -/
example : stdPairs = [(28, 25), (29, 25), (30, 25), (31, 25), (29, 24), (30, 24),
  (31, 24), (26, 25), (27, 26), (28, 26), (29, 26), (30, 26), (31, 26), (28, 27), (29, 27)
  , (30, 27), (31, 27), (32, 22), (32, 23), (32, 24), (32, 25), (32, 26), (32, 27)] := rfl

example : OrdSide 28 25 dep_28_25 := side_28_25

example : OrdSide 29 25 dep_29_25 := side_29_25

example : OrdSide 30 25 dep_30_25 := side_30_25

example : OrdSide 31 25 dep_31_25 := side_31_25

example : OrdSide 29 24 dep_29_24 := side_29_24

example : OrdSide 30 24 dep_30_24 := side_30_24

example : OrdSide 31 24 dep_31_24 := side_31_24

example : OrdSide 26 25 dep_26_25 := side_26_25

example : OrdSide 27 26 dep_27_26 := side_27_26

example : OrdSide 28 26 dep_28_26 := side_28_26

example : OrdSide 29 26 dep_29_26 := side_29_26

example : OrdSide 30 26 dep_30_26 := side_30_26

example : OrdSide 31 26 dep_31_26 := side_31_26

example : OrdSide 28 27 dep_28_27 := side_28_27

example : OrdSide 29 27 dep_29_27 := side_29_27

example : OrdSide 30 27 dep_30_27 := side_30_27

example : OrdSide 31 27 dep_31_27 := side_31_27

example : OrdSide 32 22 dep_32_22 := side_32_22

example : OrdSide 32 23 dep_32_23 := side_32_23

example : OrdSide 32 24 dep_32_24 := side_32_24

example : OrdSide 32 25 dep_32_25 := side_32_25

example : OrdSide 32 26 dep_32_26 := side_32_26

example : OrdSide 32 27 dep_32_27 := side_32_27

/--
info: 'D4Packing.CasePairs.Ordinary.side_28_25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.Ordinary.side_28_25

/--
info: 'D4Packing.CasePairs.Ordinary.side_32_27' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.Ordinary.side_32_27

/--
info: 'D4Packing.CasePairs.Ordinary.OrdSide.cap_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.Ordinary.OrdSide.cap_le

/--
info: 'D4Packing.CasePairs.Ordinary.OrdSide.cap_le_gen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.Ordinary.OrdSide.cap_le_gen

/--
info: 'D4Packing.CasePairs.Ordinary.rootA_rescale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms D4Packing.CasePairs.Ordinary.rootA_rescale
