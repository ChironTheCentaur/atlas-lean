/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP045Core

/-!
# Parent Odd Continuum Chunk 4 for `[103/200,517/1000]x[1383/1000,693/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp045_od4_s0_0 :
    pcp045_odBoxOk 4
      ⟨80, 81, 16, 43, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_1 :
    pcp045_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_2 :
    pcp045_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_3 :
    pcp045_odBoxOk 4
      ⟨83, 85, 16, 43, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_4 :
    pcp045_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_5 :
    pcp045_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_6 :
    pcp045_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_7 :
    pcp045_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_8 :
    pcp045_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_9 :
    pcp045_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_10 :
    pcp045_odBoxOk 4
      ⟨92, 93, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_11 :
    pcp045_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_12 :
    pcp045_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_13 :
    pcp045_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_14 :
    pcp045_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_15 :
    pcp045_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_16 :
    pcp045_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_17 :
    pcp045_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_18 :
    pcp045_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_19 :
    pcp045_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_20 :
    pcp045_odBoxOk 4
      ⟨387, 388, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_21 :
    pcp045_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_22 :
    pcp045_odBoxOk 4
      ⟨777, 778, 128, 42, 17, 2, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s0_23 :
    pcp045_odBoxOk 4
      ⟨6224, 6225, 1024, 48, 16, 1, false⟩ = true := by
  decide +kernel
def pcp045_od4_s0_boxes : List OddFastBox :=
  [⟨80, 81, 16, 43, 14, 4, true⟩, ⟨81, 82, 16, 43, 10, 1, true⟩, ⟨82, 83, 16, 43, 10, 1, true⟩,
   ⟨83, 85, 16, 43, 15, 1, true⟩, ⟨85, 87, 16, 43, 12, 1, true⟩, ⟨87, 88, 16, 43, 9, 1, true⟩,
   ⟨88, 89, 16, 43, 11, 1, false⟩, ⟨89, 90, 16, 43, 11, 1, false⟩, ⟨90, 91, 16, 43, 11, 1, false⟩,
   ⟨91, 92, 16, 43, 11, 1, false⟩, ⟨92, 93, 16, 43, 12, 1, false⟩,
   ⟨186, 187, 32, 43, 10, 1, false⟩, ⟨187, 188, 32, 43, 10, 1, false⟩,
   ⟨188, 189, 32, 43, 11, 1, false⟩, ⟨189, 190, 32, 43, 11, 1, false⟩,
   ⟨190, 191, 32, 43, 11, 1, false⟩, ⟨191, 192, 32, 43, 12, 1, false⟩,
   ⟨384, 385, 64, 42, 11, 1, false⟩, ⟨385, 386, 64, 42, 12, 1, false⟩,
   ⟨386, 387, 64, 42, 13, 1, false⟩, ⟨387, 388, 64, 42, 14, 1, false⟩,
   ⟨776, 777, 128, 42, 13, 1, false⟩, ⟨777, 778, 128, 42, 17, 2, false⟩,
   ⟨6224, 6225, 1024, 48, 16, 1, false⟩]
theorem pcp045_od4_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 4 48 1 6225 1024 80 16 pcp045_od4_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s0_23 <|
  checkOddSegFast_nil (by decide)

theorem pcp045_od4_s0 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 4
        80 16 6225 1024) :=
  pcp045_oddSeg 4 80 16 (by decide) 6225 1024 (by decide)
    pcp045_od4_s0_boxes rfl pcp045_od4_s0_ok

theorem pcp045_od4_s1_0 :
    pcp045_odBoxOk 4
      ⟨6305, 6307, 1024, 48, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_1 :
    pcp045_odBoxOk 4
      ⟨6307, 6311, 1024, 48, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_2 :
    pcp045_odBoxOk 4
      ⟨6311, 6319, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_3 :
    pcp045_odBoxOk 4
      ⟨6319, 6335, 1024, 42, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_4 :
    pcp045_odBoxOk 4
      ⟨6335, 6351, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_5 :
    pcp045_odBoxOk 4
      ⟨6351, 6367, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_6 :
    pcp045_odBoxOk 4
      ⟨6367, 6399, 1024, 42, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_7 :
    pcp045_odBoxOk 4
      ⟨6399, 6431, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_8 :
    pcp045_odBoxOk 4
      ⟨6431, 6463, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_9 :
    pcp045_odBoxOk 4
      ⟨6463, 6495, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_10 :
    pcp045_odBoxOk 4
      ⟨6495, 6527, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_11 :
    pcp045_odBoxOk 4
      ⟨6527, 6591, 1024, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_12 :
    pcp045_odBoxOk 4
      ⟨6591, 6655, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_13 :
    pcp045_odBoxOk 4
      ⟨6655, 6719, 1024, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_14 :
    pcp045_odBoxOk 4
      ⟨6719, 6783, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_15 :
    pcp045_odBoxOk 4
      ⟨6783, 6847, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_16 :
    pcp045_odBoxOk 4
      ⟨6847, 6911, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_17 :
    pcp045_odBoxOk 4
      ⟨6911, 6975, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_18 :
    pcp045_odBoxOk 4
      ⟨6975, 7039, 1024, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_19 :
    pcp045_odBoxOk 4
      ⟨7039, 7167, 1024, 42, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_20 :
    pcp045_odBoxOk 4
      ⟨7167, 7295, 1024, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_21 :
    pcp045_odBoxOk 4
      ⟨7295, 7423, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_22 :
    pcp045_odBoxOk 4
      ⟨7423, 7551, 1024, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_23 :
    pcp045_odBoxOk 4
      ⟨7551, 7679, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_24 :
    pcp045_odBoxOk 4
      ⟨7679, 7807, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_25 :
    pcp045_odBoxOk 4
      ⟨7807, 7935, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_26 :
    pcp045_odBoxOk 4
      ⟨7935, 8063, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_27 :
    pcp045_odBoxOk 4
      ⟨8063, 8191, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_28 :
    pcp045_odBoxOk 4
      ⟨8191, 8319, 1024, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_29 :
    pcp045_odBoxOk 4
      ⟨8319, 8447, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_30 :
    pcp045_odBoxOk 4
      ⟨8447, 8575, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_31 :
    pcp045_odBoxOk 4
      ⟨8575, 8703, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_32 :
    pcp045_odBoxOk 4
      ⟨8703, 8831, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_33 :
    pcp045_odBoxOk 4
      ⟨8831, 8959, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_34 :
    pcp045_odBoxOk 4
      ⟨8959, 9087, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_35 :
    pcp045_odBoxOk 4
      ⟨9087, 9215, 1024, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_36 :
    pcp045_odBoxOk 4
      ⟨9215, 9343, 1024, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_37 :
    pcp045_odBoxOk 4
      ⟨9343, 9471, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_38 :
    pcp045_odBoxOk 4
      ⟨9471, 9599, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_39 :
    pcp045_odBoxOk 4
      ⟨9599, 9727, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_40 :
    pcp045_odBoxOk 4
      ⟨9727, 9855, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_41 :
    pcp045_odBoxOk 4
      ⟨9855, 9983, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_42 :
    pcp045_odBoxOk 4
      ⟨9983, 10111, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_43 :
    pcp045_odBoxOk 4
      ⟨10111, 10239, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_44 :
    pcp045_odBoxOk 4
      ⟨10239, 10367, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_45 :
    pcp045_odBoxOk 4
      ⟨10367, 10431, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_46 :
    pcp045_odBoxOk 4
      ⟨10431, 10495, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_47 :
    pcp045_odBoxOk 4
      ⟨10495, 10559, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_48 :
    pcp045_odBoxOk 4
      ⟨10559, 10623, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_49 :
    pcp045_odBoxOk 4
      ⟨10623, 10687, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_50 :
    pcp045_odBoxOk 4
      ⟨10687, 10751, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_51 :
    pcp045_odBoxOk 4
      ⟨10751, 10815, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_52 :
    pcp045_odBoxOk 4
      ⟨10815, 10879, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_53 :
    pcp045_odBoxOk 4
      ⟨10879, 10943, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_54 :
    pcp045_odBoxOk 4
      ⟨10943, 11007, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_55 :
    pcp045_odBoxOk 4
      ⟨11007, 11071, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_56 :
    pcp045_odBoxOk 4
      ⟨11071, 11135, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_57 :
    pcp045_odBoxOk 4
      ⟨11135, 11199, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_58 :
    pcp045_odBoxOk 4
      ⟨11199, 11263, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_59 :
    pcp045_odBoxOk 4
      ⟨11263, 11327, 1024, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_60 :
    pcp045_odBoxOk 4
      ⟨11327, 11391, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_61 :
    pcp045_odBoxOk 4
      ⟨11391, 11455, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_62 :
    pcp045_odBoxOk 4
      ⟨11455, 11519, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_63 :
    pcp045_odBoxOk 4
      ⟨11519, 11583, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_64 :
    pcp045_odBoxOk 4
      ⟨11583, 11647, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_65 :
    pcp045_odBoxOk 4
      ⟨11647, 11711, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_66 :
    pcp045_odBoxOk 4
      ⟨11711, 11775, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_67 :
    pcp045_odBoxOk 4
      ⟨11775, 11903, 1024, 37, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_68 :
    pcp045_odBoxOk 4
      ⟨11903, 12031, 1024, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_69 :
    pcp045_odBoxOk 4
      ⟨12031, 12159, 1024, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_70 :
    pcp045_odBoxOk 4
      ⟨12159, 12287, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_71 :
    pcp045_odBoxOk 4
      ⟨12287, 12415, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_72 :
    pcp045_odBoxOk 4
      ⟨12415, 12543, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_73 :
    pcp045_odBoxOk 4
      ⟨12543, 12671, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_74 :
    pcp045_odBoxOk 4
      ⟨12671, 12799, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_75 :
    pcp045_odBoxOk 4
      ⟨12799, 12927, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_76 :
    pcp045_odBoxOk 4
      ⟨12927, 13183, 1024, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_77 :
    pcp045_odBoxOk 4
      ⟨13183, 13439, 1024, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_78 :
    pcp045_odBoxOk 4
      ⟨13439, 13695, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_79 :
    pcp045_odBoxOk 4
      ⟨13695, 13951, 1024, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_80 :
    pcp045_odBoxOk 4
      ⟨13951, 14207, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_81 :
    pcp045_odBoxOk 4
      ⟨14207, 14463, 1024, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_82 :
    pcp045_odBoxOk 4
      ⟨14463, 14719, 1024, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_83 :
    pcp045_odBoxOk 4
      ⟨14719, 14975, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_84 :
    pcp045_odBoxOk 4
      ⟨14975, 15231, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_85 :
    pcp045_odBoxOk 4
      ⟨15231, 15487, 1024, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_86 :
    pcp045_odBoxOk 4
      ⟨15487, 15999, 1024, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_87 :
    pcp045_odBoxOk 4
      ⟨15999, 16511, 1024, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_88 :
    pcp045_odBoxOk 4
      ⟨16511, 17023, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_89 :
    pcp045_odBoxOk 4
      ⟨17023, 17535, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_90 :
    pcp045_odBoxOk 4
      ⟨17535, 18047, 1024, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_91 :
    pcp045_odBoxOk 4
      ⟨18047, 18559, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_92 :
    pcp045_odBoxOk 4
      ⟨18559, 19071, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_93 :
    pcp045_odBoxOk 4
      ⟨19071, 19583, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_94 :
    pcp045_odBoxOk 4
      ⟨19583, 20095, 1024, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_95 :
    pcp045_odBoxOk 4
      ⟨20095, 20607, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_96 :
    pcp045_odBoxOk 4
      ⟨20607, 21119, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_97 :
    pcp045_odBoxOk 4
      ⟨21119, 22143, 1024, 28, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_98 :
    pcp045_odBoxOk 4
      ⟨22143, 23167, 1024, 27, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_99 :
    pcp045_odBoxOk 4
      ⟨23167, 24191, 1024, 26, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_100 :
    pcp045_odBoxOk 4
      ⟨24191, 25215, 1024, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_101 :
    pcp045_odBoxOk 4
      ⟨25215, 26239, 1024, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_102 :
    pcp045_odBoxOk 4
      ⟨26239, 27263, 1024, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_103 :
    pcp045_odBoxOk 4
      ⟨27263, 28287, 1024, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_104 :
    pcp045_odBoxOk 4
      ⟨28287, 29311, 1024, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_105 :
    pcp045_odBoxOk 4
      ⟨29311, 30335, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_106 :
    pcp045_odBoxOk 4
      ⟨30335, 31359, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_107 :
    pcp045_odBoxOk 4
      ⟨31359, 32383, 1024, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_108 :
    pcp045_odBoxOk 4
      ⟨32383, 33407, 1024, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_109 :
    pcp045_odBoxOk 4
      ⟨33407, 35455, 1024, 16, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_110 :
    pcp045_odBoxOk 4
      ⟨35455, 37503, 1024, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_111 :
    pcp045_odBoxOk 4
      ⟨37503, 39551, 1024, 12, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_112 :
    pcp045_odBoxOk 4
      ⟨39551, 41599, 1024, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_113 :
    pcp045_odBoxOk 4
      ⟨41599, 43647, 1024, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_114 :
    pcp045_odBoxOk 4
      ⟨43647, 45695, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_115 :
    pcp045_odBoxOk 4
      ⟨91390, 94847, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp045_od4_s1_116 :
    pcp045_odBoxOk 4
      ⟨94847, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp045_od4_s1_boxes_c0 : List OddFastBox :=
  [⟨6305, 6307, 1024, 48, 17, 1, false⟩, ⟨6307, 6311, 1024, 48, 15, 1, false⟩,
   ⟨6311, 6319, 1024, 42, 14, 1, false⟩, ⟨6319, 6335, 1024, 42, 14, 1, false⟩,
   ⟨6335, 6351, 1024, 42, 13, 1, false⟩, ⟨6351, 6367, 1024, 42, 12, 1, false⟩,
   ⟨6367, 6399, 1024, 42, 13, 1, false⟩, ⟨6399, 6431, 1024, 42, 12, 1, false⟩,
   ⟨6431, 6463, 1024, 42, 11, 1, false⟩, ⟨6463, 6495, 1024, 42, 11, 1, false⟩,
   ⟨6495, 6527, 1024, 42, 10, 1, false⟩, ⟨6527, 6591, 1024, 42, 12, 1, false⟩,
   ⟨6591, 6655, 1024, 42, 11, 1, false⟩, ⟨6655, 6719, 1024, 42, 10, 1, false⟩,
   ⟨6719, 6783, 1024, 42, 9, 1, false⟩, ⟨6783, 6847, 1024, 42, 9, 1, false⟩,
   ⟨6847, 6911, 1024, 42, 9, 1, false⟩, ⟨6911, 6975, 1024, 42, 9, 1, false⟩,
   ⟨6975, 7039, 1024, 42, 8, 1, false⟩, ⟨7039, 7167, 1024, 42, 11, 1, false⟩,
   ⟨7167, 7295, 1024, 42, 9, 1, false⟩, ⟨7295, 7423, 1024, 41, 9, 1, false⟩,
   ⟨7423, 7551, 1024, 41, 9, 1, false⟩, ⟨7551, 7679, 1024, 41, 8, 1, false⟩,
   ⟨7679, 7807, 1024, 41, 8, 1, false⟩, ⟨7807, 7935, 1024, 41, 8, 1, false⟩,
   ⟨7935, 8063, 1024, 41, 8, 1, false⟩, ⟨8063, 8191, 1024, 41, 8, 1, false⟩,
   ⟨8191, 8319, 1024, 41, 8, 1, false⟩, ⟨8319, 8447, 1024, 40, 8, 1, false⟩,
   ⟨8447, 8575, 1024, 40, 8, 1, false⟩, ⟨8575, 8703, 1024, 40, 7, 1, false⟩,
   ⟨8703, 8831, 1024, 40, 7, 1, false⟩, ⟨8831, 8959, 1024, 40, 7, 1, false⟩,
   ⟨8959, 9087, 1024, 40, 7, 1, false⟩, ⟨9087, 9215, 1024, 40, 7, 1, false⟩,
   ⟨9215, 9343, 1024, 40, 8, 1, false⟩, ⟨9343, 9471, 1024, 39, 8, 1, false⟩,
   ⟨9471, 9599, 1024, 39, 8, 1, false⟩, ⟨9599, 9727, 1024, 39, 8, 1, false⟩,
   ⟨9727, 9855, 1024, 39, 8, 1, false⟩, ⟨9855, 9983, 1024, 39, 8, 1, false⟩,
   ⟨9983, 10111, 1024, 39, 9, 1, false⟩, ⟨10111, 10239, 1024, 39, 9, 1, false⟩,
   ⟨10239, 10367, 1024, 39, 10, 1, false⟩, ⟨10367, 10431, 1024, 38, 8, 1, false⟩,
   ⟨10431, 10495, 1024, 38, 8, 1, false⟩, ⟨10495, 10559, 1024, 38, 8, 1, false⟩,
   ⟨10559, 10623, 1024, 38, 8, 1, false⟩, ⟨10623, 10687, 1024, 38, 8, 1, false⟩,
   ⟨10687, 10751, 1024, 38, 8, 1, false⟩, ⟨10751, 10815, 1024, 38, 9, 1, false⟩,
   ⟨10815, 10879, 1024, 38, 9, 1, false⟩, ⟨10879, 10943, 1024, 38, 9, 1, false⟩,
   ⟨10943, 11007, 1024, 38, 9, 1, false⟩, ⟨11007, 11071, 1024, 38, 9, 1, false⟩,
   ⟨11071, 11135, 1024, 38, 9, 1, false⟩, ⟨11135, 11199, 1024, 38, 9, 1, false⟩,
   ⟨11199, 11263, 1024, 38, 9, 1, false⟩, ⟨11263, 11327, 1024, 38, 9, 1, false⟩]
def pcp045_od4_s1_boxes_c1 : List OddFastBox :=
  [⟨11327, 11391, 1024, 37, 9, 1, false⟩, ⟨11391, 11455, 1024, 37, 9, 1, false⟩,
   ⟨11455, 11519, 1024, 37, 8, 1, false⟩, ⟨11519, 11583, 1024, 37, 8, 1, false⟩,
   ⟨11583, 11647, 1024, 37, 8, 1, false⟩, ⟨11647, 11711, 1024, 37, 8, 1, false⟩,
   ⟨11711, 11775, 1024, 37, 7, 1, false⟩, ⟨11775, 11903, 1024, 37, 10, 1, false⟩,
   ⟨11903, 12031, 1024, 37, 9, 1, false⟩, ⟨12031, 12159, 1024, 37, 8, 1, false⟩,
   ⟨12159, 12287, 1024, 37, 7, 1, false⟩, ⟨12287, 12415, 1024, 37, 7, 1, false⟩,
   ⟨12415, 12543, 1024, 36, 7, 1, false⟩, ⟨12543, 12671, 1024, 36, 7, 1, false⟩,
   ⟨12671, 12799, 1024, 36, 7, 1, false⟩, ⟨12799, 12927, 1024, 36, 6, 1, false⟩,
   ⟨12927, 13183, 1024, 36, 9, 1, false⟩, ⟨13183, 13439, 1024, 36, 7, 1, false⟩,
   ⟨13439, 13695, 1024, 35, 7, 1, false⟩, ⟨13695, 13951, 1024, 35, 7, 1, false⟩,
   ⟨13951, 14207, 1024, 35, 6, 1, false⟩, ⟨14207, 14463, 1024, 35, 6, 1, false⟩,
   ⟨14463, 14719, 1024, 34, 6, 1, false⟩, ⟨14719, 14975, 1024, 34, 5, 1, false⟩,
   ⟨14975, 15231, 1024, 34, 5, 1, false⟩, ⟨15231, 15487, 1024, 34, 5, 1, false⟩,
   ⟨15487, 15999, 1024, 33, 8, 1, false⟩, ⟨15999, 16511, 1024, 33, 7, 1, false⟩,
   ⟨16511, 17023, 1024, 32, 6, 1, false⟩, ⟨17023, 17535, 1024, 32, 6, 1, false⟩,
   ⟨17535, 18047, 1024, 31, 6, 1, false⟩, ⟨18047, 18559, 1024, 31, 5, 1, false⟩,
   ⟨18559, 19071, 1024, 30, 5, 1, false⟩, ⟨19071, 19583, 1024, 30, 5, 1, false⟩,
   ⟨19583, 20095, 1024, 29, 5, 1, false⟩, ⟨20095, 20607, 1024, 29, 6, 0, false⟩,
   ⟨20607, 21119, 1024, 28, 5, 0, false⟩, ⟨21119, 22143, 1024, 28, 8, 1, false⟩,
   ⟨22143, 23167, 1024, 27, 6, 1, false⟩, ⟨23167, 24191, 1024, 26, 6, 1, false⟩,
   ⟨24191, 25215, 1024, 25, 6, 0, false⟩, ⟨25215, 26239, 1024, 24, 5, 0, false⟩,
   ⟨26239, 27263, 1024, 23, 5, 0, false⟩, ⟨27263, 28287, 1024, 22, 5, 0, false⟩,
   ⟨28287, 29311, 1024, 21, 5, 0, false⟩, ⟨29311, 30335, 1024, 20, 5, 0, false⟩,
   ⟨30335, 31359, 1024, 19, 5, 0, false⟩, ⟨31359, 32383, 1024, 18, 4, 0, false⟩,
   ⟨32383, 33407, 1024, 17, 4, 0, false⟩, ⟨33407, 35455, 1024, 16, 7, 1, false⟩,
   ⟨35455, 37503, 1024, 14, 6, 0, false⟩, ⟨37503, 39551, 1024, 12, 6, 0, false⟩,
   ⟨39551, 41599, 1024, 10, 5, 0, false⟩, ⟨41599, 43647, 1024, 8, 5, 0, false⟩,
   ⟨43647, 45695, 1024, 6, 5, 0, false⟩, ⟨91390, 94847, 2048, 4, 4, 0, false⟩,
   ⟨94847, 98304, 2048, 2, 2, 0, false⟩]
def pcp045_od4_s1_boxes : List OddFastBox :=
  pcp045_od4_s1_boxes_c0 ++ pcp045_od4_s1_boxes_c1
private theorem pcp045_od4_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 4 48 1 98304 2048
      11327 1024 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 4 48 1 98304 2048
      6305 1024 (pcp045_od4_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_59 <|
  hr
private theorem pcp045_od4_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 4 48 1 98304 2048
      11327 1024 pcp045_od4_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp045_od4_s1_116 <|
  checkOddSegFast_nil (by decide)
theorem pcp045_od4_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp045_pPos pcp045_pNeg pcp045_pPosCol pcp045_pNegCol
      515 517 1383 1386 1000 4 48 1 98304 2048
      6305 1024 pcp045_od4_s1_boxes = true :=
  pcp045_od4_s1_ok_s0 <|
  pcp045_od4_s1_ok_last

theorem pcp045_od4_s1 :
    OnRect 515 517 1383 1386 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp045_alpha 48 1 4
        6305 1024 98304 2048) :=
  pcp045_oddSeg 4 6305 1024 (by decide) 98304 2048 (by decide)
    pcp045_od4_s1_boxes rfl pcp045_od4_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
