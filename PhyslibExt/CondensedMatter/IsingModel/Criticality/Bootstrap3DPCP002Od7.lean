/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 7 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od7_s0_0 :
    pcp002_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_1 :
    pcp002_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_2 :
    pcp002_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_3 :
    pcp002_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_4 :
    pcp002_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_5 :
    pcp002_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_6 :
    pcp002_odBoxOk 7
      ⟨136, 137, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_7 :
    pcp002_odBoxOk 7
      ⟨274, 275, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_8 :
    pcp002_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_9 :
    pcp002_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_10 :
    pcp002_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_11 :
    pcp002_odBoxOk 7
      ⟨278, 279, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_12 :
    pcp002_odBoxOk 7
      ⟨279, 280, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_13 :
    pcp002_odBoxOk 7
      ⟨560, 561, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_14 :
    pcp002_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_15 :
    pcp002_odBoxOk 7
      ⟨562, 563, 64, 40, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_16 :
    pcp002_odBoxOk 7
      ⟨1126, 1127, 128, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_17 :
    pcp002_odBoxOk 7
      ⟨2254, 2255, 256, 46, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_18 :
    pcp002_odBoxOk 7
      ⟨2255, 2256, 256, 46, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s0_19 :
    pcp002_odBoxOk 7
      ⟨9024, 9025, 1024, 46, 16, 2, false⟩ = true := by
  decide +kernel
def pcp002_od7_s0_boxes : List OddFastBox :=
  [⟨64, 65, 8, 40, 11, 1, true⟩, ⟨65, 66, 8, 40, 10, 1, true⟩, ⟨132, 133, 16, 40, 8, 1, true⟩,
   ⟨133, 134, 16, 40, 9, 1, true⟩, ⟨134, 135, 16, 40, 9, 1, true⟩, ⟨135, 136, 16, 40, 9, 1, true⟩,
   ⟨136, 137, 16, 40, 12, 1, false⟩, ⟨274, 275, 32, 40, 9, 1, false⟩,
   ⟨275, 276, 32, 40, 10, 1, false⟩, ⟨276, 277, 32, 40, 10, 1, false⟩,
   ⟨277, 278, 32, 40, 10, 1, false⟩, ⟨278, 279, 32, 40, 11, 1, false⟩,
   ⟨279, 280, 32, 40, 13, 1, false⟩, ⟨560, 561, 64, 40, 11, 1, false⟩,
   ⟨561, 562, 64, 40, 12, 1, false⟩, ⟨562, 563, 64, 40, 16, 1, false⟩,
   ⟨1126, 1127, 128, 40, 14, 1, false⟩, ⟨2254, 2255, 256, 46, 14, 1, false⟩,
   ⟨2255, 2256, 256, 46, 17, 1, false⟩, ⟨9024, 9025, 1024, 46, 16, 2, false⟩]
theorem pcp002_od7_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 7 48 1 9025 1024 64 8 pcp002_od7_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od7_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 7
        64 8 9025 1024) :=
  pcp002_oddSeg 7 64 8 (by decide) 9025 1024 (by decide)
    pcp002_od7_s0_boxes rfl pcp002_od7_s0_ok

theorem pcp002_od7_s1_0 :
    pcp002_odBoxOk 7
      ⟨9041, 9043, 1024, 46, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_1 :
    pcp002_odBoxOk 7
      ⟨9043, 9047, 1024, 46, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_2 :
    pcp002_odBoxOk 7
      ⟨9047, 9055, 1024, 40, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_3 :
    pcp002_odBoxOk 7
      ⟨9055, 9063, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_4 :
    pcp002_odBoxOk 7
      ⟨9063, 9079, 1024, 40, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_5 :
    pcp002_odBoxOk 7
      ⟨9079, 9095, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_6 :
    pcp002_odBoxOk 7
      ⟨9095, 9111, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_7 :
    pcp002_odBoxOk 7
      ⟨9111, 9143, 1024, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_8 :
    pcp002_odBoxOk 7
      ⟨9143, 9175, 1024, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_9 :
    pcp002_odBoxOk 7
      ⟨9175, 9207, 1024, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_10 :
    pcp002_odBoxOk 7
      ⟨9207, 9239, 1024, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_11 :
    pcp002_odBoxOk 7
      ⟨9239, 9303, 1024, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_12 :
    pcp002_odBoxOk 7
      ⟨9303, 9367, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_13 :
    pcp002_odBoxOk 7
      ⟨9367, 9431, 1024, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_14 :
    pcp002_odBoxOk 7
      ⟨9431, 9495, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_15 :
    pcp002_odBoxOk 7
      ⟨9495, 9559, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_16 :
    pcp002_odBoxOk 7
      ⟨9559, 9687, 1024, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_17 :
    pcp002_odBoxOk 7
      ⟨9687, 9815, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_18 :
    pcp002_odBoxOk 7
      ⟨9815, 9943, 1024, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_19 :
    pcp002_odBoxOk 7
      ⟨9943, 10071, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_20 :
    pcp002_odBoxOk 7
      ⟨10071, 10199, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_21 :
    pcp002_odBoxOk 7
      ⟨10199, 10327, 1024, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_22 :
    pcp002_odBoxOk 7
      ⟨10327, 10455, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_23 :
    pcp002_odBoxOk 7
      ⟨10455, 10583, 1024, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_24 :
    pcp002_odBoxOk 7
      ⟨10583, 10839, 1024, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_25 :
    pcp002_odBoxOk 7
      ⟨10839, 11095, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_26 :
    pcp002_odBoxOk 7
      ⟨11095, 11351, 1024, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_27 :
    pcp002_odBoxOk 7
      ⟨11351, 11607, 1024, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_28 :
    pcp002_odBoxOk 7
      ⟨11607, 11863, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_29 :
    pcp002_odBoxOk 7
      ⟨11863, 12119, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_30 :
    pcp002_odBoxOk 7
      ⟨12119, 12375, 1024, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_31 :
    pcp002_odBoxOk 7
      ⟨12375, 12631, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_32 :
    pcp002_odBoxOk 7
      ⟨12631, 12887, 1024, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_33 :
    pcp002_odBoxOk 7
      ⟨12887, 13143, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_34 :
    pcp002_odBoxOk 7
      ⟨13143, 13399, 1024, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_35 :
    pcp002_odBoxOk 7
      ⟨13399, 13655, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_36 :
    pcp002_odBoxOk 7
      ⟨13655, 13911, 1024, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_37 :
    pcp002_odBoxOk 7
      ⟨13911, 14423, 1024, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_38 :
    pcp002_odBoxOk 7
      ⟨14423, 14935, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_39 :
    pcp002_odBoxOk 7
      ⟨14935, 15447, 1024, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_40 :
    pcp002_odBoxOk 7
      ⟨15447, 15959, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_41 :
    pcp002_odBoxOk 7
      ⟨15959, 16471, 1024, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_42 :
    pcp002_odBoxOk 7
      ⟨16471, 16983, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_43 :
    pcp002_odBoxOk 7
      ⟨16983, 17495, 1024, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_44 :
    pcp002_odBoxOk 7
      ⟨17495, 18007, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_45 :
    pcp002_odBoxOk 7
      ⟨18007, 18519, 1024, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_46 :
    pcp002_odBoxOk 7
      ⟨18519, 19031, 1024, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_47 :
    pcp002_odBoxOk 7
      ⟨19031, 19543, 1024, 30, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_48 :
    pcp002_odBoxOk 7
      ⟨19543, 20055, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_49 :
    pcp002_odBoxOk 7
      ⟨20055, 20567, 1024, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_50 :
    pcp002_odBoxOk 7
      ⟨20567, 21079, 1024, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_51 :
    pcp002_odBoxOk 7
      ⟨21079, 21591, 1024, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_52 :
    pcp002_odBoxOk 7
      ⟨21591, 22103, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_53 :
    pcp002_odBoxOk 7
      ⟨22103, 22615, 1024, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_54 :
    pcp002_odBoxOk 7
      ⟨22615, 23127, 1024, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_55 :
    pcp002_odBoxOk 7
      ⟨23127, 24151, 1024, 26, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_56 :
    pcp002_odBoxOk 7
      ⟨24151, 25175, 1024, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_57 :
    pcp002_odBoxOk 7
      ⟨25175, 26199, 1024, 24, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_58 :
    pcp002_odBoxOk 7
      ⟨26199, 27223, 1024, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_59 :
    pcp002_odBoxOk 7
      ⟨27223, 28247, 1024, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_60 :
    pcp002_odBoxOk 7
      ⟨28247, 29271, 1024, 21, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_61 :
    pcp002_odBoxOk 7
      ⟨29271, 30295, 1024, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_62 :
    pcp002_odBoxOk 7
      ⟨30295, 31319, 1024, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_63 :
    pcp002_odBoxOk 7
      ⟨31319, 32343, 1024, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_64 :
    pcp002_odBoxOk 7
      ⟨32343, 33367, 1024, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_65 :
    pcp002_odBoxOk 7
      ⟨33367, 34391, 1024, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_66 :
    pcp002_odBoxOk 7
      ⟨34391, 35415, 1024, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_67 :
    pcp002_odBoxOk 7
      ⟨35415, 36439, 1024, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_68 :
    pcp002_odBoxOk 7
      ⟨36439, 37463, 1024, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_69 :
    pcp002_odBoxOk 7
      ⟨37463, 39511, 1024, 12, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_70 :
    pcp002_odBoxOk 7
      ⟨39511, 41559, 1024, 10, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_71 :
    pcp002_odBoxOk 7
      ⟨41559, 43607, 1024, 8, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_72 :
    pcp002_odBoxOk 7
      ⟨43607, 45655, 1024, 6, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_73 :
    pcp002_odBoxOk 7
      ⟨91310, 94807, 2048, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od7_s1_74 :
    pcp002_odBoxOk 7
      ⟨94807, 98304, 2048, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp002_od7_s1_boxes : List OddFastBox :=
  [⟨9041, 9043, 1024, 46, 18, 1, false⟩, ⟨9043, 9047, 1024, 46, 15, 1, false⟩,
   ⟨9047, 9055, 1024, 40, 14, 1, false⟩, ⟨9055, 9063, 1024, 40, 13, 1, false⟩,
   ⟨9063, 9079, 1024, 40, 13, 1, false⟩, ⟨9079, 9095, 1024, 40, 12, 1, false⟩,
   ⟨9095, 9111, 1024, 40, 11, 1, false⟩, ⟨9111, 9143, 1024, 40, 12, 1, false⟩,
   ⟨9143, 9175, 1024, 40, 11, 1, false⟩, ⟨9175, 9207, 1024, 40, 10, 1, false⟩,
   ⟨9207, 9239, 1024, 40, 9, 1, false⟩, ⟨9239, 9303, 1024, 39, 11, 1, false⟩,
   ⟨9303, 9367, 1024, 39, 9, 1, false⟩, ⟨9367, 9431, 1024, 39, 9, 1, false⟩,
   ⟨9431, 9495, 1024, 39, 8, 1, false⟩, ⟨9495, 9559, 1024, 39, 8, 1, false⟩,
   ⟨9559, 9687, 1024, 39, 10, 1, false⟩, ⟨9687, 9815, 1024, 39, 8, 1, false⟩,
   ⟨9815, 9943, 1024, 39, 8, 1, false⟩, ⟨9943, 10071, 1024, 39, 7, 1, false⟩,
   ⟨10071, 10199, 1024, 39, 7, 1, false⟩, ⟨10199, 10327, 1024, 39, 7, 1, false⟩,
   ⟨10327, 10455, 1024, 38, 7, 1, false⟩, ⟨10455, 10583, 1024, 38, 6, 1, false⟩,
   ⟨10583, 10839, 1024, 38, 8, 1, false⟩, ⟨10839, 11095, 1024, 38, 7, 1, false⟩,
   ⟨11095, 11351, 1024, 38, 7, 1, false⟩, ⟨11351, 11607, 1024, 37, 7, 1, false⟩,
   ⟨11607, 11863, 1024, 37, 6, 1, false⟩, ⟨11863, 12119, 1024, 37, 6, 1, false⟩,
   ⟨12119, 12375, 1024, 37, 6, 1, false⟩, ⟨12375, 12631, 1024, 36, 6, 1, false⟩,
   ⟨12631, 12887, 1024, 36, 6, 1, false⟩, ⟨12887, 13143, 1024, 36, 5, 1, false⟩,
   ⟨13143, 13399, 1024, 36, 5, 1, false⟩, ⟨13399, 13655, 1024, 35, 5, 1, false⟩,
   ⟨13655, 13911, 1024, 35, 5, 1, false⟩, ⟨13911, 14423, 1024, 35, 9, 1, false⟩,
   ⟨14423, 14935, 1024, 34, 7, 1, false⟩, ⟨14935, 15447, 1024, 34, 7, 1, false⟩,
   ⟨15447, 15959, 1024, 33, 6, 1, false⟩, ⟨15959, 16471, 1024, 33, 6, 1, false⟩,
   ⟨16471, 16983, 1024, 32, 6, 1, false⟩, ⟨16983, 17495, 1024, 32, 6, 1, false⟩,
   ⟨17495, 18007, 1024, 31, 5, 1, false⟩, ⟨18007, 18519, 1024, 31, 5, 1, false⟩,
   ⟨18519, 19031, 1024, 30, 5, 1, false⟩, ⟨19031, 19543, 1024, 30, 8, 0, false⟩,
   ⟨19543, 20055, 1024, 29, 6, 0, false⟩, ⟨20055, 20567, 1024, 29, 6, 0, false⟩,
   ⟨20567, 21079, 1024, 28, 6, 0, false⟩, ⟨21079, 21591, 1024, 28, 5, 0, false⟩,
   ⟨21591, 22103, 1024, 27, 5, 0, false⟩, ⟨22103, 22615, 1024, 27, 5, 0, false⟩,
   ⟨22615, 23127, 1024, 26, 5, 0, false⟩, ⟨23127, 24151, 1024, 26, 8, 1, false⟩,
   ⟨24151, 25175, 1024, 25, 6, 1, false⟩, ⟨25175, 26199, 1024, 24, 7, 0, false⟩,
   ⟨26199, 27223, 1024, 23, 6, 0, false⟩, ⟨27223, 28247, 1024, 22, 6, 0, false⟩,
   ⟨28247, 29271, 1024, 21, 6, 0, false⟩, ⟨29271, 30295, 1024, 20, 5, 0, false⟩,
   ⟨30295, 31319, 1024, 19, 5, 0, false⟩, ⟨31319, 32343, 1024, 18, 5, 0, false⟩,
   ⟨32343, 33367, 1024, 17, 5, 0, false⟩, ⟨33367, 34391, 1024, 16, 5, 0, false⟩,
   ⟨34391, 35415, 1024, 15, 5, 0, false⟩, ⟨35415, 36439, 1024, 14, 5, 0, false⟩,
   ⟨36439, 37463, 1024, 13, 5, 0, false⟩, ⟨37463, 39511, 1024, 12, 8, 1, false⟩,
   ⟨39511, 41559, 1024, 10, 6, 0, false⟩, ⟨41559, 43607, 1024, 8, 6, 0, false⟩,
   ⟨43607, 45655, 1024, 6, 5, 0, false⟩, ⟨91310, 94807, 2048, 4, 4, 0, false⟩,
   ⟨94807, 98304, 2048, 2, 2, 0, false⟩]
theorem pcp002_od7_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 7 48 1 98304 2048 9041 1024 pcp002_od7_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od7_s1_74 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od7_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 7
        9041 1024 98304 2048) :=
  pcp002_oddSeg 7 9041 1024 (by decide) 98304 2048 (by decide)
    pcp002_od7_s1_boxes rfl pcp002_od7_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
