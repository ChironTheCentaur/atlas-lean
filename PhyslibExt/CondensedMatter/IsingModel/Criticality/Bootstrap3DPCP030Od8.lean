/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP030Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[703/500,176/125]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp030_od8_s0_0 :
    pcp030_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_1 :
    pcp030_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_2 :
    pcp030_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_3 :
    pcp030_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_4 :
    pcp030_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_5 :
    pcp030_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_6 :
    pcp030_odBoxOk 8
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_7 :
    pcp030_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_8 :
    pcp030_odBoxOk 8
      ⟨154, 155, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_9 :
    pcp030_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_10 :
    pcp030_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_11 :
    pcp030_odBoxOk 8
      ⟨312, 313, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_12 :
    pcp030_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_13 :
    pcp030_odBoxOk 8
      ⟨314, 315, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_14 :
    pcp030_odBoxOk 8
      ⟨630, 631, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_15 :
    pcp030_odBoxOk 8
      ⟨631, 632, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_16 :
    pcp030_odBoxOk 8
      ⟨632, 633, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_17 :
    pcp030_odBoxOk 8
      ⟨633, 634, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_18 :
    pcp030_odBoxOk 8
      ⟨634, 635, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_19 :
    pcp030_odBoxOk 8
      ⟨635, 636, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_20 :
    pcp030_odBoxOk 8
      ⟨636, 637, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_21 :
    pcp030_odBoxOk 8
      ⟨637, 638, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_22 :
    pcp030_odBoxOk 8
      ⟨638, 639, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_23 :
    pcp030_odBoxOk 8
      ⟨639, 641, 64, 39, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_24 :
    pcp030_odBoxOk 8
      ⟨641, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_25 :
    pcp030_odBoxOk 8
      ⟨643, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_26 :
    pcp030_odBoxOk 8
      ⟨645, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_27 :
    pcp030_odBoxOk 8
      ⟨647, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_28 :
    pcp030_odBoxOk 8
      ⟨649, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_29 :
    pcp030_odBoxOk 8
      ⟨653, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_30 :
    pcp030_odBoxOk 8
      ⟨657, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_31 :
    pcp030_odBoxOk 8
      ⟨661, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_32 :
    pcp030_odBoxOk 8
      ⟨665, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_33 :
    pcp030_odBoxOk 8
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_34 :
    pcp030_odBoxOk 8
      ⟨673, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_35 :
    pcp030_odBoxOk 8
      ⟨681, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_36 :
    pcp030_odBoxOk 8
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_37 :
    pcp030_odBoxOk 8
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_38 :
    pcp030_odBoxOk 8
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_39 :
    pcp030_odBoxOk 8
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_40 :
    pcp030_odBoxOk 8
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_41 :
    pcp030_odBoxOk 8
      ⟨729, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_42 :
    pcp030_odBoxOk 8
      ⟨745, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_43 :
    pcp030_odBoxOk 8
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_44 :
    pcp030_odBoxOk 8
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_45 :
    pcp030_odBoxOk 8
      ⟨793, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_46 :
    pcp030_odBoxOk 8
      ⟨809, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_47 :
    pcp030_odBoxOk 8
      ⟨825, 841, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_48 :
    pcp030_odBoxOk 8
      ⟨841, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_49 :
    pcp030_odBoxOk 8
      ⟨857, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_50 :
    pcp030_odBoxOk 8
      ⟨873, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_51 :
    pcp030_odBoxOk 8
      ⟨905, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_52 :
    pcp030_odBoxOk 8
      ⟨937, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_53 :
    pcp030_odBoxOk 8
      ⟨969, 1001, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_54 :
    pcp030_odBoxOk 8
      ⟨1001, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_55 :
    pcp030_odBoxOk 8
      ⟨1033, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_56 :
    pcp030_odBoxOk 8
      ⟨1065, 1097, 64, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_57 :
    pcp030_odBoxOk 8
      ⟨1097, 1129, 64, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_58 :
    pcp030_odBoxOk 8
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_59 :
    pcp030_odBoxOk 8
      ⟨1161, 1225, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_60 :
    pcp030_odBoxOk 8
      ⟨1225, 1289, 64, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_61 :
    pcp030_odBoxOk 8
      ⟨1289, 1353, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_62 :
    pcp030_odBoxOk 8
      ⟨1353, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_63 :
    pcp030_odBoxOk 8
      ⟨1417, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_64 :
    pcp030_odBoxOk 8
      ⟨1481, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_65 :
    pcp030_odBoxOk 8
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_66 :
    pcp030_odBoxOk 8
      ⟨1609, 1673, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_67 :
    pcp030_odBoxOk 8
      ⟨1673, 1801, 64, 22, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_68 :
    pcp030_odBoxOk 8
      ⟨1801, 1929, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_69 :
    pcp030_odBoxOk 8
      ⟨1929, 2057, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_70 :
    pcp030_odBoxOk 8
      ⟨2057, 2185, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_71 :
    pcp030_odBoxOk 8
      ⟨2185, 2313, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_72 :
    pcp030_odBoxOk 8
      ⟨2313, 2441, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_73 :
    pcp030_odBoxOk 8
      ⟨2441, 2569, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_74 :
    pcp030_odBoxOk 8
      ⟨2569, 2697, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_75 :
    pcp030_odBoxOk 8
      ⟨2697, 2953, 64, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp030_od8_s0_76 :
    pcp030_odBoxOk 8
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp030_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 10, 1, true⟩, ⟨73, 74, 8, 39, 10, 1, true⟩, ⟨148, 149, 16, 39, 8, 1, true⟩,
   ⟨149, 150, 16, 39, 8, 1, true⟩, ⟨150, 151, 16, 39, 8, 1, true⟩, ⟨151, 152, 16, 39, 9, 1, true⟩,
   ⟨152, 153, 16, 39, 10, 1, false⟩, ⟨153, 154, 16, 39, 10, 1, false⟩,
   ⟨154, 155, 16, 39, 12, 1, false⟩, ⟨310, 311, 32, 39, 9, 1, false⟩,
   ⟨311, 312, 32, 39, 9, 1, false⟩, ⟨312, 313, 32, 39, 10, 1, false⟩,
   ⟨313, 314, 32, 39, 10, 1, false⟩, ⟨314, 315, 32, 39, 11, 1, false⟩,
   ⟨630, 631, 64, 39, 10, 1, false⟩, ⟨631, 632, 64, 39, 11, 1, false⟩,
   ⟨632, 633, 64, 39, 11, 1, false⟩, ⟨633, 634, 64, 39, 11, 1, false⟩,
   ⟨634, 635, 64, 39, 11, 1, false⟩, ⟨635, 636, 64, 39, 11, 1, false⟩,
   ⟨636, 637, 64, 39, 11, 1, false⟩, ⟨637, 638, 64, 39, 11, 1, false⟩,
   ⟨638, 639, 64, 39, 11, 1, false⟩, ⟨639, 641, 64, 39, 13, 1, false⟩,
   ⟨641, 643, 64, 38, 11, 1, false⟩, ⟨643, 645, 64, 38, 10, 1, false⟩,
   ⟨645, 647, 64, 38, 9, 1, false⟩, ⟨647, 649, 64, 38, 9, 1, false⟩,
   ⟨649, 653, 64, 38, 11, 1, false⟩, ⟨653, 657, 64, 38, 9, 1, false⟩,
   ⟨657, 661, 64, 38, 9, 1, false⟩, ⟨661, 665, 64, 38, 8, 1, false⟩,
   ⟨665, 669, 64, 38, 8, 1, false⟩, ⟨669, 673, 64, 38, 7, 1, false⟩,
   ⟨673, 681, 64, 38, 9, 1, false⟩, ⟨681, 689, 64, 38, 8, 1, false⟩,
   ⟨689, 697, 64, 38, 7, 1, false⟩, ⟨697, 705, 64, 38, 7, 1, false⟩,
   ⟨705, 713, 64, 37, 7, 1, false⟩, ⟨713, 721, 64, 37, 7, 1, false⟩,
   ⟨721, 729, 64, 37, 7, 1, false⟩, ⟨729, 745, 64, 37, 9, 1, false⟩,
   ⟨745, 761, 64, 37, 7, 1, false⟩, ⟨761, 777, 64, 37, 7, 1, false⟩,
   ⟨777, 793, 64, 36, 7, 1, false⟩, ⟨793, 809, 64, 36, 6, 1, false⟩,
   ⟨809, 825, 64, 36, 6, 1, false⟩, ⟨825, 841, 64, 36, 6, 1, false⟩,
   ⟨841, 857, 64, 35, 5, 1, false⟩, ⟨857, 873, 64, 35, 5, 1, false⟩,
   ⟨873, 905, 64, 35, 8, 1, false⟩, ⟨905, 937, 64, 34, 7, 1, false⟩,
   ⟨937, 969, 64, 34, 6, 1, false⟩, ⟨969, 1001, 64, 33, 6, 1, false⟩,
   ⟨1001, 1033, 64, 33, 5, 1, false⟩, ⟨1033, 1065, 64, 32, 5, 1, false⟩,
   ⟨1065, 1097, 64, 32, 7, 0, false⟩, ⟨1097, 1129, 64, 31, 6, 0, false⟩,
   ⟨1129, 1161, 64, 31, 5, 0, false⟩, ⟨1161, 1225, 64, 30, 7, 1, false⟩,
   ⟨1225, 1289, 64, 29, 8, 0, false⟩, ⟨1289, 1353, 64, 28, 6, 0, false⟩,
   ⟨1353, 1417, 64, 27, 5, 0, false⟩, ⟨1417, 1481, 64, 26, 5, 0, false⟩,
   ⟨1481, 1545, 64, 25, 5, 0, false⟩, ⟨1545, 1609, 64, 24, 5, 0, false⟩,
   ⟨1609, 1673, 64, 23, 4, 0, false⟩, ⟨1673, 1801, 64, 22, 8, 0, false⟩,
   ⟨1801, 1929, 64, 20, 6, 0, false⟩, ⟨1929, 2057, 64, 18, 5, 0, false⟩,
   ⟨2057, 2185, 64, 16, 5, 0, false⟩, ⟨2185, 2313, 64, 14, 5, 0, false⟩,
   ⟨2313, 2441, 64, 12, 5, 0, false⟩, ⟨2441, 2569, 64, 10, 4, 0, false⟩,
   ⟨2569, 2697, 64, 8, 4, 0, false⟩, ⟨2697, 2953, 64, 6, 6, 0, false⟩,
   ⟨2953, 3072, 64, 2, 2, 0, false⟩]
theorem pcp030_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp030_pPos pcp030_pNeg pcp030_pPosCol pcp030_pNegCol
      515 517 1406 1408 1000 8 48 1 3072 64 72 8 pcp030_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp030_od8_s0_76 <|
  checkOddSegFast_nil (by decide)

theorem pcp030_od8_s0 :
    OnRect 515 517 1406 1408 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp030_alpha 48 1 8
        72 8 3072 64) :=
  pcp030_oddSeg 8 72 8 (by decide) 3072 64 (by decide)
    pcp030_od8_s0_boxes rfl pcp030_od8_s0_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
