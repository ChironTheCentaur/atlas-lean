/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP117Core

/-!
# Parent Odd Continuum Chunk 3 for `[1021/2000,64/125]x[253/200,127/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp117_od3_s0_0 :
    pcp117_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_1 :
    pcp117_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_2 :
    pcp117_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_3 :
    pcp117_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_4 :
    pcp117_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_5 :
    pcp117_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_6 :
    pcp117_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_7 :
    pcp117_odBoxOk 3
      ⟨136, 137, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_8 :
    pcp117_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_9 :
    pcp117_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_10 :
    pcp117_odBoxOk 3
      ⟨276, 277, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_11 :
    pcp117_odBoxOk 3
      ⟨277, 278, 64, 44, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_12 :
    pcp117_odBoxOk 3
      ⟨1112, 1113, 256, 50, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp117_od3_s0_13 :
    pcp117_odBoxOk 3
      ⟨1113, 1114, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp117_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 12, 4, true⟩, ⟨130, 131, 32, 44, 11, 1, true⟩,
   ⟨131, 132, 32, 44, 12, 1, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 12, 1, true⟩, ⟨134, 135, 32, 44, 13, 1, true⟩,
   ⟨135, 136, 32, 44, 13, 1, true⟩, ⟨136, 137, 32, 44, 15, 1, true⟩,
   ⟨274, 275, 64, 44, 13, 1, true⟩, ⟨275, 276, 64, 44, 13, 1, true⟩,
   ⟨276, 277, 64, 44, 15, 1, true⟩, ⟨277, 278, 64, 44, 17, 5, true⟩,
   ⟨1112, 1113, 256, 50, 14, 4, true⟩, ⟨1113, 1114, 256, 50, 16, 5, true⟩]
theorem pcp117_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 3 48 1 1114 256 64 16 pcp117_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s0_13 <|
  checkOddSegFast_nil (by decide)

theorem pcp117_od3_s0 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 3
        64 16 1114 256) :=
  pcp117_oddSeg 3 64 16 (by decide) 1114 256 (by decide)
    pcp117_od3_s0_boxes rfl pcp117_od3_s0_ok

theorem pcp117_od3_s1_0 :
    pcp117_odBoxOk 3
      ⟨585, 586, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_1 :
    pcp117_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_2 :
    pcp117_odBoxOk 3
      ⟨587, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_3 :
    pcp117_odBoxOk 3
      ⟨589, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_4 :
    pcp117_odBoxOk 3
      ⟨591, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_5 :
    pcp117_odBoxOk 3
      ⟨593, 595, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_6 :
    pcp117_odBoxOk 3
      ⟨595, 597, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_7 :
    pcp117_odBoxOk 3
      ⟨597, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_8 :
    pcp117_odBoxOk 3
      ⟨601, 605, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_9 :
    pcp117_odBoxOk 3
      ⟨605, 609, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_10 :
    pcp117_odBoxOk 3
      ⟨609, 613, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_11 :
    pcp117_odBoxOk 3
      ⟨613, 617, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_12 :
    pcp117_odBoxOk 3
      ⟨617, 621, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_13 :
    pcp117_odBoxOk 3
      ⟨621, 625, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_14 :
    pcp117_odBoxOk 3
      ⟨625, 629, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_15 :
    pcp117_odBoxOk 3
      ⟨629, 637, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_16 :
    pcp117_odBoxOk 3
      ⟨637, 645, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_17 :
    pcp117_odBoxOk 3
      ⟨645, 653, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_18 :
    pcp117_odBoxOk 3
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_19 :
    pcp117_odBoxOk 3
      ⟨661, 669, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_20 :
    pcp117_odBoxOk 3
      ⟨669, 677, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_21 :
    pcp117_odBoxOk 3
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_22 :
    pcp117_odBoxOk 3
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_23 :
    pcp117_odBoxOk 3
      ⟨693, 701, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_24 :
    pcp117_odBoxOk 3
      ⟨701, 709, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_25 :
    pcp117_odBoxOk 3
      ⟨709, 725, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_26 :
    pcp117_odBoxOk 3
      ⟨725, 741, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_27 :
    pcp117_odBoxOk 3
      ⟨741, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_28 :
    pcp117_odBoxOk 3
      ⟨757, 773, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_29 :
    pcp117_odBoxOk 3
      ⟨773, 789, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_30 :
    pcp117_odBoxOk 3
      ⟨789, 805, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_31 :
    pcp117_odBoxOk 3
      ⟨805, 821, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_32 :
    pcp117_odBoxOk 3
      ⟨821, 837, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_33 :
    pcp117_odBoxOk 3
      ⟨837, 853, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_34 :
    pcp117_odBoxOk 3
      ⟨853, 869, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_35 :
    pcp117_odBoxOk 3
      ⟨869, 885, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_36 :
    pcp117_odBoxOk 3
      ⟨885, 901, 128, 42, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_37 :
    pcp117_odBoxOk 3
      ⟨901, 933, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_38 :
    pcp117_odBoxOk 3
      ⟨933, 965, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_39 :
    pcp117_odBoxOk 3
      ⟨965, 997, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_40 :
    pcp117_odBoxOk 3
      ⟨997, 1029, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_41 :
    pcp117_odBoxOk 3
      ⟨1029, 1061, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_42 :
    pcp117_odBoxOk 3
      ⟨1061, 1093, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_43 :
    pcp117_odBoxOk 3
      ⟨1093, 1125, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_44 :
    pcp117_odBoxOk 3
      ⟨1125, 1157, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_45 :
    pcp117_odBoxOk 3
      ⟨1157, 1189, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_46 :
    pcp117_odBoxOk 3
      ⟨1189, 1221, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_47 :
    pcp117_odBoxOk 3
      ⟨1221, 1253, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_48 :
    pcp117_odBoxOk 3
      ⟨1253, 1285, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_49 :
    pcp117_odBoxOk 3
      ⟨1285, 1349, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_50 :
    pcp117_odBoxOk 3
      ⟨1349, 1413, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_51 :
    pcp117_odBoxOk 3
      ⟨1413, 1477, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_52 :
    pcp117_odBoxOk 3
      ⟨1477, 1541, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_53 :
    pcp117_odBoxOk 3
      ⟨1541, 1605, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_54 :
    pcp117_odBoxOk 3
      ⟨1605, 1669, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_55 :
    pcp117_odBoxOk 3
      ⟨1669, 1733, 128, 35, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_56 :
    pcp117_odBoxOk 3
      ⟨1733, 1797, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_57 :
    pcp117_odBoxOk 3
      ⟨1797, 1861, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_58 :
    pcp117_odBoxOk 3
      ⟨1861, 1925, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_59 :
    pcp117_odBoxOk 3
      ⟨1925, 1989, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_60 :
    pcp117_odBoxOk 3
      ⟨1989, 2053, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_61 :
    pcp117_odBoxOk 3
      ⟨2053, 2181, 128, 32, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_62 :
    pcp117_odBoxOk 3
      ⟨2181, 2309, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_63 :
    pcp117_odBoxOk 3
      ⟨2309, 2437, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_64 :
    pcp117_odBoxOk 3
      ⟨2437, 2565, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_65 :
    pcp117_odBoxOk 3
      ⟨2565, 2693, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_66 :
    pcp117_odBoxOk 3
      ⟨2693, 2821, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_67 :
    pcp117_odBoxOk 3
      ⟨2821, 2949, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_68 :
    pcp117_odBoxOk 3
      ⟨2949, 3077, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_69 :
    pcp117_odBoxOk 3
      ⟨3077, 3205, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_70 :
    pcp117_odBoxOk 3
      ⟨3205, 3333, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_71 :
    pcp117_odBoxOk 3
      ⟨3333, 3461, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_72 :
    pcp117_odBoxOk 3
      ⟨3461, 3589, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_73 :
    pcp117_odBoxOk 3
      ⟨3589, 3845, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_74 :
    pcp117_odBoxOk 3
      ⟨3845, 4101, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_75 :
    pcp117_odBoxOk 3
      ⟨4101, 4357, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_76 :
    pcp117_odBoxOk 3
      ⟨4357, 4613, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_77 :
    pcp117_odBoxOk 3
      ⟨4613, 4869, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_78 :
    pcp117_odBoxOk 3
      ⟨4869, 5125, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_79 :
    pcp117_odBoxOk 3
      ⟨5125, 5381, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_80 :
    pcp117_odBoxOk 3
      ⟨5381, 5637, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_81 :
    pcp117_odBoxOk 3
      ⟨11274, 11781, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
theorem pcp117_od3_s1_82 :
    pcp117_odBoxOk 3
      ⟨11781, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp117_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨585, 586, 128, 44, 15, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 589, 128, 44, 15, 1, false⟩, ⟨589, 591, 128, 44, 13, 1, false⟩,
   ⟨591, 593, 128, 44, 13, 1, false⟩, ⟨593, 595, 128, 44, 12, 1, false⟩,
   ⟨595, 597, 128, 44, 12, 1, false⟩, ⟨597, 601, 128, 44, 13, 1, false⟩,
   ⟨601, 605, 128, 44, 12, 1, false⟩, ⟨605, 609, 128, 44, 11, 1, false⟩,
   ⟨609, 613, 128, 44, 11, 1, false⟩, ⟨613, 617, 128, 44, 11, 1, false⟩,
   ⟨617, 621, 128, 44, 10, 1, false⟩, ⟨621, 625, 128, 44, 10, 1, false⟩,
   ⟨625, 629, 128, 44, 10, 1, false⟩, ⟨629, 637, 128, 44, 12, 1, false⟩,
   ⟨637, 645, 128, 44, 11, 1, false⟩, ⟨645, 653, 128, 43, 10, 1, false⟩,
   ⟨653, 661, 128, 43, 10, 1, false⟩, ⟨661, 669, 128, 43, 9, 1, false⟩,
   ⟨669, 677, 128, 43, 9, 1, false⟩, ⟨677, 685, 128, 43, 9, 1, false⟩,
   ⟨685, 693, 128, 43, 9, 1, false⟩, ⟨693, 701, 128, 43, 8, 1, false⟩,
   ⟨701, 709, 128, 43, 8, 1, false⟩, ⟨709, 725, 128, 43, 11, 1, false⟩,
   ⟨725, 741, 128, 43, 9, 1, false⟩, ⟨741, 757, 128, 43, 9, 1, false⟩,
   ⟨757, 773, 128, 43, 8, 1, false⟩, ⟨773, 789, 128, 42, 8, 1, false⟩,
   ⟨789, 805, 128, 42, 7, 1, false⟩, ⟨805, 821, 128, 42, 7, 1, false⟩,
   ⟨821, 837, 128, 42, 7, 1, false⟩, ⟨837, 853, 128, 42, 7, 1, false⟩,
   ⟨853, 869, 128, 42, 7, 1, false⟩, ⟨869, 885, 128, 42, 7, 1, false⟩,
   ⟨885, 901, 128, 42, 6, 1, false⟩, ⟨901, 933, 128, 41, 9, 1, false⟩,
   ⟨933, 965, 128, 41, 8, 1, false⟩, ⟨965, 997, 128, 41, 7, 1, false⟩,
   ⟨997, 1029, 128, 41, 7, 1, false⟩, ⟨1029, 1061, 128, 40, 6, 1, false⟩,
   ⟨1061, 1093, 128, 40, 6, 1, false⟩, ⟨1093, 1125, 128, 40, 6, 1, false⟩,
   ⟨1125, 1157, 128, 40, 5, 1, false⟩, ⟨1157, 1189, 128, 39, 5, 1, false⟩,
   ⟨1189, 1221, 128, 39, 5, 1, false⟩, ⟨1221, 1253, 128, 39, 5, 1, false⟩,
   ⟨1253, 1285, 128, 39, 5, 1, false⟩, ⟨1285, 1349, 128, 38, 8, 1, false⟩,
   ⟨1349, 1413, 128, 38, 7, 1, false⟩, ⟨1413, 1477, 128, 37, 6, 1, false⟩,
   ⟨1477, 1541, 128, 37, 5, 1, false⟩, ⟨1541, 1605, 128, 36, 5, 1, false⟩,
   ⟨1605, 1669, 128, 36, 5, 1, false⟩, ⟨1669, 1733, 128, 35, 8, 0, false⟩,
   ⟨1733, 1797, 128, 35, 6, 0, false⟩, ⟨1797, 1861, 128, 34, 5, 0, false⟩,
   ⟨1861, 1925, 128, 34, 5, 0, false⟩, ⟨1925, 1989, 128, 33, 5, 0, false⟩]
def pcp117_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨1989, 2053, 128, 33, 4, 0, false⟩, ⟨2053, 2181, 128, 32, 8, 1, false⟩,
   ⟨2181, 2309, 128, 31, 6, 1, false⟩, ⟨2309, 2437, 128, 30, 6, 0, false⟩,
   ⟨2437, 2565, 128, 29, 5, 0, false⟩, ⟨2565, 2693, 128, 28, 5, 0, false⟩,
   ⟨2693, 2821, 128, 27, 5, 0, false⟩, ⟨2821, 2949, 128, 26, 4, 0, false⟩,
   ⟨2949, 3077, 128, 25, 4, 0, false⟩, ⟨3077, 3205, 128, 24, 4, 0, false⟩,
   ⟨3205, 3333, 128, 23, 4, 0, false⟩, ⟨3333, 3461, 128, 22, 4, 0, false⟩,
   ⟨3461, 3589, 128, 21, 4, 0, false⟩, ⟨3589, 3845, 128, 20, 6, 0, false⟩,
   ⟨3845, 4101, 128, 18, 5, 0, false⟩, ⟨4101, 4357, 128, 16, 5, 0, false⟩,
   ⟨4357, 4613, 128, 14, 5, 0, false⟩, ⟨4613, 4869, 128, 12, 4, 0, false⟩,
   ⟨4869, 5125, 128, 10, 4, 0, false⟩, ⟨5125, 5381, 128, 8, 4, 0, false⟩,
   ⟨5381, 5637, 128, 6, 4, 0, false⟩, ⟨11274, 11781, 256, 4, 3, 0, false⟩,
   ⟨11781, 12288, 256, 2, 2, 0, false⟩]
def pcp117_od3_s1_boxes : List OddFastBox :=
  pcp117_od3_s1_boxes_c0 ++ pcp117_od3_s1_boxes_c1
private theorem pcp117_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 3 48 1 12288 256
      1989 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 3 48 1 12288 256
      585 128 (pcp117_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_59 <|
  hr
private theorem pcp117_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 3 48 1 12288 256
      1989 128 pcp117_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp117_od3_s1_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp117_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp117_pPos pcp117_pNeg pcp117_pPosCol pcp117_pNegCol
      1021 1024 2530 2540 2000 3 48 1 12288 256
      585 128 pcp117_od3_s1_boxes = true :=
  pcp117_od3_s1_ok_s0 <|
  pcp117_od3_s1_ok_last

theorem pcp117_od3_s1 :
    OnRect 1021 1024 2530 2540 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp117_alpha 48 1 3
        585 128 12288 256) :=
  pcp117_oddSeg 3 585 128 (by decide) 12288 256 (by decide)
    pcp117_od3_s1_boxes rfl pcp117_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
