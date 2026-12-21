/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP087Core

/-!
# Parent Odd Continuum Chunk 2 for `[64/125,1027/2000]x[87/64,273/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp087_od2_s0_0 :
    pcp087_odBoxOk 2
      ⟨24, 25, 8, 45, 11, 4, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_1 :
    pcp087_odBoxOk 2
      ⟨50, 51, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_2 :
    pcp087_odBoxOk 2
      ⟨51, 52, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_3 :
    pcp087_odBoxOk 2
      ⟨52, 53, 16, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_4 :
    pcp087_odBoxOk 2
      ⟨53, 54, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_5 :
    pcp087_odBoxOk 2
      ⟨108, 109, 32, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_6 :
    pcp087_odBoxOk 2
      ⟨109, 110, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_7 :
    pcp087_odBoxOk 2
      ⟨110, 111, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_8 :
    pcp087_odBoxOk 2
      ⟨111, 112, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_9 :
    pcp087_odBoxOk 2
      ⟨224, 225, 64, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_10 :
    pcp087_odBoxOk 2
      ⟨225, 226, 64, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_11 :
    pcp087_odBoxOk 2
      ⟨226, 227, 64, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_12 :
    pcp087_odBoxOk 2
      ⟨454, 455, 128, 45, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_13 :
    pcp087_odBoxOk 2
      ⟨455, 456, 128, 45, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_14 :
    pcp087_odBoxOk 2
      ⟨456, 457, 128, 45, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_15 :
    pcp087_odBoxOk 2
      ⟨1828, 1829, 512, 51, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s0_16 :
    pcp087_odBoxOk 2
      ⟨1829, 1830, 512, 51, 17, 2, false⟩ = true := by
  decide +kernel
def pcp087_od2_s0_boxes : List OddFastBox :=
  [⟨24, 25, 8, 45, 11, 4, true⟩, ⟨50, 51, 16, 45, 11, 1, true⟩, ⟨51, 52, 16, 45, 11, 1, true⟩,
   ⟨52, 53, 16, 45, 12, 1, true⟩, ⟨53, 54, 16, 45, 13, 1, true⟩, ⟨108, 109, 32, 45, 11, 1, true⟩,
   ⟨109, 110, 32, 45, 12, 1, true⟩, ⟨110, 111, 32, 45, 13, 1, true⟩,
   ⟨111, 112, 32, 45, 13, 1, true⟩, ⟨224, 225, 64, 45, 13, 1, false⟩,
   ⟨225, 226, 64, 45, 14, 1, false⟩, ⟨226, 227, 64, 45, 15, 1, false⟩,
   ⟨454, 455, 128, 45, 14, 1, false⟩, ⟨455, 456, 128, 45, 15, 1, false⟩,
   ⟨456, 457, 128, 45, 17, 1, false⟩, ⟨1828, 1829, 512, 51, 16, 1, false⟩,
   ⟨1829, 1830, 512, 51, 17, 2, false⟩]
theorem pcp087_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 2 48 1 1830 512 24 8 pcp087_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s0_16 <|
  checkOddSegFast_nil (by decide)

theorem pcp087_od2_s0 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 2
        24 8 1830 512) :=
  pcp087_oddSeg 2 24 8 (by decide) 1830 512 (by decide)
    pcp087_od2_s0_boxes rfl pcp087_od2_s0_ok

theorem pcp087_od2_s1_0 :
    pcp087_odBoxOk 2
      ⟨1203, 1204, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_1 :
    pcp087_odBoxOk 2
      ⟨602, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_2 :
    pcp087_odBoxOk 2
      ⟨603, 605, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_3 :
    pcp087_odBoxOk 2
      ⟨605, 607, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_4 :
    pcp087_odBoxOk 2
      ⟨607, 609, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_5 :
    pcp087_odBoxOk 2
      ⟨609, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_6 :
    pcp087_odBoxOk 2
      ⟨611, 613, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_7 :
    pcp087_odBoxOk 2
      ⟨613, 617, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_8 :
    pcp087_odBoxOk 2
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_9 :
    pcp087_odBoxOk 2
      ⟨621, 625, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_10 :
    pcp087_odBoxOk 2
      ⟨625, 629, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_11 :
    pcp087_odBoxOk 2
      ⟨629, 633, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_12 :
    pcp087_odBoxOk 2
      ⟨633, 637, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_13 :
    pcp087_odBoxOk 2
      ⟨637, 641, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_14 :
    pcp087_odBoxOk 2
      ⟨641, 645, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_15 :
    pcp087_odBoxOk 2
      ⟨645, 649, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_16 :
    pcp087_odBoxOk 2
      ⟨649, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_17 :
    pcp087_odBoxOk 2
      ⟨653, 657, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_18 :
    pcp087_odBoxOk 2
      ⟨657, 661, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_19 :
    pcp087_odBoxOk 2
      ⟨661, 665, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_20 :
    pcp087_odBoxOk 2
      ⟨665, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_21 :
    pcp087_odBoxOk 2
      ⟨669, 677, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_22 :
    pcp087_odBoxOk 2
      ⟨677, 685, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_23 :
    pcp087_odBoxOk 2
      ⟨685, 693, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_24 :
    pcp087_odBoxOk 2
      ⟨693, 701, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_25 :
    pcp087_odBoxOk 2
      ⟨701, 709, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_26 :
    pcp087_odBoxOk 2
      ⟨709, 717, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_27 :
    pcp087_odBoxOk 2
      ⟨717, 725, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_28 :
    pcp087_odBoxOk 2
      ⟨725, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_29 :
    pcp087_odBoxOk 2
      ⟨733, 741, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_30 :
    pcp087_odBoxOk 2
      ⟨741, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_31 :
    pcp087_odBoxOk 2
      ⟨749, 757, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_32 :
    pcp087_odBoxOk 2
      ⟨757, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_33 :
    pcp087_odBoxOk 2
      ⟨765, 773, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_34 :
    pcp087_odBoxOk 2
      ⟨773, 781, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_35 :
    pcp087_odBoxOk 2
      ⟨781, 789, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_36 :
    pcp087_odBoxOk 2
      ⟨789, 797, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_37 :
    pcp087_odBoxOk 2
      ⟨797, 805, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_38 :
    pcp087_odBoxOk 2
      ⟨805, 813, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_39 :
    pcp087_odBoxOk 2
      ⟨813, 821, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_40 :
    pcp087_odBoxOk 2
      ⟨821, 829, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_41 :
    pcp087_odBoxOk 2
      ⟨829, 837, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_42 :
    pcp087_odBoxOk 2
      ⟨837, 845, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_43 :
    pcp087_odBoxOk 2
      ⟨845, 853, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_44 :
    pcp087_odBoxOk 2
      ⟨853, 861, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_45 :
    pcp087_odBoxOk 2
      ⟨861, 869, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_46 :
    pcp087_odBoxOk 2
      ⟨869, 877, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_47 :
    pcp087_odBoxOk 2
      ⟨877, 885, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_48 :
    pcp087_odBoxOk 2
      ⟨885, 893, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_49 :
    pcp087_odBoxOk 2
      ⟨893, 901, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_50 :
    pcp087_odBoxOk 2
      ⟨901, 909, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_51 :
    pcp087_odBoxOk 2
      ⟨909, 925, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_52 :
    pcp087_odBoxOk 2
      ⟨925, 941, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_53 :
    pcp087_odBoxOk 2
      ⟨941, 957, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_54 :
    pcp087_odBoxOk 2
      ⟨957, 973, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_55 :
    pcp087_odBoxOk 2
      ⟨973, 989, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_56 :
    pcp087_odBoxOk 2
      ⟨989, 1005, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_57 :
    pcp087_odBoxOk 2
      ⟨1005, 1021, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_58 :
    pcp087_odBoxOk 2
      ⟨1021, 1037, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_59 :
    pcp087_odBoxOk 2
      ⟨1037, 1053, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_60 :
    pcp087_odBoxOk 2
      ⟨1053, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_61 :
    pcp087_odBoxOk 2
      ⟨1069, 1085, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_62 :
    pcp087_odBoxOk 2
      ⟨1085, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_63 :
    pcp087_odBoxOk 2
      ⟨1101, 1117, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_64 :
    pcp087_odBoxOk 2
      ⟨1117, 1133, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_65 :
    pcp087_odBoxOk 2
      ⟨1133, 1149, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_66 :
    pcp087_odBoxOk 2
      ⟨1149, 1165, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_67 :
    pcp087_odBoxOk 2
      ⟨1165, 1181, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_68 :
    pcp087_odBoxOk 2
      ⟨1181, 1197, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_69 :
    pcp087_odBoxOk 2
      ⟨1197, 1213, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_70 :
    pcp087_odBoxOk 2
      ⟨1213, 1229, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_71 :
    pcp087_odBoxOk 2
      ⟨1229, 1245, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_72 :
    pcp087_odBoxOk 2
      ⟨1245, 1277, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_73 :
    pcp087_odBoxOk 2
      ⟨1277, 1309, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_74 :
    pcp087_odBoxOk 2
      ⟨1309, 1341, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_75 :
    pcp087_odBoxOk 2
      ⟨1341, 1373, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_76 :
    pcp087_odBoxOk 2
      ⟨1373, 1405, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_77 :
    pcp087_odBoxOk 2
      ⟨1405, 1437, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_78 :
    pcp087_odBoxOk 2
      ⟨1437, 1469, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_79 :
    pcp087_odBoxOk 2
      ⟨1469, 1501, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_80 :
    pcp087_odBoxOk 2
      ⟨1501, 1533, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_81 :
    pcp087_odBoxOk 2
      ⟨1533, 1565, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_82 :
    pcp087_odBoxOk 2
      ⟨1565, 1597, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_83 :
    pcp087_odBoxOk 2
      ⟨1597, 1629, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_84 :
    pcp087_odBoxOk 2
      ⟨1629, 1661, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_85 :
    pcp087_odBoxOk 2
      ⟨1661, 1693, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_86 :
    pcp087_odBoxOk 2
      ⟨1693, 1757, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_87 :
    pcp087_odBoxOk 2
      ⟨1757, 1821, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_88 :
    pcp087_odBoxOk 2
      ⟨1821, 1885, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_89 :
    pcp087_odBoxOk 2
      ⟨1885, 1949, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_90 :
    pcp087_odBoxOk 2
      ⟨1949, 2013, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_91 :
    pcp087_odBoxOk 2
      ⟨2013, 2077, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_92 :
    pcp087_odBoxOk 2
      ⟨2077, 2141, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_93 :
    pcp087_odBoxOk 2
      ⟨2141, 2205, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_94 :
    pcp087_odBoxOk 2
      ⟨2205, 2269, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_95 :
    pcp087_odBoxOk 2
      ⟨2269, 2333, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_96 :
    pcp087_odBoxOk 2
      ⟨2333, 2397, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_97 :
    pcp087_odBoxOk 2
      ⟨2397, 2461, 128, 30, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_98 :
    pcp087_odBoxOk 2
      ⟨2461, 2589, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_99 :
    pcp087_odBoxOk 2
      ⟨2589, 2717, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_100 :
    pcp087_odBoxOk 2
      ⟨2717, 2845, 128, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_101 :
    pcp087_odBoxOk 2
      ⟨2845, 2973, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_102 :
    pcp087_odBoxOk 2
      ⟨2973, 3101, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_103 :
    pcp087_odBoxOk 2
      ⟨3101, 3229, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_104 :
    pcp087_odBoxOk 2
      ⟨3229, 3357, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_105 :
    pcp087_odBoxOk 2
      ⟨3357, 3485, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_106 :
    pcp087_odBoxOk 2
      ⟨3485, 3613, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_107 :
    pcp087_odBoxOk 2
      ⟨3613, 3741, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_108 :
    pcp087_odBoxOk 2
      ⟨3741, 3869, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_109 :
    pcp087_odBoxOk 2
      ⟨3869, 4125, 128, 18, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_110 :
    pcp087_odBoxOk 2
      ⟨4125, 4381, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_111 :
    pcp087_odBoxOk 2
      ⟨4381, 4637, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_112 :
    pcp087_odBoxOk 2
      ⟨4637, 4893, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_113 :
    pcp087_odBoxOk 2
      ⟨4893, 5149, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_114 :
    pcp087_odBoxOk 2
      ⟨5149, 5405, 128, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_115 :
    pcp087_odBoxOk 2
      ⟨5405, 5661, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_116 :
    pcp087_odBoxOk 2
      ⟨11322, 11805, 256, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp087_od2_s1_117 :
    pcp087_odBoxOk 2
      ⟨11805, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp087_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨1203, 1204, 256, 50, 14, 1, false⟩, ⟨602, 603, 128, 44, 14, 1, false⟩,
   ⟨603, 605, 128, 44, 15, 1, false⟩, ⟨605, 607, 128, 44, 13, 1, false⟩,
   ⟨607, 609, 128, 44, 13, 1, false⟩, ⟨609, 611, 128, 44, 13, 1, false⟩,
   ⟨611, 613, 128, 44, 12, 1, false⟩, ⟨613, 617, 128, 44, 15, 1, false⟩,
   ⟨617, 621, 128, 44, 13, 1, false⟩, ⟨621, 625, 128, 44, 13, 1, false⟩,
   ⟨625, 629, 128, 44, 12, 1, false⟩, ⟨629, 633, 128, 44, 12, 1, false⟩,
   ⟨633, 637, 128, 44, 11, 1, false⟩, ⟨637, 641, 128, 44, 11, 1, false⟩,
   ⟨641, 645, 128, 43, 11, 1, false⟩, ⟨645, 649, 128, 43, 11, 1, false⟩,
   ⟨649, 653, 128, 43, 11, 1, false⟩, ⟨653, 657, 128, 43, 11, 1, false⟩,
   ⟨657, 661, 128, 43, 11, 1, false⟩, ⟨661, 665, 128, 43, 10, 1, false⟩,
   ⟨665, 669, 128, 43, 10, 1, false⟩, ⟨669, 677, 128, 43, 13, 1, false⟩,
   ⟨677, 685, 128, 43, 12, 1, false⟩, ⟨685, 693, 128, 43, 11, 1, false⟩,
   ⟨693, 701, 128, 43, 11, 1, false⟩, ⟨701, 709, 128, 43, 11, 1, false⟩,
   ⟨709, 717, 128, 43, 10, 1, false⟩, ⟨717, 725, 128, 43, 10, 1, false⟩,
   ⟨725, 733, 128, 43, 10, 1, false⟩, ⟨733, 741, 128, 43, 10, 1, false⟩,
   ⟨741, 749, 128, 43, 9, 1, false⟩, ⟨749, 757, 128, 43, 9, 1, false⟩,
   ⟨757, 765, 128, 43, 9, 1, false⟩, ⟨765, 773, 128, 43, 9, 1, false⟩,
   ⟨773, 781, 128, 42, 9, 1, false⟩, ⟨781, 789, 128, 42, 9, 1, false⟩,
   ⟨789, 797, 128, 42, 9, 1, false⟩, ⟨797, 805, 128, 42, 9, 1, false⟩,
   ⟨805, 813, 128, 42, 9, 1, false⟩, ⟨813, 821, 128, 42, 9, 1, false⟩,
   ⟨821, 829, 128, 42, 9, 1, false⟩, ⟨829, 837, 128, 42, 9, 1, false⟩,
   ⟨837, 845, 128, 42, 9, 1, false⟩, ⟨845, 853, 128, 42, 9, 1, false⟩,
   ⟨853, 861, 128, 42, 8, 1, false⟩, ⟨861, 869, 128, 42, 8, 1, false⟩,
   ⟨869, 877, 128, 42, 8, 1, false⟩, ⟨877, 885, 128, 42, 8, 1, false⟩,
   ⟨885, 893, 128, 42, 8, 1, false⟩, ⟨893, 901, 128, 42, 8, 1, false⟩,
   ⟨901, 909, 128, 41, 8, 1, false⟩, ⟨909, 925, 128, 41, 11, 1, false⟩,
   ⟨925, 941, 128, 41, 10, 1, false⟩, ⟨941, 957, 128, 41, 9, 1, false⟩,
   ⟨957, 973, 128, 41, 9, 1, false⟩, ⟨973, 989, 128, 41, 9, 1, false⟩,
   ⟨989, 1005, 128, 41, 9, 1, false⟩, ⟨1005, 1021, 128, 41, 9, 1, false⟩,
   ⟨1021, 1037, 128, 41, 8, 1, false⟩, ⟨1037, 1053, 128, 40, 8, 1, false⟩]
def pcp087_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨1053, 1069, 128, 40, 7, 1, false⟩, ⟨1069, 1085, 128, 40, 7, 1, false⟩,
   ⟨1085, 1101, 128, 40, 7, 1, false⟩, ⟨1101, 1117, 128, 40, 7, 1, false⟩,
   ⟨1117, 1133, 128, 40, 7, 1, false⟩, ⟨1133, 1149, 128, 40, 7, 1, false⟩,
   ⟨1149, 1165, 128, 40, 7, 1, false⟩, ⟨1165, 1181, 128, 39, 7, 1, false⟩,
   ⟨1181, 1197, 128, 39, 7, 1, false⟩, ⟨1197, 1213, 128, 39, 7, 1, false⟩,
   ⟨1213, 1229, 128, 39, 6, 1, false⟩, ⟨1229, 1245, 128, 39, 6, 1, false⟩,
   ⟨1245, 1277, 128, 39, 9, 1, false⟩, ⟨1277, 1309, 128, 39, 8, 1, false⟩,
   ⟨1309, 1341, 128, 38, 7, 1, false⟩, ⟨1341, 1373, 128, 38, 7, 1, false⟩,
   ⟨1373, 1405, 128, 38, 7, 1, false⟩, ⟨1405, 1437, 128, 38, 6, 1, false⟩,
   ⟨1437, 1469, 128, 37, 6, 1, false⟩, ⟨1469, 1501, 128, 37, 6, 1, false⟩,
   ⟨1501, 1533, 128, 37, 5, 1, false⟩, ⟨1533, 1565, 128, 37, 5, 1, false⟩,
   ⟨1565, 1597, 128, 36, 5, 1, false⟩, ⟨1597, 1629, 128, 36, 5, 1, false⟩,
   ⟨1629, 1661, 128, 36, 5, 1, false⟩, ⟨1661, 1693, 128, 36, 5, 1, false⟩,
   ⟨1693, 1757, 128, 35, 8, 1, false⟩, ⟨1757, 1821, 128, 35, 7, 1, false⟩,
   ⟨1821, 1885, 128, 34, 6, 1, false⟩, ⟨1885, 1949, 128, 34, 5, 1, false⟩,
   ⟨1949, 2013, 128, 33, 5, 1, false⟩, ⟨2013, 2077, 128, 33, 5, 1, false⟩,
   ⟨2077, 2141, 128, 32, 5, 1, false⟩, ⟨2141, 2205, 128, 32, 5, 1, false⟩,
   ⟨2205, 2269, 128, 31, 5, 1, false⟩, ⟨2269, 2333, 128, 31, 5, 1, false⟩,
   ⟨2333, 2397, 128, 30, 5, 1, false⟩, ⟨2397, 2461, 128, 30, 4, 1, false⟩,
   ⟨2461, 2589, 128, 29, 7, 1, false⟩, ⟨2589, 2717, 128, 28, 6, 1, false⟩,
   ⟨2717, 2845, 128, 27, 5, 1, false⟩, ⟨2845, 2973, 128, 26, 6, 0, false⟩,
   ⟨2973, 3101, 128, 25, 5, 0, false⟩, ⟨3101, 3229, 128, 24, 5, 0, false⟩,
   ⟨3229, 3357, 128, 23, 5, 0, false⟩, ⟨3357, 3485, 128, 22, 5, 0, false⟩,
   ⟨3485, 3613, 128, 21, 4, 0, false⟩, ⟨3613, 3741, 128, 20, 4, 0, false⟩,
   ⟨3741, 3869, 128, 19, 4, 0, false⟩, ⟨3869, 4125, 128, 18, 7, 1, false⟩,
   ⟨4125, 4381, 128, 16, 6, 0, false⟩, ⟨4381, 4637, 128, 14, 5, 0, false⟩,
   ⟨4637, 4893, 128, 12, 5, 0, false⟩, ⟨4893, 5149, 128, 10, 5, 0, false⟩,
   ⟨5149, 5405, 128, 8, 5, 0, false⟩, ⟨5405, 5661, 128, 6, 4, 0, false⟩,
   ⟨11322, 11805, 256, 4, 4, 0, false⟩, ⟨11805, 12288, 256, 2, 2, 0, false⟩]
def pcp087_od2_s1_boxes : List OddFastBox :=
  pcp087_od2_s1_boxes_c0 ++ pcp087_od2_s1_boxes_c1
private theorem pcp087_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 2 48 1 12288 256
      1053 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 2 48 1 12288 256
      1203 256 (pcp087_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_59 <|
  hr
private theorem pcp087_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 2 48 1 12288 256
      1053 128 pcp087_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp087_od2_s1_117 <|
  checkOddSegFast_nil (by decide)
theorem pcp087_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp087_pPos pcp087_pNeg pcp087_pPosCol pcp087_pNegCol
      4096 4108 10875 10920 8000 2 48 1 12288 256
      1203 256 pcp087_od2_s1_boxes = true :=
  pcp087_od2_s1_ok_s0 <|
  pcp087_od2_s1_ok_last

theorem pcp087_od2_s1 :
    OnRect 4096 4108 10875 10920 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp087_alpha 48 1 2
        1203 256 12288 256) :=
  pcp087_oddSeg 2 1203 256 (by decide) 12288 256 (by decide)
    pcp087_od2_s1_boxes rfl pcp087_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
