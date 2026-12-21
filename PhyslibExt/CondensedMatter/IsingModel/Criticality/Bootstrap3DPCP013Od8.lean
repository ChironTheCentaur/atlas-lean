/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP013Core

/-!
# Parent Odd Continuum Chunk 8 for `[103/200,517/1000]x[34/25,1093/800]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp013_od8_s0_0 :
    pcp013_odBoxOk 8
      ⟨72, 73, 8, 39, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_1 :
    pcp013_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_2 :
    pcp013_odBoxOk 8
      ⟨148, 149, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_3 :
    pcp013_odBoxOk 8
      ⟨149, 150, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_4 :
    pcp013_odBoxOk 8
      ⟨150, 151, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_5 :
    pcp013_odBoxOk 8
      ⟨151, 152, 16, 39, 7, 1, true⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_6 :
    pcp013_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_7 :
    pcp013_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_8 :
    pcp013_odBoxOk 8
      ⟨154, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_9 :
    pcp013_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_10 :
    pcp013_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_11 :
    pcp013_odBoxOk 8
      ⟨314, 315, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_12 :
    pcp013_odBoxOk 8
      ⟨315, 316, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_13 :
    pcp013_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_14 :
    pcp013_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_15 :
    pcp013_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_16 :
    pcp013_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_17 :
    pcp013_odBoxOk 8
      ⟨320, 321, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_18 :
    pcp013_odBoxOk 8
      ⟨642, 643, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_19 :
    pcp013_odBoxOk 8
      ⟨643, 644, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_20 :
    pcp013_odBoxOk 8
      ⟨644, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_21 :
    pcp013_odBoxOk 8
      ⟨645, 646, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_22 :
    pcp013_odBoxOk 8
      ⟨646, 647, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_23 :
    pcp013_odBoxOk 8
      ⟨1294, 1295, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_24 :
    pcp013_odBoxOk 8
      ⟨1295, 1296, 128, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_25 :
    pcp013_odBoxOk 8
      ⟨2592, 2593, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s0_26 :
    pcp013_odBoxOk 8
      ⟨2593, 2594, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
def pcp013_od8_s0_boxes : List OddFastBox :=
  [⟨72, 73, 8, 39, 13, 1, true⟩, ⟨73, 74, 8, 39, 10, 1, true⟩, ⟨148, 149, 16, 39, 7, 1, true⟩,
   ⟨149, 150, 16, 39, 7, 1, true⟩, ⟨150, 151, 16, 39, 7, 1, true⟩, ⟨151, 152, 16, 39, 7, 1, true⟩,
   ⟨152, 153, 16, 39, 8, 1, false⟩, ⟨153, 154, 16, 39, 8, 1, false⟩,
   ⟨154, 155, 16, 39, 9, 1, false⟩, ⟨155, 156, 16, 39, 9, 1, false⟩,
   ⟨156, 157, 16, 39, 9, 1, false⟩, ⟨314, 315, 32, 39, 8, 1, false⟩,
   ⟨315, 316, 32, 39, 9, 1, false⟩, ⟨316, 317, 32, 39, 9, 1, false⟩,
   ⟨317, 318, 32, 39, 9, 1, false⟩, ⟨318, 319, 32, 39, 9, 1, false⟩,
   ⟨319, 320, 32, 39, 9, 1, false⟩, ⟨320, 321, 32, 38, 11, 1, false⟩,
   ⟨642, 643, 64, 38, 9, 1, false⟩, ⟨643, 644, 64, 38, 10, 1, false⟩,
   ⟨644, 645, 64, 38, 10, 1, false⟩, ⟨645, 646, 64, 38, 11, 1, false⟩,
   ⟨646, 647, 64, 38, 11, 1, false⟩, ⟨1294, 1295, 128, 38, 11, 1, false⟩,
   ⟨1295, 1296, 128, 38, 12, 1, false⟩, ⟨2592, 2593, 256, 44, 12, 1, false⟩,
   ⟨2593, 2594, 256, 44, 15, 1, false⟩]
theorem pcp013_od8_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 8 48 1 2594 256 72 8 pcp013_od8_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s0_26 <|
  checkOddSegFast_nil (by decide)

theorem pcp013_od8_s0 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 8
        72 8 2594 256) :=
  pcp013_oddSeg 8 72 8 (by decide) 2594 256 (by decide)
    pcp013_od8_s0_boxes rfl pcp013_od8_s0_ok

theorem pcp013_od8_s1_0 :
    pcp013_odBoxOk 8
      ⟨1313, 1314, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_1 :
    pcp013_odBoxOk 8
      ⟨657, 658, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_2 :
    pcp013_odBoxOk 8
      ⟨658, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_3 :
    pcp013_odBoxOk 8
      ⟨659, 660, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_4 :
    pcp013_odBoxOk 8
      ⟨660, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_5 :
    pcp013_odBoxOk 8
      ⟨661, 663, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_6 :
    pcp013_odBoxOk 8
      ⟨663, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_7 :
    pcp013_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_8 :
    pcp013_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_9 :
    pcp013_odBoxOk 8
      ⟨669, 671, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_10 :
    pcp013_odBoxOk 8
      ⟨671, 673, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_11 :
    pcp013_odBoxOk 8
      ⟨673, 675, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_12 :
    pcp013_odBoxOk 8
      ⟨675, 677, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_13 :
    pcp013_odBoxOk 8
      ⟨677, 681, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_14 :
    pcp013_odBoxOk 8
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_15 :
    pcp013_odBoxOk 8
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_16 :
    pcp013_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_17 :
    pcp013_odBoxOk 8
      ⟨693, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_18 :
    pcp013_odBoxOk 8
      ⟨697, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_19 :
    pcp013_odBoxOk 8
      ⟨701, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_20 :
    pcp013_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_21 :
    pcp013_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_22 :
    pcp013_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_23 :
    pcp013_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_24 :
    pcp013_odBoxOk 8
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_25 :
    pcp013_odBoxOk 8
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_26 :
    pcp013_odBoxOk 8
      ⟨729, 737, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_27 :
    pcp013_odBoxOk 8
      ⟨737, 745, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_28 :
    pcp013_odBoxOk 8
      ⟨745, 753, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_29 :
    pcp013_odBoxOk 8
      ⟨753, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_30 :
    pcp013_odBoxOk 8
      ⟨761, 769, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_31 :
    pcp013_odBoxOk 8
      ⟨769, 777, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_32 :
    pcp013_odBoxOk 8
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_33 :
    pcp013_odBoxOk 8
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_34 :
    pcp013_odBoxOk 8
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_35 :
    pcp013_odBoxOk 8
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_36 :
    pcp013_odBoxOk 8
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_37 :
    pcp013_odBoxOk 8
      ⟨817, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_38 :
    pcp013_odBoxOk 8
      ⟨825, 833, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_39 :
    pcp013_odBoxOk 8
      ⟨833, 841, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_40 :
    pcp013_odBoxOk 8
      ⟨841, 849, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_41 :
    pcp013_odBoxOk 8
      ⟨849, 857, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_42 :
    pcp013_odBoxOk 8
      ⟨857, 865, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_43 :
    pcp013_odBoxOk 8
      ⟨865, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_44 :
    pcp013_odBoxOk 8
      ⟨873, 881, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_45 :
    pcp013_odBoxOk 8
      ⟨881, 889, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_46 :
    pcp013_odBoxOk 8
      ⟨889, 897, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_47 :
    pcp013_odBoxOk 8
      ⟨897, 905, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_48 :
    pcp013_odBoxOk 8
      ⟨905, 913, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_49 :
    pcp013_odBoxOk 8
      ⟨913, 921, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_50 :
    pcp013_odBoxOk 8
      ⟨921, 937, 64, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_51 :
    pcp013_odBoxOk 8
      ⟨937, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_52 :
    pcp013_odBoxOk 8
      ⟨953, 969, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_53 :
    pcp013_odBoxOk 8
      ⟨969, 985, 64, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_54 :
    pcp013_odBoxOk 8
      ⟨985, 1001, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_55 :
    pcp013_odBoxOk 8
      ⟨1001, 1017, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_56 :
    pcp013_odBoxOk 8
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_57 :
    pcp013_odBoxOk 8
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_58 :
    pcp013_odBoxOk 8
      ⟨1049, 1065, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_59 :
    pcp013_odBoxOk 8
      ⟨1065, 1081, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_60 :
    pcp013_odBoxOk 8
      ⟨1081, 1097, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_61 :
    pcp013_odBoxOk 8
      ⟨1097, 1113, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_62 :
    pcp013_odBoxOk 8
      ⟨1113, 1129, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_63 :
    pcp013_odBoxOk 8
      ⟨1129, 1145, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_64 :
    pcp013_odBoxOk 8
      ⟨1145, 1161, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_65 :
    pcp013_odBoxOk 8
      ⟨1161, 1177, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_66 :
    pcp013_odBoxOk 8
      ⟨1177, 1193, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_67 :
    pcp013_odBoxOk 8
      ⟨1193, 1209, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_68 :
    pcp013_odBoxOk 8
      ⟨1209, 1225, 64, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_69 :
    pcp013_odBoxOk 8
      ⟨1225, 1257, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_70 :
    pcp013_odBoxOk 8
      ⟨1257, 1289, 64, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_71 :
    pcp013_odBoxOk 8
      ⟨1289, 1321, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_72 :
    pcp013_odBoxOk 8
      ⟨1321, 1353, 64, 28, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_73 :
    pcp013_odBoxOk 8
      ⟨1353, 1385, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_74 :
    pcp013_odBoxOk 8
      ⟨1385, 1417, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_75 :
    pcp013_odBoxOk 8
      ⟨1417, 1449, 64, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_76 :
    pcp013_odBoxOk 8
      ⟨1449, 1481, 64, 26, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_77 :
    pcp013_odBoxOk 8
      ⟨1481, 1513, 64, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_78 :
    pcp013_odBoxOk 8
      ⟨1513, 1545, 64, 25, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_79 :
    pcp013_odBoxOk 8
      ⟨1545, 1577, 64, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_80 :
    pcp013_odBoxOk 8
      ⟨1577, 1609, 64, 24, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_81 :
    pcp013_odBoxOk 8
      ⟨1609, 1641, 64, 23, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_82 :
    pcp013_odBoxOk 8
      ⟨1641, 1673, 64, 23, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_83 :
    pcp013_odBoxOk 8
      ⟨1673, 1705, 64, 22, 4, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_84 :
    pcp013_odBoxOk 8
      ⟨1705, 1737, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_85 :
    pcp013_odBoxOk 8
      ⟨1737, 1801, 64, 21, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_86 :
    pcp013_odBoxOk 8
      ⟨1801, 1865, 64, 20, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_87 :
    pcp013_odBoxOk 8
      ⟨1865, 1929, 64, 19, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_88 :
    pcp013_odBoxOk 8
      ⟨1929, 1993, 64, 18, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_89 :
    pcp013_odBoxOk 8
      ⟨1993, 2057, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_90 :
    pcp013_odBoxOk 8
      ⟨2057, 2121, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_91 :
    pcp013_odBoxOk 8
      ⟨2121, 2185, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_92 :
    pcp013_odBoxOk 8
      ⟨2185, 2249, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_93 :
    pcp013_odBoxOk 8
      ⟨2249, 2313, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_94 :
    pcp013_odBoxOk 8
      ⟨2313, 2377, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_95 :
    pcp013_odBoxOk 8
      ⟨2377, 2441, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_96 :
    pcp013_odBoxOk 8
      ⟨2441, 2505, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_97 :
    pcp013_odBoxOk 8
      ⟨2505, 2569, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_98 :
    pcp013_odBoxOk 8
      ⟨2569, 2633, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_99 :
    pcp013_odBoxOk 8
      ⟨2633, 2697, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_100 :
    pcp013_odBoxOk 8
      ⟨2697, 2825, 64, 6, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_101 :
    pcp013_odBoxOk 8
      ⟨5650, 5897, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp013_od8_s1_102 :
    pcp013_odBoxOk 8
      ⟨5897, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp013_od8_s1_boxes_c0 : List OddFastBox :=
  [⟨1313, 1314, 128, 38, 11, 1, false⟩, ⟨657, 658, 64, 38, 12, 1, false⟩,
   ⟨658, 659, 64, 38, 11, 1, false⟩, ⟨659, 660, 64, 38, 10, 1, false⟩,
   ⟨660, 661, 64, 38, 10, 1, false⟩, ⟨661, 663, 64, 38, 12, 1, false⟩,
   ⟨663, 665, 64, 38, 10, 1, false⟩, ⟨665, 667, 64, 38, 9, 1, false⟩,
   ⟨667, 669, 64, 38, 9, 1, false⟩, ⟨669, 671, 64, 38, 9, 1, false⟩,
   ⟨671, 673, 64, 38, 9, 1, false⟩, ⟨673, 675, 64, 38, 8, 1, false⟩,
   ⟨675, 677, 64, 38, 8, 1, false⟩, ⟨677, 681, 64, 38, 10, 1, false⟩,
   ⟨681, 685, 64, 38, 9, 1, false⟩, ⟨685, 689, 64, 38, 9, 1, false⟩,
   ⟨689, 693, 64, 38, 8, 1, false⟩, ⟨693, 697, 64, 38, 7, 1, false⟩,
   ⟨697, 701, 64, 38, 7, 1, false⟩, ⟨701, 705, 64, 38, 7, 1, false⟩,
   ⟨705, 709, 64, 37, 7, 1, false⟩, ⟨709, 713, 64, 37, 7, 1, false⟩,
   ⟨713, 717, 64, 37, 7, 1, false⟩, ⟨717, 721, 64, 37, 7, 1, false⟩,
   ⟨721, 725, 64, 37, 7, 1, false⟩, ⟨725, 729, 64, 37, 7, 1, false⟩,
   ⟨729, 737, 64, 37, 9, 1, false⟩, ⟨737, 745, 64, 37, 8, 1, false⟩,
   ⟨745, 753, 64, 37, 7, 1, false⟩, ⟨753, 761, 64, 37, 7, 1, false⟩,
   ⟨761, 769, 64, 37, 7, 1, false⟩, ⟨769, 777, 64, 36, 7, 1, false⟩,
   ⟨777, 785, 64, 36, 7, 1, false⟩, ⟨785, 793, 64, 36, 7, 1, false⟩,
   ⟨793, 801, 64, 36, 7, 1, false⟩, ⟨801, 809, 64, 36, 7, 1, false⟩,
   ⟨809, 817, 64, 36, 7, 1, false⟩, ⟨817, 825, 64, 36, 6, 1, false⟩,
   ⟨825, 833, 64, 36, 6, 1, false⟩, ⟨833, 841, 64, 35, 6, 1, false⟩,
   ⟨841, 849, 64, 35, 6, 1, false⟩, ⟨849, 857, 64, 35, 6, 1, false⟩,
   ⟨857, 865, 64, 35, 5, 1, false⟩, ⟨865, 873, 64, 35, 5, 1, false⟩,
   ⟨873, 881, 64, 35, 5, 1, false⟩, ⟨881, 889, 64, 35, 5, 1, false⟩,
   ⟨889, 897, 64, 35, 5, 1, false⟩, ⟨897, 905, 64, 34, 5, 1, false⟩,
   ⟨905, 913, 64, 34, 5, 1, false⟩, ⟨913, 921, 64, 34, 5, 1, false⟩,
   ⟨921, 937, 64, 34, 8, 1, false⟩, ⟨937, 953, 64, 34, 7, 1, false⟩,
   ⟨953, 969, 64, 34, 7, 1, false⟩, ⟨969, 985, 64, 33, 7, 1, false⟩,
   ⟨985, 1001, 64, 33, 6, 1, false⟩, ⟨1001, 1017, 64, 33, 6, 1, false⟩,
   ⟨1017, 1033, 64, 33, 5, 1, false⟩, ⟨1033, 1049, 64, 32, 5, 1, false⟩,
   ⟨1049, 1065, 64, 32, 5, 1, false⟩, ⟨1065, 1081, 64, 32, 5, 1, false⟩]
def pcp013_od8_s1_boxes_c1 : List OddFastBox :=
  [⟨1081, 1097, 64, 32, 5, 1, false⟩, ⟨1097, 1113, 64, 31, 5, 1, false⟩,
   ⟨1113, 1129, 64, 31, 5, 1, false⟩, ⟨1129, 1145, 64, 31, 5, 1, false⟩,
   ⟨1145, 1161, 64, 31, 5, 1, false⟩, ⟨1161, 1177, 64, 30, 5, 1, false⟩,
   ⟨1177, 1193, 64, 30, 5, 1, false⟩, ⟨1193, 1209, 64, 30, 5, 1, false⟩,
   ⟨1209, 1225, 64, 30, 5, 1, false⟩, ⟨1225, 1257, 64, 29, 7, 1, false⟩,
   ⟨1257, 1289, 64, 29, 6, 1, false⟩, ⟨1289, 1321, 64, 28, 5, 1, false⟩,
   ⟨1321, 1353, 64, 28, 5, 1, false⟩, ⟨1353, 1385, 64, 27, 5, 1, false⟩,
   ⟨1385, 1417, 64, 27, 5, 1, false⟩, ⟨1417, 1449, 64, 26, 5, 1, false⟩,
   ⟨1449, 1481, 64, 26, 5, 1, false⟩, ⟨1481, 1513, 64, 25, 5, 1, false⟩,
   ⟨1513, 1545, 64, 25, 5, 1, false⟩, ⟨1545, 1577, 64, 24, 5, 1, false⟩,
   ⟨1577, 1609, 64, 24, 5, 1, false⟩, ⟨1609, 1641, 64, 23, 5, 1, false⟩,
   ⟨1641, 1673, 64, 23, 4, 1, false⟩, ⟨1673, 1705, 64, 22, 4, 1, false⟩,
   ⟨1705, 1737, 64, 22, 7, 0, false⟩, ⟨1737, 1801, 64, 21, 7, 1, false⟩,
   ⟨1801, 1865, 64, 20, 5, 1, false⟩, ⟨1865, 1929, 64, 19, 5, 1, false⟩,
   ⟨1929, 1993, 64, 18, 5, 1, false⟩, ⟨1993, 2057, 64, 17, 6, 0, false⟩,
   ⟨2057, 2121, 64, 16, 5, 0, false⟩, ⟨2121, 2185, 64, 15, 5, 0, false⟩,
   ⟨2185, 2249, 64, 14, 5, 0, false⟩, ⟨2249, 2313, 64, 13, 5, 0, false⟩,
   ⟨2313, 2377, 64, 12, 5, 0, false⟩, ⟨2377, 2441, 64, 11, 5, 0, false⟩,
   ⟨2441, 2505, 64, 10, 4, 0, false⟩, ⟨2505, 2569, 64, 9, 4, 0, false⟩,
   ⟨2569, 2633, 64, 8, 4, 0, false⟩, ⟨2633, 2697, 64, 7, 4, 0, false⟩,
   ⟨2697, 2825, 64, 6, 6, 1, false⟩, ⟨5650, 5897, 128, 4, 4, 0, false⟩,
   ⟨5897, 6144, 128, 2, 2, 0, false⟩]
def pcp013_od8_s1_boxes : List OddFastBox :=
  pcp013_od8_s1_boxes_c0 ++ pcp013_od8_s1_boxes_c1
private theorem pcp013_od8_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 8 48 1 6144 128
      1081 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 8 48 1 6144 128
      1313 128 (pcp013_od8_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_59 <|
  hr
private theorem pcp013_od8_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 8 48 1 6144 128
      1081 64 pcp013_od8_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp013_od8_s1_102 <|
  checkOddSegFast_nil (by decide)
theorem pcp013_od8_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp013_pPos pcp013_pNeg pcp013_pPosCol pcp013_pNegCol
      2060 2068 5440 5465 4000 8 48 1 6144 128
      1313 128 pcp013_od8_s1_boxes = true :=
  pcp013_od8_s1_ok_s0 <|
  pcp013_od8_s1_ok_last

theorem pcp013_od8_s1 :
    OnRect 2060 2068 5440 5465 4000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp013_alpha 48 1 8
        1313 128 6144 128) :=
  pcp013_oddSeg 8 1313 128 (by decide) 6144 128 (by decide)
    pcp013_od8_s1_boxes rfl pcp013_od8_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
