/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP036Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[176/125,141/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp036_od3_s0_0 :
    pcp036_odBoxOk 3
      ⟨64, 65, 16, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_1 :
    pcp036_odBoxOk 3
      ⟨65, 66, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_2 :
    pcp036_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_3 :
    pcp036_odBoxOk 3
      ⟨67, 68, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_4 :
    pcp036_odBoxOk 3
      ⟨68, 69, 16, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_5 :
    pcp036_odBoxOk 3
      ⟨69, 70, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_6 :
    pcp036_odBoxOk 3
      ⟨140, 141, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_7 :
    pcp036_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_8 :
    pcp036_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_9 :
    pcp036_odBoxOk 3
      ⟨143, 144, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_10 :
    pcp036_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_11 :
    pcp036_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_12 :
    pcp036_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_13 :
    pcp036_odBoxOk 3
      ⟨291, 292, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_14 :
    pcp036_odBoxOk 3
      ⟨292, 293, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_15 :
    pcp036_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_16 :
    pcp036_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_17 :
    pcp036_odBoxOk 3
      ⟨588, 589, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_18 :
    pcp036_odBoxOk 3
      ⟨1178, 1179, 256, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s0_19 :
    pcp036_odBoxOk 3
      ⟨1179, 1180, 256, 50, 18, 1, false⟩ = true := by
  decide +kernel
def pcp036_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 15, 1, true⟩, ⟨65, 66, 16, 44, 12, 1, true⟩, ⟨66, 67, 16, 44, 12, 1, true⟩,
   ⟨67, 68, 16, 44, 12, 1, true⟩, ⟨68, 69, 16, 44, 12, 1, true⟩, ⟨69, 70, 16, 44, 13, 1, true⟩,
   ⟨140, 141, 32, 44, 11, 1, true⟩, ⟨141, 142, 32, 44, 11, 1, true⟩,
   ⟨142, 143, 32, 44, 12, 1, true⟩, ⟨143, 144, 32, 44, 12, 1, true⟩,
   ⟨288, 289, 64, 44, 12, 1, false⟩, ⟨289, 290, 64, 44, 12, 1, false⟩,
   ⟨290, 291, 64, 44, 12, 1, false⟩, ⟨291, 292, 64, 44, 13, 1, false⟩,
   ⟨292, 293, 64, 44, 13, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 588, 128, 44, 13, 1, false⟩, ⟨588, 589, 128, 44, 14, 1, false⟩,
   ⟨1178, 1179, 256, 50, 14, 1, false⟩, ⟨1179, 1180, 256, 50, 18, 1, false⟩]
theorem pcp036_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 3 48 1 1180 256 64 16 pcp036_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od3_s0 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 3
        64 16 1180 256) :=
  pcp036_oddSeg 3 64 16 (by decide) 1180 256 (by decide)
    pcp036_od3_s0_boxes rfl pcp036_od3_s0_ok

theorem pcp036_od3_s1_0 :
    pcp036_odBoxOk 3
      ⟨610, 611, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_1 :
    pcp036_odBoxOk 3
      ⟨611, 613, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_2 :
    pcp036_odBoxOk 3
      ⟨613, 615, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_3 :
    pcp036_odBoxOk 3
      ⟨615, 617, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_4 :
    pcp036_odBoxOk 3
      ⟨617, 621, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_5 :
    pcp036_odBoxOk 3
      ⟨621, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_6 :
    pcp036_odBoxOk 3
      ⟨625, 629, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_7 :
    pcp036_odBoxOk 3
      ⟨629, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_8 :
    pcp036_odBoxOk 3
      ⟨633, 637, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_9 :
    pcp036_odBoxOk 3
      ⟨637, 645, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_10 :
    pcp036_odBoxOk 3
      ⟨645, 653, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_11 :
    pcp036_odBoxOk 3
      ⟨653, 661, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_12 :
    pcp036_odBoxOk 3
      ⟨661, 669, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_13 :
    pcp036_odBoxOk 3
      ⟨669, 677, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_14 :
    pcp036_odBoxOk 3
      ⟨677, 685, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_15 :
    pcp036_odBoxOk 3
      ⟨685, 693, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_16 :
    pcp036_odBoxOk 3
      ⟨693, 701, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_17 :
    pcp036_odBoxOk 3
      ⟨701, 717, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_18 :
    pcp036_odBoxOk 3
      ⟨717, 733, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_19 :
    pcp036_odBoxOk 3
      ⟨733, 749, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_20 :
    pcp036_odBoxOk 3
      ⟨749, 765, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_21 :
    pcp036_odBoxOk 3
      ⟨765, 781, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_22 :
    pcp036_odBoxOk 3
      ⟨781, 797, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_23 :
    pcp036_odBoxOk 3
      ⟨797, 813, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_24 :
    pcp036_odBoxOk 3
      ⟨813, 829, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_25 :
    pcp036_odBoxOk 3
      ⟨829, 845, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_26 :
    pcp036_odBoxOk 3
      ⟨845, 861, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_27 :
    pcp036_odBoxOk 3
      ⟨861, 877, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_28 :
    pcp036_odBoxOk 3
      ⟨877, 909, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_29 :
    pcp036_odBoxOk 3
      ⟨909, 941, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_30 :
    pcp036_odBoxOk 3
      ⟨941, 973, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_31 :
    pcp036_odBoxOk 3
      ⟨973, 1005, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_32 :
    pcp036_odBoxOk 3
      ⟨1005, 1037, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_33 :
    pcp036_odBoxOk 3
      ⟨1037, 1069, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_34 :
    pcp036_odBoxOk 3
      ⟨1069, 1101, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_35 :
    pcp036_odBoxOk 3
      ⟨1101, 1133, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_36 :
    pcp036_odBoxOk 3
      ⟨1133, 1165, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_37 :
    pcp036_odBoxOk 3
      ⟨1165, 1197, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_38 :
    pcp036_odBoxOk 3
      ⟨1197, 1229, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_39 :
    pcp036_odBoxOk 3
      ⟨1229, 1261, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_40 :
    pcp036_odBoxOk 3
      ⟨1261, 1293, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_41 :
    pcp036_odBoxOk 3
      ⟨1293, 1357, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_42 :
    pcp036_odBoxOk 3
      ⟨1357, 1421, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_43 :
    pcp036_odBoxOk 3
      ⟨1421, 1485, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_44 :
    pcp036_odBoxOk 3
      ⟨1485, 1549, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_45 :
    pcp036_odBoxOk 3
      ⟨1549, 1613, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_46 :
    pcp036_odBoxOk 3
      ⟨1613, 1677, 128, 36, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_47 :
    pcp036_odBoxOk 3
      ⟨1677, 1741, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_48 :
    pcp036_odBoxOk 3
      ⟨1741, 1805, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_49 :
    pcp036_odBoxOk 3
      ⟨1805, 1869, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_50 :
    pcp036_odBoxOk 3
      ⟨1869, 1933, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_51 :
    pcp036_odBoxOk 3
      ⟨1933, 2061, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_52 :
    pcp036_odBoxOk 3
      ⟨2061, 2189, 128, 32, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_53 :
    pcp036_odBoxOk 3
      ⟨2189, 2317, 128, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_54 :
    pcp036_odBoxOk 3
      ⟨2317, 2445, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_55 :
    pcp036_odBoxOk 3
      ⟨2445, 2573, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_56 :
    pcp036_odBoxOk 3
      ⟨2573, 2701, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_57 :
    pcp036_odBoxOk 3
      ⟨2701, 2829, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_58 :
    pcp036_odBoxOk 3
      ⟨2829, 2957, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_59 :
    pcp036_odBoxOk 3
      ⟨2957, 3085, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_60 :
    pcp036_odBoxOk 3
      ⟨3085, 3341, 128, 24, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_61 :
    pcp036_odBoxOk 3
      ⟨3341, 3597, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_62 :
    pcp036_odBoxOk 3
      ⟨3597, 3853, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_63 :
    pcp036_odBoxOk 3
      ⟨3853, 4109, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_64 :
    pcp036_odBoxOk 3
      ⟨4109, 4365, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_65 :
    pcp036_odBoxOk 3
      ⟨4365, 4621, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_66 :
    pcp036_odBoxOk 3
      ⟨4621, 4877, 128, 12, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_67 :
    pcp036_odBoxOk 3
      ⟨4877, 5133, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_68 :
    pcp036_odBoxOk 3
      ⟨5133, 5389, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_69 :
    pcp036_odBoxOk 3
      ⟨5389, 5901, 128, 6, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp036_od3_s1_70 :
    pcp036_odBoxOk 3
      ⟨5901, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp036_od3_s1_boxes : List OddFastBox :=
  [⟨610, 611, 128, 44, 13, 1, false⟩, ⟨611, 613, 128, 44, 13, 1, false⟩,
   ⟨613, 615, 128, 44, 12, 1, false⟩, ⟨615, 617, 128, 44, 12, 1, false⟩,
   ⟨617, 621, 128, 44, 13, 1, false⟩, ⟨621, 625, 128, 44, 12, 1, false⟩,
   ⟨625, 629, 128, 44, 11, 1, false⟩, ⟨629, 633, 128, 44, 11, 1, false⟩,
   ⟨633, 637, 128, 44, 10, 1, false⟩, ⟨637, 645, 128, 44, 13, 1, false⟩,
   ⟨645, 653, 128, 43, 11, 1, false⟩, ⟨653, 661, 128, 43, 10, 1, false⟩,
   ⟨661, 669, 128, 43, 10, 1, false⟩, ⟨669, 677, 128, 43, 10, 1, false⟩,
   ⟨677, 685, 128, 43, 9, 1, false⟩, ⟨685, 693, 128, 43, 9, 1, false⟩,
   ⟨693, 701, 128, 43, 9, 1, false⟩, ⟨701, 717, 128, 43, 11, 1, false⟩,
   ⟨717, 733, 128, 43, 10, 1, false⟩, ⟨733, 749, 128, 43, 9, 1, false⟩,
   ⟨749, 765, 128, 43, 9, 1, false⟩, ⟨765, 781, 128, 43, 8, 1, false⟩,
   ⟨781, 797, 128, 42, 8, 1, false⟩, ⟨797, 813, 128, 42, 8, 1, false⟩,
   ⟨813, 829, 128, 42, 8, 1, false⟩, ⟨829, 845, 128, 42, 7, 1, false⟩,
   ⟨845, 861, 128, 42, 7, 1, false⟩, ⟨861, 877, 128, 42, 7, 1, false⟩,
   ⟨877, 909, 128, 42, 10, 1, false⟩, ⟨909, 941, 128, 41, 9, 1, false⟩,
   ⟨941, 973, 128, 41, 8, 1, false⟩, ⟨973, 1005, 128, 41, 8, 1, false⟩,
   ⟨1005, 1037, 128, 41, 7, 1, false⟩, ⟨1037, 1069, 128, 40, 7, 1, false⟩,
   ⟨1069, 1101, 128, 40, 7, 1, false⟩, ⟨1101, 1133, 128, 40, 6, 1, false⟩,
   ⟨1133, 1165, 128, 40, 6, 1, false⟩, ⟨1165, 1197, 128, 39, 6, 1, false⟩,
   ⟨1197, 1229, 128, 39, 6, 1, false⟩, ⟨1229, 1261, 128, 39, 6, 1, false⟩,
   ⟨1261, 1293, 128, 39, 5, 1, false⟩, ⟨1293, 1357, 128, 38, 9, 1, false⟩,
   ⟨1357, 1421, 128, 38, 7, 1, false⟩, ⟨1421, 1485, 128, 37, 6, 1, false⟩,
   ⟨1485, 1549, 128, 37, 6, 1, false⟩, ⟨1549, 1613, 128, 36, 6, 1, false⟩,
   ⟨1613, 1677, 128, 36, 7, 0, false⟩, ⟨1677, 1741, 128, 35, 6, 0, false⟩,
   ⟨1741, 1805, 128, 35, 5, 0, false⟩, ⟨1805, 1869, 128, 34, 5, 0, false⟩,
   ⟨1869, 1933, 128, 34, 5, 0, false⟩, ⟨1933, 2061, 128, 33, 8, 1, false⟩,
   ⟨2061, 2189, 128, 32, 7, 0, false⟩, ⟨2189, 2317, 128, 31, 6, 0, false⟩,
   ⟨2317, 2445, 128, 30, 5, 0, false⟩, ⟨2445, 2573, 128, 29, 5, 0, false⟩,
   ⟨2573, 2701, 128, 28, 5, 0, false⟩, ⟨2701, 2829, 128, 27, 4, 0, false⟩,
   ⟨2829, 2957, 128, 26, 4, 0, false⟩, ⟨2957, 3085, 128, 25, 4, 0, false⟩,
   ⟨3085, 3341, 128, 24, 8, 0, false⟩, ⟨3341, 3597, 128, 22, 6, 0, false⟩,
   ⟨3597, 3853, 128, 20, 5, 0, false⟩, ⟨3853, 4109, 128, 18, 5, 0, false⟩,
   ⟨4109, 4365, 128, 16, 5, 0, false⟩, ⟨4365, 4621, 128, 14, 4, 0, false⟩,
   ⟨4621, 4877, 128, 12, 4, 0, false⟩, ⟨4877, 5133, 128, 10, 4, 0, false⟩,
   ⟨5133, 5389, 128, 8, 4, 0, false⟩, ⟨5389, 5901, 128, 6, 6, 0, false⟩,
   ⟨5901, 6144, 128, 2, 2, 0, false⟩]
theorem pcp036_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp036_pPos pcp036_pNeg pcp036_pPosCol pcp036_pNegCol
      515 517 1408 1410 1000 3 48 1 6144 128 610 128 pcp036_od3_s1_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_59 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp036_od3_s1_70 <|
  checkOddSegFast_nil (by decide)

theorem pcp036_od3_s1 :
    OnRect 515 517 1408 1410 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp036_alpha 48 1 3
        610 128 6144 128) :=
  pcp036_oddSeg 3 610 128 (by decide) 6144 128 (by decide)
    pcp036_od3_s1_boxes rfl pcp036_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
