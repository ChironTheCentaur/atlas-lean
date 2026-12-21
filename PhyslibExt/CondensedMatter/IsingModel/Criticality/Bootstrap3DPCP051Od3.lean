/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP051Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[2739/2000,10991/8000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp051_od3_s0_0 :
    pcp051_odBoxOk 3
      ⟨128, 129, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_1 :
    pcp051_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_2 :
    pcp051_odBoxOk 3
      ⟨130, 131, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_3 :
    pcp051_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_4 :
    pcp051_odBoxOk 3
      ⟨132, 133, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_5 :
    pcp051_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_6 :
    pcp051_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_7 :
    pcp051_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_8 :
    pcp051_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_9 :
    pcp051_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_10 :
    pcp051_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_11 :
    pcp051_odBoxOk 3
      ⟨278, 279, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_12 :
    pcp051_odBoxOk 3
      ⟨279, 280, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_13 :
    pcp051_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_14 :
    pcp051_odBoxOk 3
      ⟨281, 282, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_15 :
    pcp051_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_16 :
    pcp051_odBoxOk 3
      ⟨283, 284, 64, 44, 17, 5, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_17 :
    pcp051_odBoxOk 3
      ⟨568, 569, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_18 :
    pcp051_odBoxOk 3
      ⟨1138, 1139, 256, 50, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp051_od3_s0_19 :
    pcp051_odBoxOk 3
      ⟨1139, 1140, 256, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp051_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 15, 4, true⟩, ⟨129, 130, 32, 44, 14, 1, true⟩,
   ⟨130, 131, 32, 44, 13, 1, true⟩, ⟨131, 132, 32, 44, 13, 1, true⟩,
   ⟨132, 133, 32, 44, 13, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 13, 1, true⟩, ⟨135, 136, 32, 44, 13, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 4, true⟩, ⟨278, 279, 64, 44, 13, 1, true⟩,
   ⟨279, 280, 64, 44, 14, 1, true⟩, ⟨280, 281, 64, 44, 14, 1, true⟩,
   ⟨281, 282, 64, 44, 15, 1, true⟩, ⟨282, 283, 64, 44, 14, 4, true⟩,
   ⟨283, 284, 64, 44, 17, 5, true⟩, ⟨568, 569, 128, 44, 15, 4, true⟩,
   ⟨1138, 1139, 256, 50, 15, 4, true⟩, ⟨1139, 1140, 256, 50, 18, 5, true⟩]
theorem pcp051_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 3 48 1 1140 256 128 32 pcp051_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp051_od3_s0 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 3
        128 32 1140 256) :=
  pcp051_oddSeg 3 128 32 (by decide) 1140 256 (by decide)
    pcp051_od3_s0_boxes rfl pcp051_od3_s0_ok

theorem pcp051_od3_s1_0 :
    pcp051_odBoxOk 3
      ⟨608, 609, 128, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_1 :
    pcp051_odBoxOk 3
      ⟨609, 610, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_2 :
    pcp051_odBoxOk 3
      ⟨610, 611, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_3 :
    pcp051_odBoxOk 3
      ⟨611, 612, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_4 :
    pcp051_odBoxOk 3
      ⟨306, 307, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_5 :
    pcp051_odBoxOk 3
      ⟨307, 308, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_6 :
    pcp051_odBoxOk 3
      ⟨308, 309, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_7 :
    pcp051_odBoxOk 3
      ⟨309, 310, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_8 :
    pcp051_odBoxOk 3
      ⟨310, 311, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_9 :
    pcp051_odBoxOk 3
      ⟨311, 312, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_10 :
    pcp051_odBoxOk 3
      ⟨312, 313, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_11 :
    pcp051_odBoxOk 3
      ⟨313, 314, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_12 :
    pcp051_odBoxOk 3
      ⟨157, 158, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_13 :
    pcp051_odBoxOk 3
      ⟨158, 159, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_14 :
    pcp051_odBoxOk 3
      ⟨159, 160, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_15 :
    pcp051_odBoxOk 3
      ⟨160, 161, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_16 :
    pcp051_odBoxOk 3
      ⟨161, 162, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_17 :
    pcp051_odBoxOk 3
      ⟨162, 163, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_18 :
    pcp051_odBoxOk 3
      ⟨163, 164, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_19 :
    pcp051_odBoxOk 3
      ⟨164, 165, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_20 :
    pcp051_odBoxOk 3
      ⟨165, 166, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_21 :
    pcp051_odBoxOk 3
      ⟨166, 167, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_22 :
    pcp051_odBoxOk 3
      ⟨167, 169, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_23 :
    pcp051_odBoxOk 3
      ⟨169, 171, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_24 :
    pcp051_odBoxOk 3
      ⟨171, 173, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_25 :
    pcp051_odBoxOk 3
      ⟨173, 175, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_26 :
    pcp051_odBoxOk 3
      ⟨175, 177, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_27 :
    pcp051_odBoxOk 3
      ⟨177, 179, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_28 :
    pcp051_odBoxOk 3
      ⟨179, 181, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_29 :
    pcp051_odBoxOk 3
      ⟨181, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_30 :
    pcp051_odBoxOk 3
      ⟨183, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_31 :
    pcp051_odBoxOk 3
      ⟨185, 187, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_32 :
    pcp051_odBoxOk 3
      ⟨187, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_33 :
    pcp051_odBoxOk 3
      ⟨191, 195, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_34 :
    pcp051_odBoxOk 3
      ⟨195, 199, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_35 :
    pcp051_odBoxOk 3
      ⟨199, 203, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_36 :
    pcp051_odBoxOk 3
      ⟨203, 207, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_37 :
    pcp051_odBoxOk 3
      ⟨207, 211, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_38 :
    pcp051_odBoxOk 3
      ⟨211, 215, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_39 :
    pcp051_odBoxOk 3
      ⟨215, 219, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_40 :
    pcp051_odBoxOk 3
      ⟨219, 223, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_41 :
    pcp051_odBoxOk 3
      ⟨223, 231, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_42 :
    pcp051_odBoxOk 3
      ⟨231, 239, 32, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_43 :
    pcp051_odBoxOk 3
      ⟨239, 247, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_44 :
    pcp051_odBoxOk 3
      ⟨247, 255, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_45 :
    pcp051_odBoxOk 3
      ⟨255, 263, 32, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_46 :
    pcp051_odBoxOk 3
      ⟨263, 271, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_47 :
    pcp051_odBoxOk 3
      ⟨271, 279, 32, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_48 :
    pcp051_odBoxOk 3
      ⟨279, 287, 32, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_49 :
    pcp051_odBoxOk 3
      ⟨287, 295, 32, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_50 :
    pcp051_odBoxOk 3
      ⟨295, 303, 32, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_51 :
    pcp051_odBoxOk 3
      ⟨303, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_52 :
    pcp051_odBoxOk 3
      ⟨319, 335, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_53 :
    pcp051_odBoxOk 3
      ⟨335, 351, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_54 :
    pcp051_odBoxOk 3
      ⟨351, 367, 32, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_55 :
    pcp051_odBoxOk 3
      ⟨367, 383, 32, 37, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_56 :
    pcp051_odBoxOk 3
      ⟨383, 399, 32, 37, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_57 :
    pcp051_odBoxOk 3
      ⟨399, 415, 32, 36, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_58 :
    pcp051_odBoxOk 3
      ⟨415, 431, 32, 36, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_59 :
    pcp051_odBoxOk 3
      ⟨431, 447, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_60 :
    pcp051_odBoxOk 3
      ⟨447, 463, 32, 35, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_61 :
    pcp051_odBoxOk 3
      ⟨463, 495, 32, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_62 :
    pcp051_odBoxOk 3
      ⟨495, 527, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_63 :
    pcp051_odBoxOk 3
      ⟨527, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_64 :
    pcp051_odBoxOk 3
      ⟨559, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_65 :
    pcp051_odBoxOk 3
      ⟨591, 623, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_66 :
    pcp051_odBoxOk 3
      ⟨623, 655, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_67 :
    pcp051_odBoxOk 3
      ⟨655, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_68 :
    pcp051_odBoxOk 3
      ⟨687, 719, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_69 :
    pcp051_odBoxOk 3
      ⟨719, 751, 32, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_70 :
    pcp051_odBoxOk 3
      ⟨751, 783, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_71 :
    pcp051_odBoxOk 3
      ⟨783, 815, 32, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_72 :
    pcp051_odBoxOk 3
      ⟨815, 879, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_73 :
    pcp051_odBoxOk 3
      ⟨879, 943, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_74 :
    pcp051_odBoxOk 3
      ⟨943, 1007, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_75 :
    pcp051_odBoxOk 3
      ⟨1007, 1071, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_76 :
    pcp051_odBoxOk 3
      ⟨1071, 1135, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_77 :
    pcp051_odBoxOk 3
      ⟨1135, 1199, 32, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_78 :
    pcp051_odBoxOk 3
      ⟨1199, 1263, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_79 :
    pcp051_odBoxOk 3
      ⟨1263, 1327, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_80 :
    pcp051_odBoxOk 3
      ⟨1327, 1391, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_81 :
    pcp051_odBoxOk 3
      ⟨1391, 1455, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp051_od3_s1_82 :
    pcp051_odBoxOk 3
      ⟨1455, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp051_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨608, 609, 128, 44, 16, 2, false⟩, ⟨609, 610, 128, 44, 15, 1, false⟩,
   ⟨610, 611, 128, 44, 14, 1, false⟩, ⟨611, 612, 128, 44, 14, 1, false⟩,
   ⟨306, 307, 64, 44, 16, 1, false⟩, ⟨307, 308, 64, 44, 14, 1, false⟩,
   ⟨308, 309, 64, 44, 14, 1, false⟩, ⟨309, 310, 64, 44, 13, 1, false⟩,
   ⟨310, 311, 64, 44, 13, 1, false⟩, ⟨311, 312, 64, 44, 12, 1, false⟩,
   ⟨312, 313, 64, 44, 12, 1, false⟩, ⟨313, 314, 64, 44, 12, 1, false⟩,
   ⟨157, 158, 32, 44, 14, 1, false⟩, ⟨158, 159, 32, 44, 13, 1, false⟩,
   ⟨159, 160, 32, 44, 12, 1, false⟩, ⟨160, 161, 32, 43, 12, 1, false⟩,
   ⟨161, 162, 32, 43, 12, 1, false⟩, ⟨162, 163, 32, 43, 11, 1, false⟩,
   ⟨163, 164, 32, 43, 11, 1, false⟩, ⟨164, 165, 32, 43, 11, 1, false⟩,
   ⟨165, 166, 32, 43, 10, 1, false⟩, ⟨166, 167, 32, 43, 10, 1, false⟩,
   ⟨167, 169, 32, 43, 12, 1, false⟩, ⟨169, 171, 32, 43, 11, 1, false⟩,
   ⟨171, 173, 32, 43, 11, 1, false⟩, ⟨173, 175, 32, 43, 10, 1, false⟩,
   ⟨175, 177, 32, 43, 10, 1, false⟩, ⟨177, 179, 32, 43, 10, 1, false⟩,
   ⟨179, 181, 32, 43, 9, 1, false⟩, ⟨181, 183, 32, 43, 9, 1, false⟩,
   ⟨183, 185, 32, 43, 9, 1, false⟩, ⟨185, 187, 32, 43, 8, 1, false⟩,
   ⟨187, 191, 32, 43, 11, 1, false⟩, ⟨191, 195, 32, 43, 9, 1, false⟩,
   ⟨195, 199, 32, 42, 9, 1, false⟩, ⟨199, 203, 32, 42, 8, 1, false⟩,
   ⟨203, 207, 32, 42, 8, 1, false⟩, ⟨207, 211, 32, 42, 7, 1, false⟩,
   ⟨211, 215, 32, 42, 7, 1, false⟩, ⟨215, 219, 32, 42, 7, 1, false⟩,
   ⟨219, 223, 32, 42, 7, 1, false⟩, ⟨223, 231, 32, 42, 9, 1, false⟩,
   ⟨231, 239, 32, 41, 8, 1, false⟩, ⟨239, 247, 32, 41, 7, 1, false⟩,
   ⟨247, 255, 32, 41, 7, 1, false⟩, ⟨255, 263, 32, 41, 6, 1, false⟩,
   ⟨263, 271, 32, 40, 6, 1, false⟩, ⟨271, 279, 32, 40, 6, 1, false⟩,
   ⟨279, 287, 32, 40, 5, 1, false⟩, ⟨287, 295, 32, 40, 5, 1, false⟩,
   ⟨295, 303, 32, 39, 5, 1, false⟩, ⟨303, 319, 32, 39, 8, 1, false⟩,
   ⟨319, 335, 32, 39, 6, 1, false⟩, ⟨335, 351, 32, 38, 6, 1, false⟩,
   ⟨351, 367, 32, 38, 6, 1, false⟩, ⟨367, 383, 32, 37, 6, 0, false⟩,
   ⟨383, 399, 32, 37, 5, 0, false⟩, ⟨399, 415, 32, 36, 5, 0, false⟩,
   ⟨415, 431, 32, 36, 4, 0, false⟩, ⟨431, 447, 32, 35, 4, 0, false⟩]
def pcp051_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨447, 463, 32, 35, 4, 0, false⟩, ⟨463, 495, 32, 34, 7, 1, false⟩,
   ⟨495, 527, 32, 33, 6, 0, false⟩, ⟨527, 559, 32, 32, 5, 0, false⟩,
   ⟨559, 591, 32, 31, 5, 0, false⟩, ⟨591, 623, 32, 30, 4, 0, false⟩,
   ⟨623, 655, 32, 29, 4, 0, false⟩, ⟨655, 687, 32, 28, 4, 0, false⟩,
   ⟨687, 719, 32, 27, 4, 0, false⟩, ⟨719, 751, 32, 26, 4, 0, false⟩,
   ⟨751, 783, 32, 25, 4, 0, false⟩, ⟨783, 815, 32, 24, 4, 0, false⟩,
   ⟨815, 879, 32, 23, 6, 0, false⟩, ⟨879, 943, 32, 21, 5, 0, false⟩,
   ⟨943, 1007, 32, 19, 5, 0, false⟩, ⟨1007, 1071, 32, 17, 5, 0, false⟩,
   ⟨1071, 1135, 32, 15, 4, 0, false⟩, ⟨1135, 1199, 32, 13, 4, 0, false⟩,
   ⟨1199, 1263, 32, 11, 4, 0, false⟩, ⟨1263, 1327, 32, 9, 4, 0, false⟩,
   ⟨1327, 1391, 32, 7, 4, 0, false⟩, ⟨1391, 1455, 32, 5, 4, 0, false⟩,
   ⟨1455, 1536, 32, 3, 3, 0, false⟩]
def pcp051_od3_s1_boxes : List OddFastBox :=
  pcp051_od3_s1_boxes_c0 ++ pcp051_od3_s1_boxes_c1
private theorem pcp051_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 3 48 1 1536 32
      447 32 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 3 48 1 1536 32
      608 128 (pcp051_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_59 <|
  hr
private theorem pcp051_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 3 48 1 1536 32
      447 32 pcp051_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp051_od3_s1_82 <|
  checkOddSegFast_nil (by decide)
theorem pcp051_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp051_pPos pcp051_pNeg pcp051_pPosCol pcp051_pNegCol
      4108 4120 10956 10991 8000 3 48 1 1536 32
      608 128 pcp051_od3_s1_boxes = true :=
  pcp051_od3_s1_ok_s0 <|
  pcp051_od3_s1_ok_last

theorem pcp051_od3_s1 :
    OnRect 4108 4120 10956 10991 8000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp051_alpha 48 1 3
        608 128 1536 32) :=
  pcp051_oddSeg 3 608 128 (by decide) 1536 32 (by decide)
    pcp051_od3_s1_boxes rfl pcp051_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
