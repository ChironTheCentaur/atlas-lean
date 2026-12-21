/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP109Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[609/500,1227/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp109_od3_s0_0 :
    pcp109_odBoxOk 3
      ⟨128, 129, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_1 :
    pcp109_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_2 :
    pcp109_odBoxOk 3
      ⟨65, 66, 16, 44, 15, 5, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_3 :
    pcp109_odBoxOk 3
      ⟨66, 67, 16, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_4 :
    pcp109_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_5 :
    pcp109_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_6 :
    pcp109_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_7 :
    pcp109_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_8 :
    pcp109_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_9 :
    pcp109_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_10 :
    pcp109_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_11 :
    pcp109_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_12 :
    pcp109_odBoxOk 3
      ⟨564, 565, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_13 :
    pcp109_odBoxOk 3
      ⟨1130, 1131, 256, 50, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp109_od3_s0_14 :
    pcp109_odBoxOk 3
      ⟨2262, 2263, 512, 50, 18, 5, true⟩ = true := by
  decide +kernel
def pcp109_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 14, 1, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨65, 66, 16, 44, 15, 5, true⟩, ⟨66, 67, 16, 44, 14, 5, true⟩, ⟨134, 135, 32, 44, 12, 1, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 13, 1, true⟩,
   ⟨137, 138, 32, 44, 13, 1, true⟩, ⟨138, 139, 32, 44, 14, 1, true⟩,
   ⟨139, 140, 32, 44, 14, 4, true⟩, ⟨280, 281, 64, 44, 16, 1, true⟩,
   ⟨281, 282, 64, 44, 14, 4, true⟩, ⟨564, 565, 128, 44, 14, 4, true⟩,
   ⟨1130, 1131, 256, 50, 16, 4, true⟩, ⟨2262, 2263, 512, 50, 18, 5, true⟩]
theorem pcp109_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 3 48 1 2263 512 128 32 pcp109_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp109_od3_s0 :
    OnRect 2585 2592 6090 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 3
        128 32 2263 512) :=
  pcp109_oddSeg 3 128 32 (by decide) 2263 512 (by decide)
    pcp109_od3_s0_boxes rfl pcp109_od3_s0_ok

theorem pcp109_od3_s1_0 :
    pcp109_odBoxOk 3
      ⟨2391, 2393, 512, 50, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_1 :
    pcp109_odBoxOk 3
      ⟨2393, 2397, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_2 :
    pcp109_odBoxOk 3
      ⟨2397, 2405, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_3 :
    pcp109_odBoxOk 3
      ⟨2405, 2413, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_4 :
    pcp109_odBoxOk 3
      ⟨2413, 2421, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_5 :
    pcp109_odBoxOk 3
      ⟨2421, 2437, 512, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_6 :
    pcp109_odBoxOk 3
      ⟨2437, 2453, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_7 :
    pcp109_odBoxOk 3
      ⟨2453, 2469, 512, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_8 :
    pcp109_odBoxOk 3
      ⟨2469, 2485, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_9 :
    pcp109_odBoxOk 3
      ⟨2485, 2501, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_10 :
    pcp109_odBoxOk 3
      ⟨2501, 2533, 512, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_11 :
    pcp109_odBoxOk 3
      ⟨2533, 2565, 512, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_12 :
    pcp109_odBoxOk 3
      ⟨2565, 2597, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_13 :
    pcp109_odBoxOk 3
      ⟨2597, 2629, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_14 :
    pcp109_odBoxOk 3
      ⟨2629, 2661, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_15 :
    pcp109_odBoxOk 3
      ⟨2661, 2693, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_16 :
    pcp109_odBoxOk 3
      ⟨2693, 2725, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_17 :
    pcp109_odBoxOk 3
      ⟨2725, 2757, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_18 :
    pcp109_odBoxOk 3
      ⟨2757, 2789, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_19 :
    pcp109_odBoxOk 3
      ⟨2789, 2853, 512, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_20 :
    pcp109_odBoxOk 3
      ⟨2853, 2917, 512, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_21 :
    pcp109_odBoxOk 3
      ⟨2917, 2981, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_22 :
    pcp109_odBoxOk 3
      ⟨2981, 3045, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_23 :
    pcp109_odBoxOk 3
      ⟨3045, 3109, 512, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_24 :
    pcp109_odBoxOk 3
      ⟨3109, 3173, 512, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_25 :
    pcp109_odBoxOk 3
      ⟨3173, 3237, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_26 :
    pcp109_odBoxOk 3
      ⟨3237, 3301, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_27 :
    pcp109_odBoxOk 3
      ⟨3301, 3365, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_28 :
    pcp109_odBoxOk 3
      ⟨3365, 3429, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_29 :
    pcp109_odBoxOk 3
      ⟨3429, 3493, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_30 :
    pcp109_odBoxOk 3
      ⟨3493, 3557, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_31 :
    pcp109_odBoxOk 3
      ⟨3557, 3621, 512, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_32 :
    pcp109_odBoxOk 3
      ⟨3621, 3685, 512, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_33 :
    pcp109_odBoxOk 3
      ⟨3685, 3749, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_34 :
    pcp109_odBoxOk 3
      ⟨3749, 3813, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_35 :
    pcp109_odBoxOk 3
      ⟨3813, 3877, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_36 :
    pcp109_odBoxOk 3
      ⟨3877, 3941, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_37 :
    pcp109_odBoxOk 3
      ⟨3941, 4005, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_38 :
    pcp109_odBoxOk 3
      ⟨4005, 4069, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_39 :
    pcp109_odBoxOk 3
      ⟨4069, 4133, 512, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_40 :
    pcp109_odBoxOk 3
      ⟨4133, 4197, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_41 :
    pcp109_odBoxOk 3
      ⟨4197, 4261, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_42 :
    pcp109_odBoxOk 3
      ⟨4261, 4325, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_43 :
    pcp109_odBoxOk 3
      ⟨4325, 4389, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_44 :
    pcp109_odBoxOk 3
      ⟨4389, 4453, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_45 :
    pcp109_odBoxOk 3
      ⟨4453, 4517, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_46 :
    pcp109_odBoxOk 3
      ⟨4517, 4581, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_47 :
    pcp109_odBoxOk 3
      ⟨4581, 4645, 512, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_48 :
    pcp109_odBoxOk 3
      ⟨4645, 4709, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_49 :
    pcp109_odBoxOk 3
      ⟨4709, 4773, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_50 :
    pcp109_odBoxOk 3
      ⟨4773, 4837, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_51 :
    pcp109_odBoxOk 3
      ⟨4837, 4901, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_52 :
    pcp109_odBoxOk 3
      ⟨4901, 4965, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_53 :
    pcp109_odBoxOk 3
      ⟨4965, 5029, 512, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_54 :
    pcp109_odBoxOk 3
      ⟨5029, 5093, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_55 :
    pcp109_odBoxOk 3
      ⟨5093, 5157, 512, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_56 :
    pcp109_odBoxOk 3
      ⟨5157, 5285, 512, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_57 :
    pcp109_odBoxOk 3
      ⟨5285, 5413, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_58 :
    pcp109_odBoxOk 3
      ⟨5413, 5541, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_59 :
    pcp109_odBoxOk 3
      ⟨5541, 5669, 512, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_60 :
    pcp109_odBoxOk 3
      ⟨5669, 5797, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_61 :
    pcp109_odBoxOk 3
      ⟨5797, 5925, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_62 :
    pcp109_odBoxOk 3
      ⟨5925, 6053, 512, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_63 :
    pcp109_odBoxOk 3
      ⟨6053, 6181, 512, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_64 :
    pcp109_odBoxOk 3
      ⟨6181, 6309, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_65 :
    pcp109_odBoxOk 3
      ⟨6309, 6437, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_66 :
    pcp109_odBoxOk 3
      ⟨6437, 6565, 512, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_67 :
    pcp109_odBoxOk 3
      ⟨6565, 6821, 512, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_68 :
    pcp109_odBoxOk 3
      ⟨6821, 7077, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_69 :
    pcp109_odBoxOk 3
      ⟨7077, 7333, 512, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_70 :
    pcp109_odBoxOk 3
      ⟨7333, 7589, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_71 :
    pcp109_odBoxOk 3
      ⟨7589, 7845, 512, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_72 :
    pcp109_odBoxOk 3
      ⟨7845, 8101, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_73 :
    pcp109_odBoxOk 3
      ⟨8101, 8357, 512, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_74 :
    pcp109_odBoxOk 3
      ⟨8357, 8613, 512, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_75 :
    pcp109_odBoxOk 3
      ⟨8613, 8869, 512, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_76 :
    pcp109_odBoxOk 3
      ⟨8869, 9125, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_77 :
    pcp109_odBoxOk 3
      ⟨9125, 9381, 512, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_78 :
    pcp109_odBoxOk 3
      ⟨9381, 9893, 512, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_79 :
    pcp109_odBoxOk 3
      ⟨9893, 10405, 512, 29, 9, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_80 :
    pcp109_odBoxOk 3
      ⟨10405, 10917, 512, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_81 :
    pcp109_odBoxOk 3
      ⟨10917, 11429, 512, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_82 :
    pcp109_odBoxOk 3
      ⟨11429, 11941, 512, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_83 :
    pcp109_odBoxOk 3
      ⟨11941, 12453, 512, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_84 :
    pcp109_odBoxOk 3
      ⟨12453, 12965, 512, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_85 :
    pcp109_odBoxOk 3
      ⟨12965, 13477, 512, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_86 :
    pcp109_odBoxOk 3
      ⟨13477, 13989, 512, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_87 :
    pcp109_odBoxOk 3
      ⟨13989, 14501, 512, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_88 :
    pcp109_odBoxOk 3
      ⟨14501, 15013, 512, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_89 :
    pcp109_odBoxOk 3
      ⟨15013, 16037, 512, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_90 :
    pcp109_odBoxOk 3
      ⟨16037, 17061, 512, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_91 :
    pcp109_odBoxOk 3
      ⟨17061, 18085, 512, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_92 :
    pcp109_odBoxOk 3
      ⟨18085, 19109, 512, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_93 :
    pcp109_odBoxOk 3
      ⟨19109, 20133, 512, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_94 :
    pcp109_odBoxOk 3
      ⟨20133, 21157, 512, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_95 :
    pcp109_odBoxOk 3
      ⟨21157, 22181, 512, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_96 :
    pcp109_odBoxOk 3
      ⟨22181, 23205, 512, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp109_od3_s1_97 :
    pcp109_odBoxOk 3
      ⟨23205, 24576, 512, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp109_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨2391, 2393, 512, 50, 14, 1, false⟩, ⟨2393, 2397, 512, 44, 14, 1, false⟩,
   ⟨2397, 2405, 512, 44, 14, 1, false⟩, ⟨2405, 2413, 512, 44, 13, 1, false⟩,
   ⟨2413, 2421, 512, 44, 12, 1, false⟩, ⟨2421, 2437, 512, 44, 14, 1, false⟩,
   ⟨2437, 2453, 512, 44, 12, 1, false⟩, ⟨2453, 2469, 512, 44, 12, 1, false⟩,
   ⟨2469, 2485, 512, 44, 11, 1, false⟩, ⟨2485, 2501, 512, 44, 11, 1, false⟩,
   ⟨2501, 2533, 512, 44, 13, 1, false⟩, ⟨2533, 2565, 512, 44, 11, 1, false⟩,
   ⟨2565, 2597, 512, 43, 11, 1, false⟩, ⟨2597, 2629, 512, 43, 10, 1, false⟩,
   ⟨2629, 2661, 512, 43, 10, 1, false⟩, ⟨2661, 2693, 512, 43, 9, 1, false⟩,
   ⟨2693, 2725, 512, 43, 9, 1, false⟩, ⟨2725, 2757, 512, 43, 9, 1, false⟩,
   ⟨2757, 2789, 512, 43, 9, 1, false⟩, ⟨2789, 2853, 512, 43, 11, 1, false⟩,
   ⟨2853, 2917, 512, 43, 10, 1, false⟩, ⟨2917, 2981, 512, 43, 9, 1, false⟩,
   ⟨2981, 3045, 512, 43, 9, 1, false⟩, ⟨3045, 3109, 512, 43, 9, 1, false⟩,
   ⟨3109, 3173, 512, 42, 9, 1, false⟩, ⟨3173, 3237, 512, 42, 8, 1, false⟩,
   ⟨3237, 3301, 512, 42, 8, 1, false⟩, ⟨3301, 3365, 512, 42, 8, 1, false⟩,
   ⟨3365, 3429, 512, 42, 8, 1, false⟩, ⟨3429, 3493, 512, 42, 8, 1, false⟩,
   ⟨3493, 3557, 512, 42, 8, 1, false⟩, ⟨3557, 3621, 512, 42, 8, 1, false⟩,
   ⟨3621, 3685, 512, 41, 8, 1, false⟩, ⟨3685, 3749, 512, 41, 7, 1, false⟩,
   ⟨3749, 3813, 512, 41, 7, 1, false⟩, ⟨3813, 3877, 512, 41, 7, 1, false⟩,
   ⟨3877, 3941, 512, 41, 7, 1, false⟩, ⟨3941, 4005, 512, 41, 7, 1, false⟩,
   ⟨4005, 4069, 512, 41, 7, 1, false⟩, ⟨4069, 4133, 512, 41, 7, 1, false⟩,
   ⟨4133, 4197, 512, 40, 7, 1, false⟩, ⟨4197, 4261, 512, 40, 7, 1, false⟩,
   ⟨4261, 4325, 512, 40, 7, 1, false⟩, ⟨4325, 4389, 512, 40, 7, 1, false⟩,
   ⟨4389, 4453, 512, 40, 7, 1, false⟩, ⟨4453, 4517, 512, 40, 7, 1, false⟩,
   ⟨4517, 4581, 512, 40, 7, 1, false⟩, ⟨4581, 4645, 512, 40, 7, 1, false⟩,
   ⟨4645, 4709, 512, 39, 7, 1, false⟩, ⟨4709, 4773, 512, 39, 7, 1, false⟩,
   ⟨4773, 4837, 512, 39, 7, 1, false⟩, ⟨4837, 4901, 512, 39, 7, 1, false⟩,
   ⟨4901, 4965, 512, 39, 7, 1, false⟩, ⟨4965, 5029, 512, 39, 7, 1, false⟩,
   ⟨5029, 5093, 512, 39, 6, 1, false⟩, ⟨5093, 5157, 512, 39, 6, 1, false⟩,
   ⟨5157, 5285, 512, 38, 9, 1, false⟩, ⟨5285, 5413, 512, 38, 7, 1, false⟩,
   ⟨5413, 5541, 512, 38, 7, 1, false⟩, ⟨5541, 5669, 512, 38, 7, 1, false⟩]
def pcp109_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨5669, 5797, 512, 37, 6, 1, false⟩, ⟨5797, 5925, 512, 37, 6, 1, false⟩,
   ⟨5925, 6053, 512, 37, 6, 1, false⟩, ⟨6053, 6181, 512, 37, 5, 1, false⟩,
   ⟨6181, 6309, 512, 36, 5, 1, false⟩, ⟨6309, 6437, 512, 36, 5, 1, false⟩,
   ⟨6437, 6565, 512, 36, 5, 1, false⟩, ⟨6565, 6821, 512, 36, 8, 1, false⟩,
   ⟨6821, 7077, 512, 35, 6, 1, false⟩, ⟨7077, 7333, 512, 35, 6, 1, false⟩,
   ⟨7333, 7589, 512, 34, 5, 1, false⟩, ⟨7589, 7845, 512, 34, 5, 1, false⟩,
   ⟨7845, 8101, 512, 33, 5, 1, false⟩, ⟨8101, 8357, 512, 33, 5, 1, false⟩,
   ⟨8357, 8613, 512, 32, 6, 0, false⟩, ⟨8613, 8869, 512, 32, 5, 0, false⟩,
   ⟨8869, 9125, 512, 31, 5, 0, false⟩, ⟨9125, 9381, 512, 31, 5, 0, false⟩,
   ⟨9381, 9893, 512, 30, 6, 1, false⟩, ⟨9893, 10405, 512, 29, 9, 0, false⟩,
   ⟨10405, 10917, 512, 28, 6, 0, false⟩, ⟨10917, 11429, 512, 27, 5, 0, false⟩,
   ⟨11429, 11941, 512, 26, 5, 0, false⟩, ⟨11941, 12453, 512, 25, 5, 0, false⟩,
   ⟨12453, 12965, 512, 24, 4, 0, false⟩, ⟨12965, 13477, 512, 23, 4, 0, false⟩,
   ⟨13477, 13989, 512, 22, 4, 0, false⟩, ⟨13989, 14501, 512, 21, 4, 0, false⟩,
   ⟨14501, 15013, 512, 20, 4, 0, false⟩, ⟨15013, 16037, 512, 19, 7, 0, false⟩,
   ⟨16037, 17061, 512, 17, 5, 0, false⟩, ⟨17061, 18085, 512, 15, 5, 0, false⟩,
   ⟨18085, 19109, 512, 13, 5, 0, false⟩, ⟨19109, 20133, 512, 11, 5, 0, false⟩,
   ⟨20133, 21157, 512, 9, 4, 0, false⟩, ⟨21157, 22181, 512, 7, 4, 0, false⟩,
   ⟨22181, 23205, 512, 5, 4, 0, false⟩, ⟨23205, 24576, 512, 3, 3, 0, false⟩]
def pcp109_od3_s1_boxes : List OddFastBox :=
  pcp109_od3_s1_boxes_c0 ++ pcp109_od3_s1_boxes_c1
private theorem pcp109_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 3 48 1 24576 512
      5669 512 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 3 48 1 24576 512
      2391 512 (pcp109_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_59 <|
  hr
private theorem pcp109_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 3 48 1 24576 512
      5669 512 pcp109_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp109_od3_s1_97 <|
  checkOddSegFast_nil (by decide)
theorem pcp109_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp109_pPos pcp109_pNeg pcp109_pPosCol pcp109_pNegCol
      2585 2592 6090 6135 5000 3 48 1 24576 512
      2391 512 pcp109_od3_s1_boxes = true :=
  pcp109_od3_s1_ok_s0 <|
  pcp109_od3_s1_ok_last

theorem pcp109_od3_s1 :
    OnRect 2585 2592 6090 6135 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp109_alpha 48 1 3
        2391 512 24576 512) :=
  pcp109_oddSeg 3 2391 512 (by decide) 24576 512 (by decide)
    pcp109_od3_s1_boxes rfl pcp109_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
