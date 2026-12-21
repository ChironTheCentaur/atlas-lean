/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP025Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[61/50,123/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp025_od3_s0_0 :
    pcp025_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_1 :
    pcp025_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_2 :
    pcp025_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_3 :
    pcp025_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_4 :
    pcp025_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_5 :
    pcp025_odBoxOk 3
      ⟨268, 269, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_6 :
    pcp025_odBoxOk 3
      ⟨538, 539, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp025_od3_s0_7 :
    pcp025_odBoxOk 3
      ⟨539, 540, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
def pcp025_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 12, 4, true⟩, ⟨130, 131, 32, 44, 12, 1, true⟩,
   ⟨131, 132, 32, 44, 12, 1, true⟩, ⟨132, 133, 32, 44, 14, 1, true⟩,
   ⟨133, 134, 32, 44, 13, 4, true⟩, ⟨268, 269, 64, 44, 13, 4, true⟩,
   ⟨538, 539, 128, 44, 14, 4, true⟩, ⟨539, 540, 128, 44, 16, 5, true⟩]
theorem pcp025_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 540 128 64 16 pcp025_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp025_od3_s0 :
    OnRect 1027 1030 2440 2460 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp025_alpha 48 1 3
        64 16 540 128) :=
  pcp025_oddSeg 3 64 16 (by decide) 540 128 (by decide)
    pcp025_od3_s0_boxes rfl pcp025_od3_s0_ok

theorem pcp025_od3_s1_0 :
    pcp025_odBoxOk 3
      ⟨319, 320, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_1 :
    pcp025_odBoxOk 3
      ⟨320, 321, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_2 :
    pcp025_odBoxOk 3
      ⟨321, 323, 64, 43, 15, 2, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_3 :
    pcp025_odBoxOk 3
      ⟨323, 325, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_4 :
    pcp025_odBoxOk 3
      ⟨325, 327, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_5 :
    pcp025_odBoxOk 3
      ⟨327, 329, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_6 :
    pcp025_odBoxOk 3
      ⟨329, 331, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_7 :
    pcp025_odBoxOk 3
      ⟨331, 333, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_8 :
    pcp025_odBoxOk 3
      ⟨333, 335, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_9 :
    pcp025_odBoxOk 3
      ⟨335, 337, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_10 :
    pcp025_odBoxOk 3
      ⟨337, 339, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_11 :
    pcp025_odBoxOk 3
      ⟨339, 343, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_12 :
    pcp025_odBoxOk 3
      ⟨343, 347, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_13 :
    pcp025_odBoxOk 3
      ⟨347, 351, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_14 :
    pcp025_odBoxOk 3
      ⟨351, 355, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_15 :
    pcp025_odBoxOk 3
      ⟨355, 359, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_16 :
    pcp025_odBoxOk 3
      ⟨359, 363, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_17 :
    pcp025_odBoxOk 3
      ⟨363, 367, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_18 :
    pcp025_odBoxOk 3
      ⟨367, 371, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_19 :
    pcp025_odBoxOk 3
      ⟨371, 375, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_20 :
    pcp025_odBoxOk 3
      ⟨375, 379, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_21 :
    pcp025_odBoxOk 3
      ⟨379, 383, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_22 :
    pcp025_odBoxOk 3
      ⟨383, 387, 64, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_23 :
    pcp025_odBoxOk 3
      ⟨387, 391, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_24 :
    pcp025_odBoxOk 3
      ⟨391, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_25 :
    pcp025_odBoxOk 3
      ⟨395, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_26 :
    pcp025_odBoxOk 3
      ⟨399, 403, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_27 :
    pcp025_odBoxOk 3
      ⟨403, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_28 :
    pcp025_odBoxOk 3
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_29 :
    pcp025_odBoxOk 3
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_30 :
    pcp025_odBoxOk 3
      ⟨415, 419, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_31 :
    pcp025_odBoxOk 3
      ⟨419, 423, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_32 :
    pcp025_odBoxOk 3
      ⟨423, 427, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_33 :
    pcp025_odBoxOk 3
      ⟨427, 431, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_34 :
    pcp025_odBoxOk 3
      ⟨431, 435, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_35 :
    pcp025_odBoxOk 3
      ⟨435, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_36 :
    pcp025_odBoxOk 3
      ⟨439, 443, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_37 :
    pcp025_odBoxOk 3
      ⟨443, 447, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_38 :
    pcp025_odBoxOk 3
      ⟨447, 451, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_39 :
    pcp025_odBoxOk 3
      ⟨451, 455, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_40 :
    pcp025_odBoxOk 3
      ⟨455, 459, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_41 :
    pcp025_odBoxOk 3
      ⟨459, 463, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_42 :
    pcp025_odBoxOk 3
      ⟨463, 467, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_43 :
    pcp025_odBoxOk 3
      ⟨467, 471, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_44 :
    pcp025_odBoxOk 3
      ⟨471, 475, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_45 :
    pcp025_odBoxOk 3
      ⟨475, 479, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_46 :
    pcp025_odBoxOk 3
      ⟨479, 483, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_47 :
    pcp025_odBoxOk 3
      ⟨483, 487, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_48 :
    pcp025_odBoxOk 3
      ⟨487, 491, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_49 :
    pcp025_odBoxOk 3
      ⟨491, 495, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_50 :
    pcp025_odBoxOk 3
      ⟨495, 499, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_51 :
    pcp025_odBoxOk 3
      ⟨499, 503, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_52 :
    pcp025_odBoxOk 3
      ⟨503, 507, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_53 :
    pcp025_odBoxOk 3
      ⟨507, 511, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_54 :
    pcp025_odBoxOk 3
      ⟨511, 515, 64, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_55 :
    pcp025_odBoxOk 3
      ⟨515, 519, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_56 :
    pcp025_odBoxOk 3
      ⟨519, 523, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_57 :
    pcp025_odBoxOk 3
      ⟨523, 527, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_58 :
    pcp025_odBoxOk 3
      ⟨527, 531, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_59 :
    pcp025_odBoxOk 3
      ⟨531, 535, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_60 :
    pcp025_odBoxOk 3
      ⟨535, 539, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_61 :
    pcp025_odBoxOk 3
      ⟨539, 543, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_62 :
    pcp025_odBoxOk 3
      ⟨543, 547, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_63 :
    pcp025_odBoxOk 3
      ⟨547, 551, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_64 :
    pcp025_odBoxOk 3
      ⟨551, 555, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_65 :
    pcp025_odBoxOk 3
      ⟨555, 563, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_66 :
    pcp025_odBoxOk 3
      ⟨563, 571, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_67 :
    pcp025_odBoxOk 3
      ⟨571, 579, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_68 :
    pcp025_odBoxOk 3
      ⟨579, 587, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_69 :
    pcp025_odBoxOk 3
      ⟨587, 595, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_70 :
    pcp025_odBoxOk 3
      ⟨595, 603, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_71 :
    pcp025_odBoxOk 3
      ⟨603, 611, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_72 :
    pcp025_odBoxOk 3
      ⟨611, 619, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_73 :
    pcp025_odBoxOk 3
      ⟨619, 627, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_74 :
    pcp025_odBoxOk 3
      ⟨627, 635, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_75 :
    pcp025_odBoxOk 3
      ⟨635, 643, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_76 :
    pcp025_odBoxOk 3
      ⟨643, 651, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_77 :
    pcp025_odBoxOk 3
      ⟨651, 659, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_78 :
    pcp025_odBoxOk 3
      ⟨659, 667, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_79 :
    pcp025_odBoxOk 3
      ⟨667, 683, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_80 :
    pcp025_odBoxOk 3
      ⟨683, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_81 :
    pcp025_odBoxOk 3
      ⟨699, 715, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_82 :
    pcp025_odBoxOk 3
      ⟨715, 731, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_83 :
    pcp025_odBoxOk 3
      ⟨731, 747, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_84 :
    pcp025_odBoxOk 3
      ⟨747, 763, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_85 :
    pcp025_odBoxOk 3
      ⟨763, 779, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_86 :
    pcp025_odBoxOk 3
      ⟨779, 795, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_87 :
    pcp025_odBoxOk 3
      ⟨795, 811, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_88 :
    pcp025_odBoxOk 3
      ⟨811, 827, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_89 :
    pcp025_odBoxOk 3
      ⟨827, 843, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_90 :
    pcp025_odBoxOk 3
      ⟨843, 859, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_91 :
    pcp025_odBoxOk 3
      ⟨859, 875, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_92 :
    pcp025_odBoxOk 3
      ⟨875, 907, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_93 :
    pcp025_odBoxOk 3
      ⟨907, 939, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_94 :
    pcp025_odBoxOk 3
      ⟨939, 971, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_95 :
    pcp025_odBoxOk 3
      ⟨971, 1003, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_96 :
    pcp025_odBoxOk 3
      ⟨1003, 1035, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_97 :
    pcp025_odBoxOk 3
      ⟨1035, 1067, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_98 :
    pcp025_odBoxOk 3
      ⟨1067, 1099, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_99 :
    pcp025_odBoxOk 3
      ⟨1099, 1131, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_100 :
    pcp025_odBoxOk 3
      ⟨1131, 1163, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_101 :
    pcp025_odBoxOk 3
      ⟨1163, 1195, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_102 :
    pcp025_odBoxOk 3
      ⟨1195, 1227, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_103 :
    pcp025_odBoxOk 3
      ⟨1227, 1259, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_104 :
    pcp025_odBoxOk 3
      ⟨1259, 1323, 64, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_105 :
    pcp025_odBoxOk 3
      ⟨1323, 1387, 64, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_106 :
    pcp025_odBoxOk 3
      ⟨1387, 1451, 64, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_107 :
    pcp025_odBoxOk 3
      ⟨1451, 1515, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_108 :
    pcp025_odBoxOk 3
      ⟨1515, 1579, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_109 :
    pcp025_odBoxOk 3
      ⟨1579, 1643, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_110 :
    pcp025_odBoxOk 3
      ⟨1643, 1707, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_111 :
    pcp025_odBoxOk 3
      ⟨1707, 1771, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_112 :
    pcp025_odBoxOk 3
      ⟨1771, 1835, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_113 :
    pcp025_odBoxOk 3
      ⟨1835, 1899, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_114 :
    pcp025_odBoxOk 3
      ⟨1899, 1963, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_115 :
    pcp025_odBoxOk 3
      ⟨1963, 2027, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_116 :
    pcp025_odBoxOk 3
      ⟨2027, 2091, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_117 :
    pcp025_odBoxOk 3
      ⟨2091, 2219, 64, 16, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_118 :
    pcp025_odBoxOk 3
      ⟨2219, 2347, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_119 :
    pcp025_odBoxOk 3
      ⟨2347, 2475, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_120 :
    pcp025_odBoxOk 3
      ⟨2475, 2603, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_121 :
    pcp025_odBoxOk 3
      ⟨2603, 2731, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_122 :
    pcp025_odBoxOk 3
      ⟨2731, 2859, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_123 :
    pcp025_odBoxOk 3
      ⟨5718, 5931, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp025_od3_s1_124 :
    pcp025_odBoxOk 3
      ⟨5931, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp025_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨319, 320, 64, 44, 15, 1, false⟩, ⟨320, 321, 64, 43, 13, 1, false⟩,
   ⟨321, 323, 64, 43, 15, 2, false⟩, ⟨323, 325, 64, 43, 13, 1, false⟩,
   ⟨325, 327, 64, 43, 12, 1, false⟩, ⟨327, 329, 64, 43, 12, 1, false⟩,
   ⟨329, 331, 64, 43, 11, 1, false⟩, ⟨331, 333, 64, 43, 11, 1, false⟩,
   ⟨333, 335, 64, 43, 11, 1, false⟩, ⟨335, 337, 64, 43, 11, 1, false⟩,
   ⟨337, 339, 64, 43, 10, 1, false⟩, ⟨339, 343, 64, 43, 13, 1, false⟩,
   ⟨343, 347, 64, 43, 12, 1, false⟩, ⟨347, 351, 64, 43, 11, 1, false⟩,
   ⟨351, 355, 64, 43, 11, 1, false⟩, ⟨355, 359, 64, 43, 11, 1, false⟩,
   ⟨359, 363, 64, 43, 10, 1, false⟩, ⟨363, 367, 64, 43, 10, 1, false⟩,
   ⟨367, 371, 64, 43, 10, 1, false⟩, ⟨371, 375, 64, 43, 10, 1, false⟩,
   ⟨375, 379, 64, 43, 10, 1, false⟩, ⟨379, 383, 64, 43, 10, 1, false⟩,
   ⟨383, 387, 64, 43, 10, 1, false⟩, ⟨387, 391, 64, 42, 10, 1, false⟩,
   ⟨391, 395, 64, 42, 10, 1, false⟩, ⟨395, 399, 64, 42, 10, 1, false⟩,
   ⟨399, 403, 64, 42, 10, 1, false⟩, ⟨403, 407, 64, 42, 10, 1, false⟩,
   ⟨407, 411, 64, 42, 9, 1, false⟩, ⟨411, 415, 64, 42, 9, 1, false⟩,
   ⟨415, 419, 64, 42, 9, 1, false⟩, ⟨419, 423, 64, 42, 9, 1, false⟩,
   ⟨423, 427, 64, 42, 9, 1, false⟩, ⟨427, 431, 64, 42, 9, 1, false⟩,
   ⟨431, 435, 64, 42, 9, 1, false⟩, ⟨435, 439, 64, 42, 9, 1, false⟩,
   ⟨439, 443, 64, 42, 9, 1, false⟩, ⟨443, 447, 64, 42, 10, 1, false⟩,
   ⟨447, 451, 64, 42, 10, 1, false⟩, ⟨451, 455, 64, 41, 10, 1, false⟩,
   ⟨455, 459, 64, 41, 10, 1, false⟩, ⟨459, 463, 64, 41, 10, 1, false⟩,
   ⟨463, 467, 64, 41, 10, 1, false⟩, ⟨467, 471, 64, 41, 10, 1, false⟩,
   ⟨471, 475, 64, 41, 10, 1, false⟩, ⟨475, 479, 64, 41, 10, 1, false⟩,
   ⟨479, 483, 64, 41, 10, 1, false⟩, ⟨483, 487, 64, 41, 10, 1, false⟩,
   ⟨487, 491, 64, 41, 10, 1, false⟩, ⟨491, 495, 64, 41, 10, 1, false⟩,
   ⟨495, 499, 64, 41, 9, 1, false⟩, ⟨499, 503, 64, 41, 9, 1, false⟩,
   ⟨503, 507, 64, 41, 9, 1, false⟩, ⟨507, 511, 64, 41, 9, 1, false⟩,
   ⟨511, 515, 64, 41, 9, 1, false⟩, ⟨515, 519, 64, 40, 9, 1, false⟩,
   ⟨519, 523, 64, 40, 9, 1, false⟩, ⟨523, 527, 64, 40, 9, 1, false⟩,
   ⟨527, 531, 64, 40, 8, 1, false⟩, ⟨531, 535, 64, 40, 8, 1, false⟩]
def pcp025_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨535, 539, 64, 40, 8, 1, false⟩, ⟨539, 543, 64, 40, 8, 1, false⟩,
   ⟨543, 547, 64, 40, 8, 1, false⟩, ⟨547, 551, 64, 40, 8, 1, false⟩,
   ⟨551, 555, 64, 40, 8, 1, false⟩, ⟨555, 563, 64, 40, 11, 1, false⟩,
   ⟨563, 571, 64, 40, 9, 1, false⟩, ⟨571, 579, 64, 40, 9, 1, false⟩,
   ⟨579, 587, 64, 39, 8, 1, false⟩, ⟨587, 595, 64, 39, 8, 1, false⟩,
   ⟨595, 603, 64, 39, 7, 1, false⟩, ⟨603, 611, 64, 39, 7, 1, false⟩,
   ⟨611, 619, 64, 39, 7, 1, false⟩, ⟨619, 627, 64, 39, 7, 1, false⟩,
   ⟨627, 635, 64, 39, 7, 1, false⟩, ⟨635, 643, 64, 39, 7, 1, false⟩,
   ⟨643, 651, 64, 38, 6, 1, false⟩, ⟨651, 659, 64, 38, 6, 1, false⟩,
   ⟨659, 667, 64, 38, 6, 1, false⟩, ⟨667, 683, 64, 38, 9, 1, false⟩,
   ⟨683, 699, 64, 38, 7, 1, false⟩, ⟨699, 715, 64, 38, 7, 1, false⟩,
   ⟨715, 731, 64, 37, 7, 1, false⟩, ⟨731, 747, 64, 37, 6, 1, false⟩,
   ⟨747, 763, 64, 37, 6, 1, false⟩, ⟨763, 779, 64, 37, 6, 1, false⟩,
   ⟨779, 795, 64, 36, 6, 1, false⟩, ⟨795, 811, 64, 36, 5, 1, false⟩,
   ⟨811, 827, 64, 36, 5, 1, false⟩, ⟨827, 843, 64, 36, 5, 1, false⟩,
   ⟨843, 859, 64, 35, 5, 1, false⟩, ⟨859, 875, 64, 35, 5, 1, false⟩,
   ⟨875, 907, 64, 35, 7, 1, false⟩, ⟨907, 939, 64, 34, 6, 1, false⟩,
   ⟨939, 971, 64, 34, 6, 1, false⟩, ⟨971, 1003, 64, 33, 6, 1, false⟩,
   ⟨1003, 1035, 64, 33, 5, 1, false⟩, ⟨1035, 1067, 64, 32, 5, 1, false⟩,
   ⟨1067, 1099, 64, 32, 5, 1, false⟩, ⟨1099, 1131, 64, 31, 5, 1, false⟩,
   ⟨1131, 1163, 64, 31, 5, 1, false⟩, ⟨1163, 1195, 64, 30, 7, 0, false⟩,
   ⟨1195, 1227, 64, 30, 6, 0, false⟩, ⟨1227, 1259, 64, 29, 5, 0, false⟩,
   ⟨1259, 1323, 64, 29, 7, 1, false⟩, ⟨1323, 1387, 64, 28, 6, 1, false⟩,
   ⟨1387, 1451, 64, 27, 5, 1, false⟩, ⟨1451, 1515, 64, 26, 6, 0, false⟩,
   ⟨1515, 1579, 64, 25, 5, 0, false⟩, ⟨1579, 1643, 64, 24, 5, 0, false⟩,
   ⟨1643, 1707, 64, 23, 5, 0, false⟩, ⟨1707, 1771, 64, 22, 5, 0, false⟩,
   ⟨1771, 1835, 64, 21, 4, 0, false⟩, ⟨1835, 1899, 64, 20, 4, 0, false⟩,
   ⟨1899, 1963, 64, 19, 4, 0, false⟩, ⟨1963, 2027, 64, 18, 4, 0, false⟩,
   ⟨2027, 2091, 64, 17, 4, 0, false⟩, ⟨2091, 2219, 64, 16, 12, 0, false⟩,
   ⟨2219, 2347, 64, 14, 6, 0, false⟩, ⟨2347, 2475, 64, 12, 5, 0, false⟩]
def pcp025_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨2475, 2603, 64, 10, 5, 0, false⟩, ⟨2603, 2731, 64, 8, 5, 0, false⟩,
   ⟨2731, 2859, 64, 6, 4, 0, false⟩, ⟨5718, 5931, 128, 4, 4, 0, false⟩,
   ⟨5931, 6144, 128, 2, 2, 0, false⟩]
def pcp025_od3_s1_boxes : List OddFastBox :=
  pcp025_od3_s1_boxes_c0 ++ pcp025_od3_s1_boxes_c1 ++ pcp025_od3_s1_boxes_c2
private theorem pcp025_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      535 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      319 64 (pcp025_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_59 <|
  hr
private theorem pcp025_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      2475 64 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      535 64 (pcp025_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_119 <|
  hr
private theorem pcp025_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      2475 64 pcp025_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp025_od3_s1_124 <|
  checkOddSegFast_nil (by decide)
theorem pcp025_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp025_pPos pcp025_pNeg pcp025_pPosCol pcp025_pNegCol
      1027 1030 2440 2460 2000 3 48 1 6144 128
      319 64 pcp025_od3_s1_boxes = true :=
  pcp025_od3_s1_ok_s0 <|
  pcp025_od3_s1_ok_s1 <|
  pcp025_od3_s1_ok_last

theorem pcp025_od3_s1 :
    OnRect 1027 1030 2440 2460 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp025_alpha 48 1 3
        319 64 6144 128) :=
  pcp025_oddSeg 3 319 64 (by decide) 6144 128 (by decide)
    pcp025_od3_s1_boxes rfl pcp025_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
