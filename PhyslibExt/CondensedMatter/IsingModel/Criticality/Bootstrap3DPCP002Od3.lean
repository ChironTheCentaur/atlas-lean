/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP002Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[697/500,349/250]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp002_od3_s0_0 :
    pcp002_odBoxOk 3
      ⟨257, 258, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_1 :
    pcp002_odBoxOk 3
      ⟨129, 130, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_2 :
    pcp002_odBoxOk 3
      ⟨130, 131, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_3 :
    pcp002_odBoxOk 3
      ⟨131, 132, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_4 :
    pcp002_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_5 :
    pcp002_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_6 :
    pcp002_odBoxOk 3
      ⟨134, 135, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_7 :
    pcp002_odBoxOk 3
      ⟨135, 136, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_8 :
    pcp002_odBoxOk 3
      ⟨136, 137, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_9 :
    pcp002_odBoxOk 3
      ⟨137, 138, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_10 :
    pcp002_odBoxOk 3
      ⟨138, 139, 32, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_11 :
    pcp002_odBoxOk 3
      ⟨139, 140, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_12 :
    pcp002_odBoxOk 3
      ⟨280, 281, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_13 :
    pcp002_odBoxOk 3
      ⟨281, 282, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_14 :
    pcp002_odBoxOk 3
      ⟨282, 283, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_15 :
    pcp002_odBoxOk 3
      ⟨283, 284, 64, 44, 15, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_16 :
    pcp002_odBoxOk 3
      ⟨284, 285, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_17 :
    pcp002_odBoxOk 3
      ⟨285, 286, 64, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_18 :
    pcp002_odBoxOk 3
      ⟨286, 287, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_19 :
    pcp002_odBoxOk 3
      ⟨574, 575, 128, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp002_od3_s0_20 :
    pcp002_odBoxOk 3
      ⟨575, 576, 128, 44, 16, 4, true⟩ = true := by
  decide +kernel
def pcp002_od3_s0_boxes : List OddFastBox :=
  [⟨257, 258, 64, 44, 15, 1, true⟩, ⟨129, 130, 32, 44, 14, 4, true⟩,
   ⟨130, 131, 32, 44, 14, 1, true⟩, ⟨131, 132, 32, 44, 14, 1, true⟩,
   ⟨132, 133, 32, 44, 14, 1, true⟩, ⟨133, 134, 32, 44, 13, 1, true⟩,
   ⟨134, 135, 32, 44, 14, 1, true⟩, ⟨135, 136, 32, 44, 14, 1, true⟩,
   ⟨136, 137, 32, 44, 14, 1, true⟩, ⟨137, 138, 32, 44, 14, 1, true⟩,
   ⟨138, 139, 32, 44, 15, 1, true⟩, ⟨139, 140, 32, 44, 15, 4, true⟩,
   ⟨280, 281, 64, 44, 14, 1, true⟩, ⟨281, 282, 64, 44, 14, 1, true⟩,
   ⟨282, 283, 64, 44, 14, 1, true⟩, ⟨283, 284, 64, 44, 15, 1, true⟩,
   ⟨284, 285, 64, 44, 16, 1, true⟩, ⟨285, 286, 64, 44, 15, 4, true⟩,
   ⟨286, 287, 64, 44, 16, 4, true⟩, ⟨574, 575, 128, 44, 15, 4, true⟩,
   ⟨575, 576, 128, 44, 16, 4, true⟩]
theorem pcp002_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 576 128 257 64 pcp002_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s0_20 <|
  checkOddSegFast_nil (by decide)

theorem pcp002_od3_s0 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 3
        257 64 576 128) :=
  pcp002_oddSeg 3 257 64 (by decide) 576 128 (by decide)
    pcp002_od3_s0_boxes rfl pcp002_od3_s0_ok

theorem pcp002_od3_s1_0 :
    pcp002_odBoxOk 3
      ⟨1232, 1233, 256, 50, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_1 :
    pcp002_odBoxOk 3
      ⟨1233, 1234, 256, 50, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_2 :
    pcp002_odBoxOk 3
      ⟨617, 618, 128, 44, 17, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_3 :
    pcp002_odBoxOk 3
      ⟨618, 619, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_4 :
    pcp002_odBoxOk 3
      ⟨619, 620, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_5 :
    pcp002_odBoxOk 3
      ⟨620, 621, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_6 :
    pcp002_odBoxOk 3
      ⟨621, 622, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_7 :
    pcp002_odBoxOk 3
      ⟨622, 623, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_8 :
    pcp002_odBoxOk 3
      ⟨623, 625, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_9 :
    pcp002_odBoxOk 3
      ⟨625, 627, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_10 :
    pcp002_odBoxOk 3
      ⟨627, 629, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_11 :
    pcp002_odBoxOk 3
      ⟨629, 631, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_12 :
    pcp002_odBoxOk 3
      ⟨631, 633, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_13 :
    pcp002_odBoxOk 3
      ⟨633, 635, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_14 :
    pcp002_odBoxOk 3
      ⟨635, 637, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_15 :
    pcp002_odBoxOk 3
      ⟨637, 639, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_16 :
    pcp002_odBoxOk 3
      ⟨639, 641, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_17 :
    pcp002_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_18 :
    pcp002_odBoxOk 3
      ⟨643, 645, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_19 :
    pcp002_odBoxOk 3
      ⟨645, 647, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_20 :
    pcp002_odBoxOk 3
      ⟨647, 649, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_21 :
    pcp002_odBoxOk 3
      ⟨649, 651, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_22 :
    pcp002_odBoxOk 3
      ⟨651, 655, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_23 :
    pcp002_odBoxOk 3
      ⟨655, 659, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_24 :
    pcp002_odBoxOk 3
      ⟨659, 663, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_25 :
    pcp002_odBoxOk 3
      ⟨663, 667, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_26 :
    pcp002_odBoxOk 3
      ⟨667, 671, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_27 :
    pcp002_odBoxOk 3
      ⟨671, 675, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_28 :
    pcp002_odBoxOk 3
      ⟨675, 679, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_29 :
    pcp002_odBoxOk 3
      ⟨679, 683, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_30 :
    pcp002_odBoxOk 3
      ⟨683, 687, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_31 :
    pcp002_odBoxOk 3
      ⟨687, 691, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_32 :
    pcp002_odBoxOk 3
      ⟨691, 695, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_33 :
    pcp002_odBoxOk 3
      ⟨695, 699, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_34 :
    pcp002_odBoxOk 3
      ⟨699, 703, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_35 :
    pcp002_odBoxOk 3
      ⟨703, 707, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_36 :
    pcp002_odBoxOk 3
      ⟨707, 711, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_37 :
    pcp002_odBoxOk 3
      ⟨711, 715, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_38 :
    pcp002_odBoxOk 3
      ⟨715, 719, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_39 :
    pcp002_odBoxOk 3
      ⟨719, 723, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_40 :
    pcp002_odBoxOk 3
      ⟨723, 727, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_41 :
    pcp002_odBoxOk 3
      ⟨727, 731, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_42 :
    pcp002_odBoxOk 3
      ⟨731, 735, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_43 :
    pcp002_odBoxOk 3
      ⟨735, 739, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_44 :
    pcp002_odBoxOk 3
      ⟨739, 743, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_45 :
    pcp002_odBoxOk 3
      ⟨743, 747, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_46 :
    pcp002_odBoxOk 3
      ⟨747, 751, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_47 :
    pcp002_odBoxOk 3
      ⟨751, 755, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_48 :
    pcp002_odBoxOk 3
      ⟨755, 759, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_49 :
    pcp002_odBoxOk 3
      ⟨759, 763, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_50 :
    pcp002_odBoxOk 3
      ⟨763, 767, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_51 :
    pcp002_odBoxOk 3
      ⟨767, 771, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_52 :
    pcp002_odBoxOk 3
      ⟨771, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_53 :
    pcp002_odBoxOk 3
      ⟨775, 779, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_54 :
    pcp002_odBoxOk 3
      ⟨779, 783, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_55 :
    pcp002_odBoxOk 3
      ⟨783, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_56 :
    pcp002_odBoxOk 3
      ⟨787, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_57 :
    pcp002_odBoxOk 3
      ⟨791, 795, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_58 :
    pcp002_odBoxOk 3
      ⟨795, 799, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_59 :
    pcp002_odBoxOk 3
      ⟨799, 803, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_60 :
    pcp002_odBoxOk 3
      ⟨803, 807, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_61 :
    pcp002_odBoxOk 3
      ⟨807, 811, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_62 :
    pcp002_odBoxOk 3
      ⟨811, 815, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_63 :
    pcp002_odBoxOk 3
      ⟨815, 819, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_64 :
    pcp002_odBoxOk 3
      ⟨819, 823, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_65 :
    pcp002_odBoxOk 3
      ⟨823, 827, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_66 :
    pcp002_odBoxOk 3
      ⟨827, 831, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_67 :
    pcp002_odBoxOk 3
      ⟨831, 835, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_68 :
    pcp002_odBoxOk 3
      ⟨835, 839, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_69 :
    pcp002_odBoxOk 3
      ⟨839, 843, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_70 :
    pcp002_odBoxOk 3
      ⟨843, 847, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_71 :
    pcp002_odBoxOk 3
      ⟨847, 851, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_72 :
    pcp002_odBoxOk 3
      ⟨851, 855, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_73 :
    pcp002_odBoxOk 3
      ⟨855, 859, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_74 :
    pcp002_odBoxOk 3
      ⟨859, 863, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_75 :
    pcp002_odBoxOk 3
      ⟨863, 867, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_76 :
    pcp002_odBoxOk 3
      ⟨867, 871, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_77 :
    pcp002_odBoxOk 3
      ⟨871, 875, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_78 :
    pcp002_odBoxOk 3
      ⟨875, 879, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_79 :
    pcp002_odBoxOk 3
      ⟨879, 883, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_80 :
    pcp002_odBoxOk 3
      ⟨883, 887, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_81 :
    pcp002_odBoxOk 3
      ⟨887, 891, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_82 :
    pcp002_odBoxOk 3
      ⟨891, 895, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_83 :
    pcp002_odBoxOk 3
      ⟨895, 899, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_84 :
    pcp002_odBoxOk 3
      ⟨899, 903, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_85 :
    pcp002_odBoxOk 3
      ⟨903, 907, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_86 :
    pcp002_odBoxOk 3
      ⟨907, 911, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_87 :
    pcp002_odBoxOk 3
      ⟨911, 915, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_88 :
    pcp002_odBoxOk 3
      ⟨915, 919, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_89 :
    pcp002_odBoxOk 3
      ⟨919, 923, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_90 :
    pcp002_odBoxOk 3
      ⟨923, 927, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_91 :
    pcp002_odBoxOk 3
      ⟨927, 931, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_92 :
    pcp002_odBoxOk 3
      ⟨931, 935, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_93 :
    pcp002_odBoxOk 3
      ⟨935, 939, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_94 :
    pcp002_odBoxOk 3
      ⟨939, 943, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_95 :
    pcp002_odBoxOk 3
      ⟨943, 947, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_96 :
    pcp002_odBoxOk 3
      ⟨947, 951, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_97 :
    pcp002_odBoxOk 3
      ⟨951, 955, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_98 :
    pcp002_odBoxOk 3
      ⟨955, 959, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_99 :
    pcp002_odBoxOk 3
      ⟨959, 963, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_100 :
    pcp002_odBoxOk 3
      ⟨963, 967, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_101 :
    pcp002_odBoxOk 3
      ⟨967, 971, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_102 :
    pcp002_odBoxOk 3
      ⟨971, 975, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_103 :
    pcp002_odBoxOk 3
      ⟨975, 979, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_104 :
    pcp002_odBoxOk 3
      ⟨979, 983, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_105 :
    pcp002_odBoxOk 3
      ⟨983, 987, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_106 :
    pcp002_odBoxOk 3
      ⟨987, 991, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_107 :
    pcp002_odBoxOk 3
      ⟨991, 995, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_108 :
    pcp002_odBoxOk 3
      ⟨995, 999, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_109 :
    pcp002_odBoxOk 3
      ⟨999, 1003, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_110 :
    pcp002_odBoxOk 3
      ⟨1003, 1007, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_111 :
    pcp002_odBoxOk 3
      ⟨1007, 1011, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_112 :
    pcp002_odBoxOk 3
      ⟨1011, 1015, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_113 :
    pcp002_odBoxOk 3
      ⟨1015, 1019, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_114 :
    pcp002_odBoxOk 3
      ⟨1019, 1023, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_115 :
    pcp002_odBoxOk 3
      ⟨1023, 1027, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_116 :
    pcp002_odBoxOk 3
      ⟨1027, 1031, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_117 :
    pcp002_odBoxOk 3
      ⟨1031, 1035, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_118 :
    pcp002_odBoxOk 3
      ⟨1035, 1039, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_119 :
    pcp002_odBoxOk 3
      ⟨1039, 1043, 128, 40, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_120 :
    pcp002_odBoxOk 3
      ⟨1043, 1047, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_121 :
    pcp002_odBoxOk 3
      ⟨1047, 1051, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_122 :
    pcp002_odBoxOk 3
      ⟨1051, 1055, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_123 :
    pcp002_odBoxOk 3
      ⟨1055, 1059, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_124 :
    pcp002_odBoxOk 3
      ⟨1059, 1063, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_125 :
    pcp002_odBoxOk 3
      ⟨1063, 1067, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_126 :
    pcp002_odBoxOk 3
      ⟨1067, 1071, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_127 :
    pcp002_odBoxOk 3
      ⟨1071, 1075, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_128 :
    pcp002_odBoxOk 3
      ⟨1075, 1079, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_129 :
    pcp002_odBoxOk 3
      ⟨1079, 1083, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_130 :
    pcp002_odBoxOk 3
      ⟨1083, 1087, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_131 :
    pcp002_odBoxOk 3
      ⟨1087, 1091, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_132 :
    pcp002_odBoxOk 3
      ⟨1091, 1095, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_133 :
    pcp002_odBoxOk 3
      ⟨1095, 1099, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_134 :
    pcp002_odBoxOk 3
      ⟨1099, 1103, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_135 :
    pcp002_odBoxOk 3
      ⟨1103, 1107, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_136 :
    pcp002_odBoxOk 3
      ⟨1107, 1111, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_137 :
    pcp002_odBoxOk 3
      ⟨1111, 1115, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_138 :
    pcp002_odBoxOk 3
      ⟨1115, 1119, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_139 :
    pcp002_odBoxOk 3
      ⟨1119, 1123, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_140 :
    pcp002_odBoxOk 3
      ⟨1123, 1127, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_141 :
    pcp002_odBoxOk 3
      ⟨1127, 1131, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_142 :
    pcp002_odBoxOk 3
      ⟨1131, 1135, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_143 :
    pcp002_odBoxOk 3
      ⟨1135, 1139, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_144 :
    pcp002_odBoxOk 3
      ⟨1139, 1143, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_145 :
    pcp002_odBoxOk 3
      ⟨1143, 1147, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_146 :
    pcp002_odBoxOk 3
      ⟨1147, 1151, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_147 :
    pcp002_odBoxOk 3
      ⟨1151, 1155, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_148 :
    pcp002_odBoxOk 3
      ⟨1155, 1159, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_149 :
    pcp002_odBoxOk 3
      ⟨1159, 1163, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_150 :
    pcp002_odBoxOk 3
      ⟨1163, 1167, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_151 :
    pcp002_odBoxOk 3
      ⟨1167, 1175, 128, 39, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_152 :
    pcp002_odBoxOk 3
      ⟨1175, 1183, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_153 :
    pcp002_odBoxOk 3
      ⟨1183, 1191, 128, 39, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_154 :
    pcp002_odBoxOk 3
      ⟨1191, 1199, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_155 :
    pcp002_odBoxOk 3
      ⟨1199, 1207, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_156 :
    pcp002_odBoxOk 3
      ⟨1207, 1215, 128, 39, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_157 :
    pcp002_odBoxOk 3
      ⟨1215, 1223, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_158 :
    pcp002_odBoxOk 3
      ⟨1223, 1231, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_159 :
    pcp002_odBoxOk 3
      ⟨1231, 1239, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_160 :
    pcp002_odBoxOk 3
      ⟨1239, 1247, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_161 :
    pcp002_odBoxOk 3
      ⟨1247, 1255, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_162 :
    pcp002_odBoxOk 3
      ⟨1255, 1263, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_163 :
    pcp002_odBoxOk 3
      ⟨1263, 1271, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_164 :
    pcp002_odBoxOk 3
      ⟨1271, 1279, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_165 :
    pcp002_odBoxOk 3
      ⟨1279, 1287, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_166 :
    pcp002_odBoxOk 3
      ⟨1287, 1295, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_167 :
    pcp002_odBoxOk 3
      ⟨1295, 1303, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_168 :
    pcp002_odBoxOk 3
      ⟨1303, 1311, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_169 :
    pcp002_odBoxOk 3
      ⟨1311, 1319, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_170 :
    pcp002_odBoxOk 3
      ⟨1319, 1335, 128, 38, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_171 :
    pcp002_odBoxOk 3
      ⟨1335, 1351, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_172 :
    pcp002_odBoxOk 3
      ⟨1351, 1367, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_173 :
    pcp002_odBoxOk 3
      ⟨1367, 1383, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_174 :
    pcp002_odBoxOk 3
      ⟨1383, 1399, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_175 :
    pcp002_odBoxOk 3
      ⟨1399, 1415, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_176 :
    pcp002_odBoxOk 3
      ⟨1415, 1431, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_177 :
    pcp002_odBoxOk 3
      ⟨1431, 1447, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_178 :
    pcp002_odBoxOk 3
      ⟨1447, 1463, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_179 :
    pcp002_odBoxOk 3
      ⟨1463, 1479, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_180 :
    pcp002_odBoxOk 3
      ⟨1479, 1495, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_181 :
    pcp002_odBoxOk 3
      ⟨1495, 1511, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_182 :
    pcp002_odBoxOk 3
      ⟨1511, 1527, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_183 :
    pcp002_odBoxOk 3
      ⟨1527, 1543, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_184 :
    pcp002_odBoxOk 3
      ⟨1543, 1559, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_185 :
    pcp002_odBoxOk 3
      ⟨1559, 1575, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_186 :
    pcp002_odBoxOk 3
      ⟨1575, 1607, 128, 36, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_187 :
    pcp002_odBoxOk 3
      ⟨1607, 1639, 128, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_188 :
    pcp002_odBoxOk 3
      ⟨1639, 1671, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_189 :
    pcp002_odBoxOk 3
      ⟨1671, 1703, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_190 :
    pcp002_odBoxOk 3
      ⟨1703, 1735, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_191 :
    pcp002_odBoxOk 3
      ⟨1735, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_192 :
    pcp002_odBoxOk 3
      ⟨1767, 1799, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_193 :
    pcp002_odBoxOk 3
      ⟨1799, 1831, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_194 :
    pcp002_odBoxOk 3
      ⟨1831, 1863, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_195 :
    pcp002_odBoxOk 3
      ⟨1863, 1895, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_196 :
    pcp002_odBoxOk 3
      ⟨1895, 1927, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_197 :
    pcp002_odBoxOk 3
      ⟨1927, 1959, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_198 :
    pcp002_odBoxOk 3
      ⟨1959, 1991, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_199 :
    pcp002_odBoxOk 3
      ⟨1991, 2023, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_200 :
    pcp002_odBoxOk 3
      ⟨2023, 2087, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_201 :
    pcp002_odBoxOk 3
      ⟨2087, 2151, 128, 32, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_202 :
    pcp002_odBoxOk 3
      ⟨2151, 2215, 128, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_203 :
    pcp002_odBoxOk 3
      ⟨2215, 2279, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_204 :
    pcp002_odBoxOk 3
      ⟨2279, 2343, 128, 31, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_205 :
    pcp002_odBoxOk 3
      ⟨2343, 2407, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_206 :
    pcp002_odBoxOk 3
      ⟨2407, 2471, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_207 :
    pcp002_odBoxOk 3
      ⟨2471, 2535, 128, 29, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_208 :
    pcp002_odBoxOk 3
      ⟨2535, 2599, 128, 29, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_209 :
    pcp002_odBoxOk 3
      ⟨2599, 2663, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_210 :
    pcp002_odBoxOk 3
      ⟨2663, 2727, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_211 :
    pcp002_odBoxOk 3
      ⟨2727, 2791, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_212 :
    pcp002_odBoxOk 3
      ⟨2791, 2855, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_213 :
    pcp002_odBoxOk 3
      ⟨2855, 2919, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_214 :
    pcp002_odBoxOk 3
      ⟨2919, 3047, 128, 26, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_215 :
    pcp002_odBoxOk 3
      ⟨3047, 3175, 128, 25, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_216 :
    pcp002_odBoxOk 3
      ⟨3175, 3303, 128, 24, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_217 :
    pcp002_odBoxOk 3
      ⟨3303, 3431, 128, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_218 :
    pcp002_odBoxOk 3
      ⟨3431, 3559, 128, 22, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_219 :
    pcp002_odBoxOk 3
      ⟨3559, 3687, 128, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_220 :
    pcp002_odBoxOk 3
      ⟨3687, 3815, 128, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_221 :
    pcp002_odBoxOk 3
      ⟨3815, 3943, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_222 :
    pcp002_odBoxOk 3
      ⟨3943, 4071, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_223 :
    pcp002_odBoxOk 3
      ⟨4071, 4199, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_224 :
    pcp002_odBoxOk 3
      ⟨4199, 4327, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_225 :
    pcp002_odBoxOk 3
      ⟨4327, 4455, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_226 :
    pcp002_odBoxOk 3
      ⟨4455, 4583, 128, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_227 :
    pcp002_odBoxOk 3
      ⟨4583, 4839, 128, 13, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_228 :
    pcp002_odBoxOk 3
      ⟨4839, 5095, 128, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_229 :
    pcp002_odBoxOk 3
      ⟨5095, 5351, 128, 9, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_230 :
    pcp002_odBoxOk 3
      ⟨5351, 5607, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_231 :
    pcp002_odBoxOk 3
      ⟨5607, 5863, 128, 5, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp002_od3_s1_232 :
    pcp002_odBoxOk 3
      ⟨5863, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp002_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1232, 1233, 256, 50, 17, 1, false⟩, ⟨1233, 1234, 256, 50, 16, 1, false⟩,
   ⟨617, 618, 128, 44, 17, 1, false⟩, ⟨618, 619, 128, 44, 16, 1, false⟩,
   ⟨619, 620, 128, 44, 15, 1, false⟩, ⟨620, 621, 128, 44, 14, 1, false⟩,
   ⟨621, 622, 128, 44, 14, 1, false⟩, ⟨622, 623, 128, 44, 14, 1, false⟩,
   ⟨623, 625, 128, 44, 16, 1, false⟩, ⟨625, 627, 128, 44, 15, 1, false⟩,
   ⟨627, 629, 128, 44, 14, 1, false⟩, ⟨629, 631, 128, 44, 14, 1, false⟩,
   ⟨631, 633, 128, 44, 14, 1, false⟩, ⟨633, 635, 128, 44, 13, 1, false⟩,
   ⟨635, 637, 128, 44, 13, 1, false⟩, ⟨637, 639, 128, 44, 13, 1, false⟩,
   ⟨639, 641, 128, 44, 13, 1, false⟩, ⟨641, 643, 128, 43, 13, 1, false⟩,
   ⟨643, 645, 128, 43, 13, 1, false⟩, ⟨645, 647, 128, 43, 12, 1, false⟩,
   ⟨647, 649, 128, 43, 12, 1, false⟩, ⟨649, 651, 128, 43, 12, 1, false⟩,
   ⟨651, 655, 128, 43, 14, 1, false⟩, ⟨655, 659, 128, 43, 14, 1, false⟩,
   ⟨659, 663, 128, 43, 13, 1, false⟩, ⟨663, 667, 128, 43, 13, 1, false⟩,
   ⟨667, 671, 128, 43, 13, 1, false⟩, ⟨671, 675, 128, 43, 13, 1, false⟩,
   ⟨675, 679, 128, 43, 12, 1, false⟩, ⟨679, 683, 128, 43, 12, 1, false⟩,
   ⟨683, 687, 128, 43, 12, 1, false⟩, ⟨687, 691, 128, 43, 12, 1, false⟩,
   ⟨691, 695, 128, 43, 12, 1, false⟩, ⟨695, 699, 128, 43, 12, 1, false⟩,
   ⟨699, 703, 128, 43, 12, 1, false⟩, ⟨703, 707, 128, 43, 12, 1, false⟩,
   ⟨707, 711, 128, 43, 12, 1, false⟩, ⟨711, 715, 128, 43, 12, 1, false⟩,
   ⟨715, 719, 128, 43, 12, 1, false⟩, ⟨719, 723, 128, 43, 12, 1, false⟩,
   ⟨723, 727, 128, 43, 12, 1, false⟩, ⟨727, 731, 128, 43, 12, 1, false⟩,
   ⟨731, 735, 128, 43, 12, 1, false⟩, ⟨735, 739, 128, 43, 12, 1, false⟩,
   ⟨739, 743, 128, 43, 12, 1, false⟩, ⟨743, 747, 128, 43, 12, 1, false⟩,
   ⟨747, 751, 128, 43, 12, 1, false⟩, ⟨751, 755, 128, 43, 12, 1, false⟩,
   ⟨755, 759, 128, 43, 12, 1, false⟩, ⟨759, 763, 128, 43, 12, 1, false⟩,
   ⟨763, 767, 128, 43, 12, 1, false⟩, ⟨767, 771, 128, 43, 12, 1, false⟩,
   ⟨771, 775, 128, 42, 12, 1, false⟩, ⟨775, 779, 128, 42, 12, 1, false⟩,
   ⟨779, 783, 128, 42, 12, 1, false⟩, ⟨783, 787, 128, 42, 12, 1, false⟩,
   ⟨787, 791, 128, 42, 12, 1, false⟩, ⟨791, 795, 128, 42, 12, 1, false⟩,
   ⟨795, 799, 128, 42, 12, 1, false⟩, ⟨799, 803, 128, 42, 12, 1, false⟩]
def pcp002_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨803, 807, 128, 42, 12, 1, false⟩, ⟨807, 811, 128, 42, 12, 1, false⟩,
   ⟨811, 815, 128, 42, 12, 1, false⟩, ⟨815, 819, 128, 42, 12, 1, false⟩,
   ⟨819, 823, 128, 42, 12, 1, false⟩, ⟨823, 827, 128, 42, 12, 1, false⟩,
   ⟨827, 831, 128, 42, 12, 1, false⟩, ⟨831, 835, 128, 42, 12, 1, false⟩,
   ⟨835, 839, 128, 42, 12, 1, false⟩, ⟨839, 843, 128, 42, 12, 1, false⟩,
   ⟨843, 847, 128, 42, 12, 1, false⟩, ⟨847, 851, 128, 42, 12, 1, false⟩,
   ⟨851, 855, 128, 42, 12, 1, false⟩, ⟨855, 859, 128, 42, 12, 1, false⟩,
   ⟨859, 863, 128, 42, 12, 1, false⟩, ⟨863, 867, 128, 42, 12, 1, false⟩,
   ⟨867, 871, 128, 42, 12, 1, false⟩, ⟨871, 875, 128, 42, 12, 1, false⟩,
   ⟨875, 879, 128, 42, 12, 1, false⟩, ⟨879, 883, 128, 42, 12, 1, false⟩,
   ⟨883, 887, 128, 42, 12, 1, false⟩, ⟨887, 891, 128, 42, 12, 1, false⟩,
   ⟨891, 895, 128, 42, 12, 1, false⟩, ⟨895, 899, 128, 42, 12, 1, false⟩,
   ⟨899, 903, 128, 41, 12, 1, false⟩, ⟨903, 907, 128, 41, 12, 1, false⟩,
   ⟨907, 911, 128, 41, 12, 1, false⟩, ⟨911, 915, 128, 41, 12, 1, false⟩,
   ⟨915, 919, 128, 41, 12, 1, false⟩, ⟨919, 923, 128, 41, 12, 1, false⟩,
   ⟨923, 927, 128, 41, 12, 1, false⟩, ⟨927, 931, 128, 41, 12, 1, false⟩,
   ⟨931, 935, 128, 41, 12, 1, false⟩, ⟨935, 939, 128, 41, 12, 1, false⟩,
   ⟨939, 943, 128, 41, 12, 1, false⟩, ⟨943, 947, 128, 41, 12, 1, false⟩,
   ⟨947, 951, 128, 41, 12, 1, false⟩, ⟨951, 955, 128, 41, 12, 1, false⟩,
   ⟨955, 959, 128, 41, 12, 1, false⟩, ⟨959, 963, 128, 41, 12, 1, false⟩,
   ⟨963, 967, 128, 41, 12, 1, false⟩, ⟨967, 971, 128, 41, 12, 1, false⟩,
   ⟨971, 975, 128, 41, 12, 1, false⟩, ⟨975, 979, 128, 41, 12, 1, false⟩,
   ⟨979, 983, 128, 41, 12, 1, false⟩, ⟨983, 987, 128, 41, 12, 1, false⟩,
   ⟨987, 991, 128, 41, 12, 1, false⟩, ⟨991, 995, 128, 41, 12, 1, false⟩,
   ⟨995, 999, 128, 41, 12, 1, false⟩, ⟨999, 1003, 128, 41, 12, 1, false⟩,
   ⟨1003, 1007, 128, 41, 12, 1, false⟩, ⟨1007, 1011, 128, 41, 12, 1, false⟩,
   ⟨1011, 1015, 128, 41, 12, 1, false⟩, ⟨1015, 1019, 128, 41, 12, 1, false⟩,
   ⟨1019, 1023, 128, 41, 12, 1, false⟩, ⟨1023, 1027, 128, 41, 12, 1, false⟩,
   ⟨1027, 1031, 128, 40, 12, 1, false⟩, ⟨1031, 1035, 128, 40, 12, 1, false⟩,
   ⟨1035, 1039, 128, 40, 12, 1, false⟩, ⟨1039, 1043, 128, 40, 12, 1, false⟩]
def pcp002_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨1043, 1047, 128, 40, 11, 1, false⟩, ⟨1047, 1051, 128, 40, 11, 1, false⟩,
   ⟨1051, 1055, 128, 40, 11, 1, false⟩, ⟨1055, 1059, 128, 40, 11, 1, false⟩,
   ⟨1059, 1063, 128, 40, 11, 1, false⟩, ⟨1063, 1067, 128, 40, 11, 1, false⟩,
   ⟨1067, 1071, 128, 40, 11, 1, false⟩, ⟨1071, 1075, 128, 40, 11, 1, false⟩,
   ⟨1075, 1079, 128, 40, 11, 1, false⟩, ⟨1079, 1083, 128, 40, 11, 1, false⟩,
   ⟨1083, 1087, 128, 40, 11, 1, false⟩, ⟨1087, 1091, 128, 40, 11, 1, false⟩,
   ⟨1091, 1095, 128, 40, 11, 1, false⟩, ⟨1095, 1099, 128, 40, 11, 1, false⟩,
   ⟨1099, 1103, 128, 40, 11, 1, false⟩, ⟨1103, 1107, 128, 40, 10, 1, false⟩,
   ⟨1107, 1111, 128, 40, 10, 1, false⟩, ⟨1111, 1115, 128, 40, 10, 1, false⟩,
   ⟨1115, 1119, 128, 40, 10, 1, false⟩, ⟨1119, 1123, 128, 40, 10, 1, false⟩,
   ⟨1123, 1127, 128, 40, 10, 1, false⟩, ⟨1127, 1131, 128, 40, 10, 1, false⟩,
   ⟨1131, 1135, 128, 40, 10, 1, false⟩, ⟨1135, 1139, 128, 40, 10, 1, false⟩,
   ⟨1139, 1143, 128, 40, 10, 1, false⟩, ⟨1143, 1147, 128, 40, 10, 1, false⟩,
   ⟨1147, 1151, 128, 40, 10, 1, false⟩, ⟨1151, 1155, 128, 40, 10, 1, false⟩,
   ⟨1155, 1159, 128, 39, 9, 1, false⟩, ⟨1159, 1163, 128, 39, 9, 1, false⟩,
   ⟨1163, 1167, 128, 39, 9, 1, false⟩, ⟨1167, 1175, 128, 39, 12, 1, false⟩,
   ⟨1175, 1183, 128, 39, 11, 1, false⟩, ⟨1183, 1191, 128, 39, 11, 1, false⟩,
   ⟨1191, 1199, 128, 39, 10, 1, false⟩, ⟨1199, 1207, 128, 39, 10, 1, false⟩,
   ⟨1207, 1215, 128, 39, 10, 1, false⟩, ⟨1215, 1223, 128, 39, 9, 1, false⟩,
   ⟨1223, 1231, 128, 39, 9, 1, false⟩, ⟨1231, 1239, 128, 39, 9, 1, false⟩,
   ⟨1239, 1247, 128, 39, 9, 1, false⟩, ⟨1247, 1255, 128, 39, 9, 1, false⟩,
   ⟨1255, 1263, 128, 39, 9, 1, false⟩, ⟨1263, 1271, 128, 39, 8, 1, false⟩,
   ⟨1271, 1279, 128, 39, 8, 1, false⟩, ⟨1279, 1287, 128, 39, 8, 1, false⟩,
   ⟨1287, 1295, 128, 38, 8, 1, false⟩, ⟨1295, 1303, 128, 38, 8, 1, false⟩,
   ⟨1303, 1311, 128, 38, 8, 1, false⟩, ⟨1311, 1319, 128, 38, 8, 1, false⟩,
   ⟨1319, 1335, 128, 38, 11, 1, false⟩, ⟨1335, 1351, 128, 38, 9, 1, false⟩,
   ⟨1351, 1367, 128, 38, 9, 1, false⟩, ⟨1367, 1383, 128, 38, 8, 1, false⟩,
   ⟨1383, 1399, 128, 38, 8, 1, false⟩, ⟨1399, 1415, 128, 38, 8, 1, false⟩,
   ⟨1415, 1431, 128, 37, 7, 1, false⟩, ⟨1431, 1447, 128, 37, 7, 1, false⟩,
   ⟨1447, 1463, 128, 37, 7, 1, false⟩, ⟨1463, 1479, 128, 37, 7, 1, false⟩]
def pcp002_od3_s1_boxes_c3 : List OddFastBox :=
  [⟨1479, 1495, 128, 37, 7, 1, false⟩, ⟨1495, 1511, 128, 37, 7, 1, false⟩,
   ⟨1511, 1527, 128, 37, 7, 1, false⟩, ⟨1527, 1543, 128, 37, 6, 1, false⟩,
   ⟨1543, 1559, 128, 36, 6, 1, false⟩, ⟨1559, 1575, 128, 36, 6, 1, false⟩,
   ⟨1575, 1607, 128, 36, 9, 1, false⟩, ⟨1607, 1639, 128, 36, 8, 1, false⟩,
   ⟨1639, 1671, 128, 36, 7, 1, false⟩, ⟨1671, 1703, 128, 35, 7, 1, false⟩,
   ⟨1703, 1735, 128, 35, 7, 1, false⟩, ⟨1735, 1767, 128, 35, 6, 1, false⟩,
   ⟨1767, 1799, 128, 35, 6, 1, false⟩, ⟨1799, 1831, 128, 34, 6, 1, false⟩,
   ⟨1831, 1863, 128, 34, 6, 1, false⟩, ⟨1863, 1895, 128, 34, 5, 1, false⟩,
   ⟨1895, 1927, 128, 34, 5, 1, false⟩, ⟨1927, 1959, 128, 33, 5, 1, false⟩,
   ⟨1959, 1991, 128, 33, 5, 1, false⟩, ⟨1991, 2023, 128, 33, 5, 1, false⟩,
   ⟨2023, 2087, 128, 33, 8, 1, false⟩, ⟨2087, 2151, 128, 32, 7, 1, false⟩,
   ⟨2151, 2215, 128, 32, 6, 1, false⟩, ⟨2215, 2279, 128, 31, 6, 1, false⟩,
   ⟨2279, 2343, 128, 31, 6, 1, false⟩, ⟨2343, 2407, 128, 30, 5, 1, false⟩,
   ⟨2407, 2471, 128, 30, 5, 1, false⟩, ⟨2471, 2535, 128, 29, 5, 1, false⟩,
   ⟨2535, 2599, 128, 29, 6, 0, false⟩, ⟨2599, 2663, 128, 28, 6, 0, false⟩,
   ⟨2663, 2727, 128, 28, 5, 0, false⟩, ⟨2727, 2791, 128, 27, 5, 0, false⟩,
   ⟨2791, 2855, 128, 27, 5, 0, false⟩, ⟨2855, 2919, 128, 26, 5, 0, false⟩,
   ⟨2919, 3047, 128, 26, 7, 1, false⟩, ⟨3047, 3175, 128, 25, 6, 1, false⟩,
   ⟨3175, 3303, 128, 24, 6, 0, false⟩, ⟨3303, 3431, 128, 23, 6, 0, false⟩,
   ⟨3431, 3559, 128, 22, 6, 0, false⟩, ⟨3559, 3687, 128, 21, 5, 0, false⟩,
   ⟨3687, 3815, 128, 20, 5, 0, false⟩, ⟨3815, 3943, 128, 19, 5, 0, false⟩,
   ⟨3943, 4071, 128, 18, 5, 0, false⟩, ⟨4071, 4199, 128, 17, 5, 0, false⟩,
   ⟨4199, 4327, 128, 16, 5, 0, false⟩, ⟨4327, 4455, 128, 15, 5, 0, false⟩,
   ⟨4455, 4583, 128, 14, 4, 0, false⟩, ⟨4583, 4839, 128, 13, 8, 1, false⟩,
   ⟨4839, 5095, 128, 11, 6, 0, false⟩, ⟨5095, 5351, 128, 9, 6, 0, false⟩,
   ⟨5351, 5607, 128, 7, 5, 0, false⟩, ⟨5607, 5863, 128, 5, 5, 0, false⟩,
   ⟨5863, 6144, 128, 3, 3, 0, false⟩]
def pcp002_od3_s1_boxes : List OddFastBox :=
  pcp002_od3_s1_boxes_c0 ++ pcp002_od3_s1_boxes_c1 ++ pcp002_od3_s1_boxes_c2 ++
  pcp002_od3_s1_boxes_c3
private theorem pcp002_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      803 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1232 256 (pcp002_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_59 <|
  hr
private theorem pcp002_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1043 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      803 128 (pcp002_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_119 <|
  hr
private theorem pcp002_od3_s1_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1479 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1043 128 (pcp002_od3_s1_boxes_c2 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_125 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_126 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_127 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_128 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_129 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_130 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_131 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_132 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_133 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_134 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_135 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_136 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_137 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_138 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_139 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_140 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_141 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_142 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_143 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_144 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_145 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_146 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_147 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_148 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_149 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_150 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_151 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_152 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_153 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_154 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_155 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_156 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_157 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_158 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_159 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_160 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_161 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_162 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_163 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_164 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_165 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_166 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_167 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_168 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_169 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_170 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_171 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_172 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_173 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_174 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_175 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_176 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_177 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_178 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_179 <|
  hr
private theorem pcp002_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1479 128 pcp002_od3_s1_boxes_c3 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_180 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_181 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_182 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_183 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_184 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_185 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_186 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_187 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_188 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_189 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_190 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_191 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_192 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_193 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_194 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_195 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_196 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_197 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_198 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_199 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_200 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_201 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_202 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_203 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_204 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_205 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_206 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_207 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_208 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_209 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_210 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_211 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_212 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_213 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_214 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_215 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_216 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_217 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_218 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_219 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_220 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_221 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_222 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_223 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_224 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_225 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_226 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_227 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_228 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_229 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_230 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_231 <|
  checkOddSegFast_cons (by decide) (by decide) pcp002_od3_s1_232 <|
  checkOddSegFast_nil (by decide)
theorem pcp002_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp002_pPos pcp002_pNeg pcp002_pPosCol pcp002_pNegCol
      515 517 1394 1396 1000 3 48 1 6144 128
      1232 256 pcp002_od3_s1_boxes = true :=
  pcp002_od3_s1_ok_s0 <|
  pcp002_od3_s1_ok_s1 <|
  pcp002_od3_s1_ok_s2 <|
  pcp002_od3_s1_ok_last

theorem pcp002_od3_s1 :
    OnRect 515 517 1394 1396 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp002_alpha 48 1 3
        1232 256 6144 128) :=
  pcp002_oddSeg 3 1232 256 (by decide) 6144 128 (by decide)
    pcp002_od3_s1_boxes rfl pcp002_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
