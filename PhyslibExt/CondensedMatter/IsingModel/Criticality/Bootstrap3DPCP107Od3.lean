/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP107Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[6/5,1209/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp107_od3_s0_0 :
    pcp107_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_1 :
    pcp107_odBoxOk 3
      ⟨129, 131, 32, 44, 14, 5, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_2 :
    pcp107_odBoxOk 3
      ⟨131, 133, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_3 :
    pcp107_odBoxOk 3
      ⟨133, 135, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_4 :
    pcp107_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_5 :
    pcp107_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_6 :
    pcp107_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_7 :
    pcp107_odBoxOk 3
      ⟨138, 139, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_8 :
    pcp107_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_9 :
    pcp107_odBoxOk 3
      ⟨140, 141, 32, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_10 :
    pcp107_odBoxOk 3
      ⟨141, 142, 32, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_11 :
    pcp107_odBoxOk 3
      ⟨284, 285, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_12 :
    pcp107_odBoxOk 3
      ⟨285, 286, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_13 :
    pcp107_odBoxOk 3
      ⟨286, 287, 64, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp107_od3_s0_14 :
    pcp107_odBoxOk 3
      ⟨287, 288, 64, 44, 15, 5, true⟩ = true := by
  decide +kernel
def pcp107_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 1, true⟩, ⟨129, 131, 32, 44, 14, 5, true⟩,
   ⟨131, 133, 32, 44, 14, 4, true⟩, ⟨133, 135, 32, 44, 14, 4, true⟩,
   ⟨135, 136, 32, 44, 12, 1, true⟩, ⟨136, 137, 32, 44, 12, 1, true⟩,
   ⟨137, 138, 32, 44, 12, 1, true⟩, ⟨138, 139, 32, 44, 13, 1, true⟩,
   ⟨139, 140, 32, 44, 14, 1, true⟩, ⟨140, 141, 32, 44, 16, 1, true⟩,
   ⟨141, 142, 32, 44, 16, 4, true⟩, ⟨284, 285, 64, 44, 16, 1, true⟩,
   ⟨285, 286, 64, 44, 14, 4, true⟩, ⟨286, 287, 64, 44, 14, 4, true⟩,
   ⟨287, 288, 64, 44, 15, 5, true⟩]
theorem pcp107_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 3 48 1 288 64 128 32 pcp107_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp107_od3_s0 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 3
        128 32 288 64) :=
  pcp107_oddSeg 3 128 32 (by decide) 288 64 (by decide)
    pcp107_od3_s0_boxes rfl pcp107_od3_s0_ok

theorem pcp107_od3_s1_0 :
    pcp107_odBoxOk 3
      ⟨588, 589, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_1 :
    pcp107_odBoxOk 3
      ⟨589, 591, 128, 44, 16, 2, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_2 :
    pcp107_odBoxOk 3
      ⟨591, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_3 :
    pcp107_odBoxOk 3
      ⟨593, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_4 :
    pcp107_odBoxOk 3
      ⟨595, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_5 :
    pcp107_odBoxOk 3
      ⟨597, 599, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_6 :
    pcp107_odBoxOk 3
      ⟨599, 603, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_7 :
    pcp107_odBoxOk 3
      ⟨603, 607, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_8 :
    pcp107_odBoxOk 3
      ⟨607, 611, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_9 :
    pcp107_odBoxOk 3
      ⟨611, 615, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_10 :
    pcp107_odBoxOk 3
      ⟨615, 619, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_11 :
    pcp107_odBoxOk 3
      ⟨619, 623, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_12 :
    pcp107_odBoxOk 3
      ⟨623, 631, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_13 :
    pcp107_odBoxOk 3
      ⟨631, 639, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_14 :
    pcp107_odBoxOk 3
      ⟨639, 647, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_15 :
    pcp107_odBoxOk 3
      ⟨647, 655, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_16 :
    pcp107_odBoxOk 3
      ⟨655, 663, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_17 :
    pcp107_odBoxOk 3
      ⟨663, 671, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_18 :
    pcp107_odBoxOk 3
      ⟨671, 679, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_19 :
    pcp107_odBoxOk 3
      ⟨679, 687, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_20 :
    pcp107_odBoxOk 3
      ⟨687, 695, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_21 :
    pcp107_odBoxOk 3
      ⟨695, 711, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_22 :
    pcp107_odBoxOk 3
      ⟨711, 727, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_23 :
    pcp107_odBoxOk 3
      ⟨727, 743, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_24 :
    pcp107_odBoxOk 3
      ⟨743, 759, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_25 :
    pcp107_odBoxOk 3
      ⟨759, 775, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_26 :
    pcp107_odBoxOk 3
      ⟨775, 791, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_27 :
    pcp107_odBoxOk 3
      ⟨791, 807, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_28 :
    pcp107_odBoxOk 3
      ⟨807, 823, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_29 :
    pcp107_odBoxOk 3
      ⟨823, 839, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_30 :
    pcp107_odBoxOk 3
      ⟨839, 855, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_31 :
    pcp107_odBoxOk 3
      ⟨855, 871, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_32 :
    pcp107_odBoxOk 3
      ⟨871, 887, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_33 :
    pcp107_odBoxOk 3
      ⟨887, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_34 :
    pcp107_odBoxOk 3
      ⟨903, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_35 :
    pcp107_odBoxOk 3
      ⟨919, 935, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_36 :
    pcp107_odBoxOk 3
      ⟨935, 951, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_37 :
    pcp107_odBoxOk 3
      ⟨951, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_38 :
    pcp107_odBoxOk 3
      ⟨967, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_39 :
    pcp107_odBoxOk 3
      ⟨983, 999, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_40 :
    pcp107_odBoxOk 3
      ⟨999, 1015, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_41 :
    pcp107_odBoxOk 3
      ⟨1015, 1031, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_42 :
    pcp107_odBoxOk 3
      ⟨1031, 1047, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_43 :
    pcp107_odBoxOk 3
      ⟨1047, 1063, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_44 :
    pcp107_odBoxOk 3
      ⟨1063, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_45 :
    pcp107_odBoxOk 3
      ⟨1079, 1095, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_46 :
    pcp107_odBoxOk 3
      ⟨1095, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_47 :
    pcp107_odBoxOk 3
      ⟨1111, 1127, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_48 :
    pcp107_odBoxOk 3
      ⟨1127, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_49 :
    pcp107_odBoxOk 3
      ⟨1143, 1159, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_50 :
    pcp107_odBoxOk 3
      ⟨1159, 1175, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_51 :
    pcp107_odBoxOk 3
      ⟨1175, 1191, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_52 :
    pcp107_odBoxOk 3
      ⟨1191, 1207, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_53 :
    pcp107_odBoxOk 3
      ⟨1207, 1223, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_54 :
    pcp107_odBoxOk 3
      ⟨1223, 1239, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_55 :
    pcp107_odBoxOk 3
      ⟨1239, 1255, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_56 :
    pcp107_odBoxOk 3
      ⟨1255, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_57 :
    pcp107_odBoxOk 3
      ⟨1271, 1287, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_58 :
    pcp107_odBoxOk 3
      ⟨1287, 1319, 128, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_59 :
    pcp107_odBoxOk 3
      ⟨1319, 1351, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_60 :
    pcp107_odBoxOk 3
      ⟨1351, 1383, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_61 :
    pcp107_odBoxOk 3
      ⟨1383, 1415, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_62 :
    pcp107_odBoxOk 3
      ⟨1415, 1447, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_63 :
    pcp107_odBoxOk 3
      ⟨1447, 1479, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_64 :
    pcp107_odBoxOk 3
      ⟨1479, 1511, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_65 :
    pcp107_odBoxOk 3
      ⟨1511, 1543, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_66 :
    pcp107_odBoxOk 3
      ⟨1543, 1575, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_67 :
    pcp107_odBoxOk 3
      ⟨1575, 1607, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_68 :
    pcp107_odBoxOk 3
      ⟨1607, 1639, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_69 :
    pcp107_odBoxOk 3
      ⟨1639, 1703, 128, 36, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_70 :
    pcp107_odBoxOk 3
      ⟨1703, 1767, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_71 :
    pcp107_odBoxOk 3
      ⟨1767, 1831, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_72 :
    pcp107_odBoxOk 3
      ⟨1831, 1895, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_73 :
    pcp107_odBoxOk 3
      ⟨1895, 1959, 128, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_74 :
    pcp107_odBoxOk 3
      ⟨1959, 2023, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_75 :
    pcp107_odBoxOk 3
      ⟨2023, 2087, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_76 :
    pcp107_odBoxOk 3
      ⟨2087, 2151, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_77 :
    pcp107_odBoxOk 3
      ⟨2151, 2215, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_78 :
    pcp107_odBoxOk 3
      ⟨2215, 2279, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_79 :
    pcp107_odBoxOk 3
      ⟨2279, 2343, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_80 :
    pcp107_odBoxOk 3
      ⟨2343, 2471, 128, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_81 :
    pcp107_odBoxOk 3
      ⟨2471, 2599, 128, 29, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_82 :
    pcp107_odBoxOk 3
      ⟨2599, 2727, 128, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_83 :
    pcp107_odBoxOk 3
      ⟨2727, 2855, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_84 :
    pcp107_odBoxOk 3
      ⟨2855, 2983, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_85 :
    pcp107_odBoxOk 3
      ⟨2983, 3111, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_86 :
    pcp107_odBoxOk 3
      ⟨3111, 3239, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_87 :
    pcp107_odBoxOk 3
      ⟨3239, 3367, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_88 :
    pcp107_odBoxOk 3
      ⟨3367, 3495, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_89 :
    pcp107_odBoxOk 3
      ⟨3495, 3623, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_90 :
    pcp107_odBoxOk 3
      ⟨3623, 3751, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_91 :
    pcp107_odBoxOk 3
      ⟨3751, 4007, 128, 19, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_92 :
    pcp107_odBoxOk 3
      ⟨4007, 4263, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_93 :
    pcp107_odBoxOk 3
      ⟨4263, 4519, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_94 :
    pcp107_odBoxOk 3
      ⟨4519, 4775, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_95 :
    pcp107_odBoxOk 3
      ⟨4775, 5031, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_96 :
    pcp107_odBoxOk 3
      ⟨5031, 5287, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_97 :
    pcp107_odBoxOk 3
      ⟨5287, 5543, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_98 :
    pcp107_odBoxOk 3
      ⟨5543, 5799, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp107_od3_s1_99 :
    pcp107_odBoxOk 3
      ⟨5799, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp107_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨588, 589, 128, 44, 16, 1, false⟩, ⟨589, 591, 128, 44, 16, 2, false⟩,
   ⟨591, 593, 128, 44, 14, 1, false⟩, ⟨593, 595, 128, 44, 13, 1, false⟩,
   ⟨595, 597, 128, 44, 13, 1, false⟩, ⟨597, 599, 128, 44, 12, 1, false⟩,
   ⟨599, 603, 128, 44, 14, 1, false⟩, ⟨603, 607, 128, 44, 12, 1, false⟩,
   ⟨607, 611, 128, 44, 12, 1, false⟩, ⟨611, 615, 128, 44, 11, 1, false⟩,
   ⟨615, 619, 128, 44, 11, 1, false⟩, ⟨619, 623, 128, 44, 11, 1, false⟩,
   ⟨623, 631, 128, 44, 13, 1, false⟩, ⟨631, 639, 128, 44, 11, 1, false⟩,
   ⟨639, 647, 128, 44, 10, 1, false⟩, ⟨647, 655, 128, 43, 10, 1, false⟩,
   ⟨655, 663, 128, 43, 10, 1, false⟩, ⟨663, 671, 128, 43, 9, 1, false⟩,
   ⟨671, 679, 128, 43, 9, 1, false⟩, ⟨679, 687, 128, 43, 9, 1, false⟩,
   ⟨687, 695, 128, 43, 9, 1, false⟩, ⟨695, 711, 128, 43, 11, 1, false⟩,
   ⟨711, 727, 128, 43, 10, 1, false⟩, ⟨727, 743, 128, 43, 9, 1, false⟩,
   ⟨743, 759, 128, 43, 9, 1, false⟩, ⟨759, 775, 128, 43, 9, 1, false⟩,
   ⟨775, 791, 128, 42, 8, 1, false⟩, ⟨791, 807, 128, 42, 8, 1, false⟩,
   ⟨807, 823, 128, 42, 8, 1, false⟩, ⟨823, 839, 128, 42, 8, 1, false⟩,
   ⟨839, 855, 128, 42, 8, 1, false⟩, ⟨855, 871, 128, 42, 8, 1, false⟩,
   ⟨871, 887, 128, 42, 8, 1, false⟩, ⟨887, 903, 128, 42, 8, 1, false⟩,
   ⟨903, 919, 128, 41, 8, 1, false⟩, ⟨919, 935, 128, 41, 8, 1, false⟩,
   ⟨935, 951, 128, 41, 7, 1, false⟩, ⟨951, 967, 128, 41, 7, 1, false⟩,
   ⟨967, 983, 128, 41, 7, 1, false⟩, ⟨983, 999, 128, 41, 7, 1, false⟩,
   ⟨999, 1015, 128, 41, 7, 1, false⟩, ⟨1015, 1031, 128, 41, 8, 1, false⟩,
   ⟨1031, 1047, 128, 40, 8, 1, false⟩, ⟨1047, 1063, 128, 40, 8, 1, false⟩,
   ⟨1063, 1079, 128, 40, 7, 1, false⟩, ⟨1079, 1095, 128, 40, 7, 1, false⟩,
   ⟨1095, 1111, 128, 40, 7, 1, false⟩, ⟨1111, 1127, 128, 40, 7, 1, false⟩,
   ⟨1127, 1143, 128, 40, 7, 1, false⟩, ⟨1143, 1159, 128, 40, 7, 1, false⟩,
   ⟨1159, 1175, 128, 39, 7, 1, false⟩, ⟨1175, 1191, 128, 39, 7, 1, false⟩,
   ⟨1191, 1207, 128, 39, 7, 1, false⟩, ⟨1207, 1223, 128, 39, 7, 1, false⟩,
   ⟨1223, 1239, 128, 39, 7, 1, false⟩, ⟨1239, 1255, 128, 39, 7, 1, false⟩,
   ⟨1255, 1271, 128, 39, 6, 1, false⟩, ⟨1271, 1287, 128, 39, 6, 1, false⟩,
   ⟨1287, 1319, 128, 38, 9, 1, false⟩, ⟨1319, 1351, 128, 38, 7, 1, false⟩]
def pcp107_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨1351, 1383, 128, 38, 7, 1, false⟩, ⟨1383, 1415, 128, 38, 7, 1, false⟩,
   ⟨1415, 1447, 128, 37, 6, 1, false⟩, ⟨1447, 1479, 128, 37, 6, 1, false⟩,
   ⟨1479, 1511, 128, 37, 5, 1, false⟩, ⟨1511, 1543, 128, 37, 5, 1, false⟩,
   ⟨1543, 1575, 128, 36, 5, 1, false⟩, ⟨1575, 1607, 128, 36, 5, 1, false⟩,
   ⟨1607, 1639, 128, 36, 5, 1, false⟩, ⟨1639, 1703, 128, 36, 7, 1, false⟩,
   ⟨1703, 1767, 128, 35, 6, 1, false⟩, ⟨1767, 1831, 128, 35, 6, 1, false⟩,
   ⟨1831, 1895, 128, 34, 5, 1, false⟩, ⟨1895, 1959, 128, 34, 5, 1, false⟩,
   ⟨1959, 2023, 128, 33, 5, 1, false⟩, ⟨2023, 2087, 128, 33, 5, 1, false⟩,
   ⟨2087, 2151, 128, 32, 6, 0, false⟩, ⟨2151, 2215, 128, 32, 5, 0, false⟩,
   ⟨2215, 2279, 128, 31, 5, 0, false⟩, ⟨2279, 2343, 128, 31, 5, 0, false⟩,
   ⟨2343, 2471, 128, 30, 6, 1, false⟩, ⟨2471, 2599, 128, 29, 8, 0, false⟩,
   ⟨2599, 2727, 128, 28, 6, 0, false⟩, ⟨2727, 2855, 128, 27, 5, 0, false⟩,
   ⟨2855, 2983, 128, 26, 5, 0, false⟩, ⟨2983, 3111, 128, 25, 5, 0, false⟩,
   ⟨3111, 3239, 128, 24, 4, 0, false⟩, ⟨3239, 3367, 128, 23, 4, 0, false⟩,
   ⟨3367, 3495, 128, 22, 4, 0, false⟩, ⟨3495, 3623, 128, 21, 4, 0, false⟩,
   ⟨3623, 3751, 128, 20, 4, 0, false⟩, ⟨3751, 4007, 128, 19, 7, 0, false⟩,
   ⟨4007, 4263, 128, 17, 5, 0, false⟩, ⟨4263, 4519, 128, 15, 5, 0, false⟩,
   ⟨4519, 4775, 128, 13, 5, 0, false⟩, ⟨4775, 5031, 128, 11, 5, 0, false⟩,
   ⟨5031, 5287, 128, 9, 4, 0, false⟩, ⟨5287, 5543, 128, 7, 4, 0, false⟩,
   ⟨5543, 5799, 128, 5, 4, 0, false⟩, ⟨5799, 6144, 128, 3, 3, 0, false⟩]
def pcp107_od3_s1_boxes : List OddFastBox :=
  pcp107_od3_s1_boxes_c0 ++ pcp107_od3_s1_boxes_c1
private theorem pcp107_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 3 48 1 6144 128
      1351 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 3 48 1 6144 128
      588 128 (pcp107_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_59 <|
  hr
private theorem pcp107_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 3 48 1 6144 128
      1351 128 pcp107_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp107_od3_s1_99 <|
  checkOddSegFast_nil (by decide)
theorem pcp107_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp107_pPos pcp107_pNeg pcp107_pPosCol pcp107_pNegCol
      2585 2592 6000 6045 5000 3 48 1 6144 128
      588 128 pcp107_od3_s1_boxes = true :=
  pcp107_od3_s1_ok_s0 <|
  pcp107_od3_s1_ok_last

theorem pcp107_od3_s1 :
    OnRect 2585 2592 6000 6045 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp107_alpha 48 1 3
        588 128 6144 128) :=
  pcp107_oddSeg 3 588 128 (by decide) 6144 128 (by decide)
    pcp107_od3_s1_boxes rfl pcp107_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
