/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP035Core

/-!
# Parent Odd Continuum Chunk 5 for `[103/200,517/1000]x[533/400,537/400]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp035_od5_s0_0 :
    pcp035_odBoxOk 5
      ⟨96, 97, 16, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_1 :
    pcp035_odBoxOk 5
      ⟨97, 98, 16, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_2 :
    pcp035_odBoxOk 5
      ⟨196, 197, 32, 42, 10, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_3 :
    pcp035_odBoxOk 5
      ⟨197, 198, 32, 42, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_4 :
    pcp035_odBoxOk 5
      ⟨198, 199, 32, 42, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_5 :
    pcp035_odBoxOk 5
      ⟨199, 200, 32, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_6 :
    pcp035_odBoxOk 5
      ⟨400, 401, 64, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_7 :
    pcp035_odBoxOk 5
      ⟨802, 803, 128, 42, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_8 :
    pcp035_odBoxOk 5
      ⟨1606, 1607, 256, 48, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp035_od5_s0_9 :
    pcp035_odBoxOk 5
      ⟨1607, 1608, 256, 48, 16, 5, true⟩ = true := by
  decide +kernel
def pcp035_od5_s0_boxes : List OddFastBox :=
  [⟨96, 97, 16, 42, 10, 1, true⟩, ⟨97, 98, 16, 42, 12, 1, true⟩, ⟨196, 197, 32, 42, 10, 1, true⟩,
   ⟨197, 198, 32, 42, 11, 1, true⟩, ⟨198, 199, 32, 42, 12, 1, true⟩,
   ⟨199, 200, 32, 42, 13, 1, true⟩, ⟨400, 401, 64, 42, 13, 1, true⟩,
   ⟨802, 803, 128, 42, 13, 1, true⟩, ⟨1606, 1607, 256, 48, 14, 1, true⟩,
   ⟨1607, 1608, 256, 48, 16, 5, true⟩]
theorem pcp035_od5_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 5 48 1 1608 256 96 16 pcp035_od5_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s0_9 <|
  checkOddSegFast_nil (by decide)

theorem pcp035_od5_s0 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 5
        96 16 1608 256) :=
  pcp035_oddSeg 5 96 16 (by decide) 1608 256 (by decide)
    pcp035_od5_s0_boxes rfl pcp035_od5_s0_ok

theorem pcp035_od5_s1_0 :
    pcp035_odBoxOk 5
      ⟨954, 955, 128, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_1 :
    pcp035_odBoxOk 5
      ⟨955, 957, 128, 41, 14, 2, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_2 :
    pcp035_odBoxOk 5
      ⟨957, 959, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_3 :
    pcp035_odBoxOk 5
      ⟨959, 961, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_4 :
    pcp035_odBoxOk 5
      ⟨961, 963, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_5 :
    pcp035_odBoxOk 5
      ⟨963, 967, 128, 41, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_6 :
    pcp035_odBoxOk 5
      ⟨967, 971, 128, 41, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_7 :
    pcp035_odBoxOk 5
      ⟨971, 975, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_8 :
    pcp035_odBoxOk 5
      ⟨975, 979, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_9 :
    pcp035_odBoxOk 5
      ⟨979, 983, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_10 :
    pcp035_odBoxOk 5
      ⟨983, 987, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_11 :
    pcp035_odBoxOk 5
      ⟨987, 991, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_12 :
    pcp035_odBoxOk 5
      ⟨991, 995, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_13 :
    pcp035_odBoxOk 5
      ⟨995, 999, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_14 :
    pcp035_odBoxOk 5
      ⟨999, 1007, 128, 41, 12, 2, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_15 :
    pcp035_odBoxOk 5
      ⟨1007, 1015, 128, 41, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_16 :
    pcp035_odBoxOk 5
      ⟨1015, 1023, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_17 :
    pcp035_odBoxOk 5
      ⟨1023, 1031, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_18 :
    pcp035_odBoxOk 5
      ⟨1031, 1039, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_19 :
    pcp035_odBoxOk 5
      ⟨1039, 1047, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_20 :
    pcp035_odBoxOk 5
      ⟨1047, 1055, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_21 :
    pcp035_odBoxOk 5
      ⟨1055, 1063, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_22 :
    pcp035_odBoxOk 5
      ⟨1063, 1071, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_23 :
    pcp035_odBoxOk 5
      ⟨1071, 1079, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_24 :
    pcp035_odBoxOk 5
      ⟨1079, 1087, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_25 :
    pcp035_odBoxOk 5
      ⟨1087, 1095, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_26 :
    pcp035_odBoxOk 5
      ⟨1095, 1103, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_27 :
    pcp035_odBoxOk 5
      ⟨1103, 1111, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_28 :
    pcp035_odBoxOk 5
      ⟨1111, 1119, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_29 :
    pcp035_odBoxOk 5
      ⟨1119, 1135, 128, 40, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_30 :
    pcp035_odBoxOk 5
      ⟨1135, 1151, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_31 :
    pcp035_odBoxOk 5
      ⟨1151, 1167, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_32 :
    pcp035_odBoxOk 5
      ⟨1167, 1183, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_33 :
    pcp035_odBoxOk 5
      ⟨1183, 1199, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_34 :
    pcp035_odBoxOk 5
      ⟨1199, 1215, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_35 :
    pcp035_odBoxOk 5
      ⟨1215, 1231, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_36 :
    pcp035_odBoxOk 5
      ⟨1231, 1247, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_37 :
    pcp035_odBoxOk 5
      ⟨1247, 1263, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_38 :
    pcp035_odBoxOk 5
      ⟨1263, 1279, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_39 :
    pcp035_odBoxOk 5
      ⟨1279, 1295, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_40 :
    pcp035_odBoxOk 5
      ⟨1295, 1311, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_41 :
    pcp035_odBoxOk 5
      ⟨1311, 1327, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_42 :
    pcp035_odBoxOk 5
      ⟨1327, 1343, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_43 :
    pcp035_odBoxOk 5
      ⟨1343, 1359, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_44 :
    pcp035_odBoxOk 5
      ⟨1359, 1375, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_45 :
    pcp035_odBoxOk 5
      ⟨1375, 1407, 128, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_46 :
    pcp035_odBoxOk 5
      ⟨1407, 1439, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_47 :
    pcp035_odBoxOk 5
      ⟨1439, 1471, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_48 :
    pcp035_odBoxOk 5
      ⟨1471, 1503, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_49 :
    pcp035_odBoxOk 5
      ⟨1503, 1535, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_50 :
    pcp035_odBoxOk 5
      ⟨1535, 1567, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_51 :
    pcp035_odBoxOk 5
      ⟨1567, 1599, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_52 :
    pcp035_odBoxOk 5
      ⟨1599, 1631, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_53 :
    pcp035_odBoxOk 5
      ⟨1631, 1663, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_54 :
    pcp035_odBoxOk 5
      ⟨1663, 1695, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_55 :
    pcp035_odBoxOk 5
      ⟨1695, 1727, 128, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_56 :
    pcp035_odBoxOk 5
      ⟨1727, 1759, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_57 :
    pcp035_odBoxOk 5
      ⟨1759, 1791, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_58 :
    pcp035_odBoxOk 5
      ⟨1791, 1855, 128, 35, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_59 :
    pcp035_odBoxOk 5
      ⟨1855, 1919, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_60 :
    pcp035_odBoxOk 5
      ⟨1919, 1983, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_61 :
    pcp035_odBoxOk 5
      ⟨1983, 2047, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_62 :
    pcp035_odBoxOk 5
      ⟨2047, 2111, 128, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_63 :
    pcp035_odBoxOk 5
      ⟨2111, 2175, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_64 :
    pcp035_odBoxOk 5
      ⟨2175, 2239, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_65 :
    pcp035_odBoxOk 5
      ⟨2239, 2303, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_66 :
    pcp035_odBoxOk 5
      ⟨2303, 2367, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_67 :
    pcp035_odBoxOk 5
      ⟨2367, 2431, 128, 30, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_68 :
    pcp035_odBoxOk 5
      ⟨2431, 2559, 128, 30, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_69 :
    pcp035_odBoxOk 5
      ⟨2559, 2687, 128, 29, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_70 :
    pcp035_odBoxOk 5
      ⟨2687, 2815, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_71 :
    pcp035_odBoxOk 5
      ⟨2815, 2943, 128, 27, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_72 :
    pcp035_odBoxOk 5
      ⟨2943, 3071, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_73 :
    pcp035_odBoxOk 5
      ⟨3071, 3199, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_74 :
    pcp035_odBoxOk 5
      ⟨3199, 3327, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_75 :
    pcp035_odBoxOk 5
      ⟨3327, 3455, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_76 :
    pcp035_odBoxOk 5
      ⟨3455, 3583, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_77 :
    pcp035_odBoxOk 5
      ⟨3583, 3711, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_78 :
    pcp035_odBoxOk 5
      ⟨3711, 3967, 128, 20, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_79 :
    pcp035_odBoxOk 5
      ⟨3967, 4223, 128, 18, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_80 :
    pcp035_odBoxOk 5
      ⟨4223, 4479, 128, 16, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_81 :
    pcp035_odBoxOk 5
      ⟨4479, 4735, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_82 :
    pcp035_odBoxOk 5
      ⟨4735, 4991, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_83 :
    pcp035_odBoxOk 5
      ⟨4991, 5247, 128, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_84 :
    pcp035_odBoxOk 5
      ⟨5247, 5503, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_85 :
    pcp035_odBoxOk 5
      ⟨5503, 5759, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp035_od5_s1_86 :
    pcp035_odBoxOk 5
      ⟨5759, 6144, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
def pcp035_od5_s1_boxes_c0 : List OddFastBox :=
  [⟨954, 955, 128, 41, 14, 2, false⟩, ⟨955, 957, 128, 41, 14, 2, false⟩,
   ⟨957, 959, 128, 41, 12, 1, false⟩, ⟨959, 961, 128, 41, 12, 1, false⟩,
   ⟨961, 963, 128, 41, 11, 1, false⟩, ⟨963, 967, 128, 41, 13, 1, false⟩,
   ⟨967, 971, 128, 41, 12, 1, false⟩, ⟨971, 975, 128, 41, 11, 1, false⟩,
   ⟨975, 979, 128, 41, 10, 1, false⟩, ⟨979, 983, 128, 41, 10, 1, false⟩,
   ⟨983, 987, 128, 41, 10, 1, false⟩, ⟨987, 991, 128, 41, 10, 1, false⟩,
   ⟨991, 995, 128, 41, 10, 1, false⟩, ⟨995, 999, 128, 41, 10, 1, false⟩,
   ⟨999, 1007, 128, 41, 12, 2, false⟩, ⟨1007, 1015, 128, 41, 11, 1, false⟩,
   ⟨1015, 1023, 128, 41, 10, 1, false⟩, ⟨1023, 1031, 128, 41, 10, 1, false⟩,
   ⟨1031, 1039, 128, 40, 9, 1, false⟩, ⟨1039, 1047, 128, 40, 9, 1, false⟩,
   ⟨1047, 1055, 128, 40, 9, 1, false⟩, ⟨1055, 1063, 128, 40, 9, 1, false⟩,
   ⟨1063, 1071, 128, 40, 8, 1, false⟩, ⟨1071, 1079, 128, 40, 8, 1, false⟩,
   ⟨1079, 1087, 128, 40, 8, 1, false⟩, ⟨1087, 1095, 128, 40, 8, 1, false⟩,
   ⟨1095, 1103, 128, 40, 8, 1, false⟩, ⟨1103, 1111, 128, 40, 8, 1, false⟩,
   ⟨1111, 1119, 128, 40, 8, 1, false⟩, ⟨1119, 1135, 128, 40, 11, 1, false⟩,
   ⟨1135, 1151, 128, 40, 9, 1, false⟩, ⟨1151, 1167, 128, 40, 9, 1, false⟩,
   ⟨1167, 1183, 128, 39, 8, 1, false⟩, ⟨1183, 1199, 128, 39, 8, 1, false⟩,
   ⟨1199, 1215, 128, 39, 8, 1, false⟩, ⟨1215, 1231, 128, 39, 8, 1, false⟩,
   ⟨1231, 1247, 128, 39, 8, 1, false⟩, ⟨1247, 1263, 128, 39, 7, 1, false⟩,
   ⟨1263, 1279, 128, 39, 7, 1, false⟩, ⟨1279, 1295, 128, 39, 7, 1, false⟩,
   ⟨1295, 1311, 128, 38, 7, 1, false⟩, ⟨1311, 1327, 128, 38, 7, 1, false⟩,
   ⟨1327, 1343, 128, 38, 6, 1, false⟩, ⟨1343, 1359, 128, 38, 6, 1, false⟩,
   ⟨1359, 1375, 128, 38, 6, 1, false⟩, ⟨1375, 1407, 128, 38, 10, 1, false⟩,
   ⟨1407, 1439, 128, 38, 8, 1, false⟩, ⟨1439, 1471, 128, 37, 7, 1, false⟩,
   ⟨1471, 1503, 128, 37, 7, 1, false⟩, ⟨1503, 1535, 128, 37, 7, 1, false⟩,
   ⟨1535, 1567, 128, 37, 6, 1, false⟩, ⟨1567, 1599, 128, 36, 6, 1, false⟩,
   ⟨1599, 1631, 128, 36, 6, 1, false⟩, ⟨1631, 1663, 128, 36, 6, 1, false⟩,
   ⟨1663, 1695, 128, 36, 6, 1, false⟩, ⟨1695, 1727, 128, 35, 6, 1, false⟩,
   ⟨1727, 1759, 128, 35, 5, 1, false⟩, ⟨1759, 1791, 128, 35, 5, 1, false⟩,
   ⟨1791, 1855, 128, 35, 8, 1, false⟩, ⟨1855, 1919, 128, 34, 6, 1, false⟩]
def pcp035_od5_s1_boxes_c1 : List OddFastBox :=
  [⟨1919, 1983, 128, 34, 6, 1, false⟩, ⟨1983, 2047, 128, 33, 6, 1, false⟩,
   ⟨2047, 2111, 128, 33, 6, 1, false⟩, ⟨2111, 2175, 128, 32, 5, 1, false⟩,
   ⟨2175, 2239, 128, 32, 5, 1, false⟩, ⟨2239, 2303, 128, 31, 5, 1, false⟩,
   ⟨2303, 2367, 128, 31, 5, 1, false⟩, ⟨2367, 2431, 128, 30, 5, 1, false⟩,
   ⟨2431, 2559, 128, 30, 8, 1, false⟩, ⟨2559, 2687, 128, 29, 6, 1, false⟩,
   ⟨2687, 2815, 128, 28, 6, 1, false⟩, ⟨2815, 2943, 128, 27, 6, 0, false⟩,
   ⟨2943, 3071, 128, 26, 6, 0, false⟩, ⟨3071, 3199, 128, 25, 5, 0, false⟩,
   ⟨3199, 3327, 128, 24, 5, 0, false⟩, ⟨3327, 3455, 128, 23, 5, 0, false⟩,
   ⟨3455, 3583, 128, 22, 4, 0, false⟩, ⟨3583, 3711, 128, 21, 4, 0, false⟩,
   ⟨3711, 3967, 128, 20, 7, 1, false⟩, ⟨3967, 4223, 128, 18, 6, 0, false⟩,
   ⟨4223, 4479, 128, 16, 6, 0, false⟩, ⟨4479, 4735, 128, 14, 5, 0, false⟩,
   ⟨4735, 4991, 128, 12, 5, 0, false⟩, ⟨4991, 5247, 128, 10, 5, 0, false⟩,
   ⟨5247, 5503, 128, 8, 4, 0, false⟩, ⟨5503, 5759, 128, 6, 4, 0, false⟩,
   ⟨5759, 6144, 128, 4, 4, 0, false⟩]
def pcp035_od5_s1_boxes : List OddFastBox :=
  pcp035_od5_s1_boxes_c0 ++ pcp035_od5_s1_boxes_c1
private theorem pcp035_od5_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 5 48 1 6144 128
      1919 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 5 48 1 6144 128
      954 128 (pcp035_od5_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_59 <|
  hr
private theorem pcp035_od5_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 5 48 1 6144 128
      1919 128 pcp035_od5_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp035_od5_s1_86 <|
  checkOddSegFast_nil (by decide)
theorem pcp035_od5_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp035_pPos pcp035_pNeg pcp035_pPosCol pcp035_pNegCol
      1030 1034 2665 2685 2000 5 48 1 6144 128
      954 128 pcp035_od5_s1_boxes = true :=
  pcp035_od5_s1_ok_s0 <|
  pcp035_od5_s1_ok_last

theorem pcp035_od5_s1 :
    OnRect 1030 1034 2665 2685 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp035_alpha 48 1 5
        954 128 6144 128) :=
  pcp035_oddSeg 5 954 128 (by decide) 6144 128 (by decide)
    pcp035_od5_s1_boxes rfl pcp035_od5_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
