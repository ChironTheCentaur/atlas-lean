/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP108Core

/-!
# Parent Odd Continuum Chunk 2 for `[517/1000,324/625]x[1209/1000,243/200]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp108_od2_s0_0 :
    pcp108_odBoxOk 2
      ⟨48, 49, 16, 45, 11, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_1 :
    pcp108_odBoxOk 2
      ⟨49, 50, 16, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_2 :
    pcp108_odBoxOk 2
      ⟨100, 101, 32, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_3 :
    pcp108_odBoxOk 2
      ⟨101, 102, 32, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_4 :
    pcp108_odBoxOk 2
      ⟨102, 103, 32, 45, 17, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_5 :
    pcp108_odBoxOk 2
      ⟨206, 207, 64, 45, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s0_6 :
    pcp108_odBoxOk 2
      ⟨828, 829, 256, 51, 15, 4, true⟩ = true := by
  decide +kernel
def pcp108_od2_s0_boxes : List OddFastBox :=
  [⟨48, 49, 16, 45, 11, 1, true⟩, ⟨49, 50, 16, 45, 13, 1, true⟩, ⟨100, 101, 32, 45, 12, 1, true⟩,
   ⟨101, 102, 32, 45, 13, 1, true⟩, ⟨102, 103, 32, 45, 17, 1, true⟩,
   ⟨206, 207, 64, 45, 14, 4, true⟩, ⟨828, 829, 256, 51, 15, 4, true⟩]
theorem pcp108_od2_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 2 48 1 829 256 48 16 pcp108_od2_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp108_od2_s0 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 2
        48 16 829 256) :=
  pcp108_oddSeg 2 48 16 (by decide) 829 256 (by decide)
    pcp108_od2_s0_boxes rfl pcp108_od2_s0_ok

theorem pcp108_od2_s1_0 :
    pcp108_odBoxOk 2
      ⟨861, 863, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_1 :
    pcp108_odBoxOk 2
      ⟨863, 867, 256, 45, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_2 :
    pcp108_odBoxOk 2
      ⟨867, 875, 256, 45, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_3 :
    pcp108_odBoxOk 2
      ⟨875, 883, 256, 45, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_4 :
    pcp108_odBoxOk 2
      ⟨883, 899, 256, 45, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_5 :
    pcp108_odBoxOk 2
      ⟨899, 907, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_6 :
    pcp108_odBoxOk 2
      ⟨907, 915, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_7 :
    pcp108_odBoxOk 2
      ⟨915, 923, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_8 :
    pcp108_odBoxOk 2
      ⟨923, 939, 256, 45, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_9 :
    pcp108_odBoxOk 2
      ⟨939, 955, 256, 45, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_10 :
    pcp108_odBoxOk 2
      ⟨955, 971, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_11 :
    pcp108_odBoxOk 2
      ⟨971, 987, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_12 :
    pcp108_odBoxOk 2
      ⟨987, 1003, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_13 :
    pcp108_odBoxOk 2
      ⟨1003, 1019, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_14 :
    pcp108_odBoxOk 2
      ⟨1019, 1035, 256, 45, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_15 :
    pcp108_odBoxOk 2
      ⟨1035, 1051, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_16 :
    pcp108_odBoxOk 2
      ⟨1051, 1067, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_17 :
    pcp108_odBoxOk 2
      ⟨1067, 1083, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_18 :
    pcp108_odBoxOk 2
      ⟨1083, 1099, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_19 :
    pcp108_odBoxOk 2
      ⟨1099, 1115, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_20 :
    pcp108_odBoxOk 2
      ⟨1115, 1131, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_21 :
    pcp108_odBoxOk 2
      ⟨1131, 1147, 256, 44, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_22 :
    pcp108_odBoxOk 2
      ⟨1147, 1163, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_23 :
    pcp108_odBoxOk 2
      ⟨1163, 1179, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_24 :
    pcp108_odBoxOk 2
      ⟨1179, 1195, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_25 :
    pcp108_odBoxOk 2
      ⟨1195, 1211, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_26 :
    pcp108_odBoxOk 2
      ⟨1211, 1227, 256, 44, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_27 :
    pcp108_odBoxOk 2
      ⟨1227, 1243, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_28 :
    pcp108_odBoxOk 2
      ⟨1243, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_29 :
    pcp108_odBoxOk 2
      ⟨1259, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_30 :
    pcp108_odBoxOk 2
      ⟨1275, 1291, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_31 :
    pcp108_odBoxOk 2
      ⟨1291, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_32 :
    pcp108_odBoxOk 2
      ⟨1307, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_33 :
    pcp108_odBoxOk 2
      ⟨1323, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_34 :
    pcp108_odBoxOk 2
      ⟨1339, 1355, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_35 :
    pcp108_odBoxOk 2
      ⟨1355, 1371, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_36 :
    pcp108_odBoxOk 2
      ⟨1371, 1387, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_37 :
    pcp108_odBoxOk 2
      ⟨1387, 1403, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_38 :
    pcp108_odBoxOk 2
      ⟨1403, 1419, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_39 :
    pcp108_odBoxOk 2
      ⟨1419, 1451, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_40 :
    pcp108_odBoxOk 2
      ⟨1451, 1483, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_41 :
    pcp108_odBoxOk 2
      ⟨1483, 1515, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_42 :
    pcp108_odBoxOk 2
      ⟨1515, 1547, 256, 43, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_43 :
    pcp108_odBoxOk 2
      ⟨1547, 1579, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_44 :
    pcp108_odBoxOk 2
      ⟨1579, 1611, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_45 :
    pcp108_odBoxOk 2
      ⟨1611, 1643, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_46 :
    pcp108_odBoxOk 2
      ⟨1643, 1675, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_47 :
    pcp108_odBoxOk 2
      ⟨1675, 1739, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_48 :
    pcp108_odBoxOk 2
      ⟨1739, 1803, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_49 :
    pcp108_odBoxOk 2
      ⟨1803, 1867, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_50 :
    pcp108_odBoxOk 2
      ⟨1867, 1931, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_51 :
    pcp108_odBoxOk 2
      ⟨1931, 1995, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_52 :
    pcp108_odBoxOk 2
      ⟨1995, 2059, 256, 41, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_53 :
    pcp108_odBoxOk 2
      ⟨2059, 2123, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_54 :
    pcp108_odBoxOk 2
      ⟨2123, 2187, 256, 40, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_55 :
    pcp108_odBoxOk 2
      ⟨2187, 2251, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_56 :
    pcp108_odBoxOk 2
      ⟨2251, 2315, 256, 40, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_57 :
    pcp108_odBoxOk 2
      ⟨2315, 2379, 256, 39, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_58 :
    pcp108_odBoxOk 2
      ⟨2379, 2507, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_59 :
    pcp108_odBoxOk 2
      ⟨2507, 2635, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_60 :
    pcp108_odBoxOk 2
      ⟨2635, 2763, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_61 :
    pcp108_odBoxOk 2
      ⟨2763, 2891, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_62 :
    pcp108_odBoxOk 2
      ⟨2891, 3019, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_63 :
    pcp108_odBoxOk 2
      ⟨3019, 3147, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_64 :
    pcp108_odBoxOk 2
      ⟨3147, 3275, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_65 :
    pcp108_odBoxOk 2
      ⟨3275, 3403, 256, 36, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_66 :
    pcp108_odBoxOk 2
      ⟨3403, 3531, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_67 :
    pcp108_odBoxOk 2
      ⟨3531, 3659, 256, 35, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_68 :
    pcp108_odBoxOk 2
      ⟨3659, 3787, 256, 34, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_69 :
    pcp108_odBoxOk 2
      ⟨3787, 4043, 256, 34, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_70 :
    pcp108_odBoxOk 2
      ⟨4043, 4299, 256, 33, 8, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_71 :
    pcp108_odBoxOk 2
      ⟨4299, 4555, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_72 :
    pcp108_odBoxOk 2
      ⟨4555, 4811, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_73 :
    pcp108_odBoxOk 2
      ⟨4811, 5067, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_74 :
    pcp108_odBoxOk 2
      ⟨5067, 5323, 256, 29, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_75 :
    pcp108_odBoxOk 2
      ⟨5323, 5579, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_76 :
    pcp108_odBoxOk 2
      ⟨5579, 5835, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_77 :
    pcp108_odBoxOk 2
      ⟨5835, 6091, 256, 26, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_78 :
    pcp108_odBoxOk 2
      ⟨6091, 6603, 256, 25, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_79 :
    pcp108_odBoxOk 2
      ⟨6603, 7115, 256, 23, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_80 :
    pcp108_odBoxOk 2
      ⟨7115, 7627, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_81 :
    pcp108_odBoxOk 2
      ⟨7627, 8139, 256, 19, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_82 :
    pcp108_odBoxOk 2
      ⟨8139, 8651, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_83 :
    pcp108_odBoxOk 2
      ⟨8651, 9163, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_84 :
    pcp108_odBoxOk 2
      ⟨9163, 9675, 256, 13, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_85 :
    pcp108_odBoxOk 2
      ⟨9675, 10187, 256, 11, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_86 :
    pcp108_odBoxOk 2
      ⟨10187, 10699, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_87 :
    pcp108_odBoxOk 2
      ⟨10699, 11723, 256, 7, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp108_od2_s1_88 :
    pcp108_odBoxOk 2
      ⟨11723, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp108_od2_s1_boxes_c0 : List OddFastBox :=
  [⟨861, 863, 256, 45, 14, 1, true⟩, ⟨863, 867, 256, 45, 13, 1, true⟩,
   ⟨867, 875, 256, 45, 14, 1, true⟩, ⟨875, 883, 256, 45, 12, 1, true⟩,
   ⟨883, 899, 256, 45, 13, 4, true⟩, ⟨899, 907, 256, 45, 11, 1, false⟩,
   ⟨907, 915, 256, 45, 11, 1, false⟩, ⟨915, 923, 256, 45, 10, 1, false⟩,
   ⟨923, 939, 256, 45, 13, 1, false⟩, ⟨939, 955, 256, 45, 11, 1, false⟩,
   ⟨955, 971, 256, 45, 10, 1, false⟩, ⟨971, 987, 256, 45, 10, 1, false⟩,
   ⟨987, 1003, 256, 45, 10, 1, false⟩, ⟨1003, 1019, 256, 45, 10, 1, false⟩,
   ⟨1019, 1035, 256, 45, 10, 1, false⟩, ⟨1035, 1051, 256, 44, 9, 1, false⟩,
   ⟨1051, 1067, 256, 44, 9, 1, false⟩, ⟨1067, 1083, 256, 44, 9, 1, false⟩,
   ⟨1083, 1099, 256, 44, 9, 1, false⟩, ⟨1099, 1115, 256, 44, 9, 1, false⟩,
   ⟨1115, 1131, 256, 44, 9, 1, false⟩, ⟨1131, 1147, 256, 44, 9, 1, false⟩,
   ⟨1147, 1163, 256, 44, 10, 1, false⟩, ⟨1163, 1179, 256, 44, 10, 1, false⟩,
   ⟨1179, 1195, 256, 44, 10, 1, false⟩, ⟨1195, 1211, 256, 44, 10, 1, false⟩,
   ⟨1211, 1227, 256, 44, 10, 1, false⟩, ⟨1227, 1243, 256, 44, 11, 1, false⟩,
   ⟨1243, 1259, 256, 44, 11, 1, false⟩, ⟨1259, 1275, 256, 44, 11, 1, false⟩,
   ⟨1275, 1291, 256, 44, 11, 1, false⟩, ⟨1291, 1307, 256, 43, 11, 1, false⟩,
   ⟨1307, 1323, 256, 43, 11, 1, false⟩, ⟨1323, 1339, 256, 43, 11, 1, false⟩,
   ⟨1339, 1355, 256, 43, 11, 1, false⟩, ⟨1355, 1371, 256, 43, 10, 1, false⟩,
   ⟨1371, 1387, 256, 43, 10, 1, false⟩, ⟨1387, 1403, 256, 43, 9, 1, false⟩,
   ⟨1403, 1419, 256, 43, 9, 1, false⟩, ⟨1419, 1451, 256, 43, 11, 1, false⟩,
   ⟨1451, 1483, 256, 43, 10, 1, false⟩, ⟨1483, 1515, 256, 43, 9, 1, false⟩,
   ⟨1515, 1547, 256, 43, 8, 1, false⟩, ⟨1547, 1579, 256, 42, 8, 1, false⟩,
   ⟨1579, 1611, 256, 42, 8, 1, false⟩, ⟨1611, 1643, 256, 42, 7, 1, false⟩,
   ⟨1643, 1675, 256, 42, 7, 1, false⟩, ⟨1675, 1739, 256, 42, 9, 1, false⟩,
   ⟨1739, 1803, 256, 42, 8, 1, false⟩, ⟨1803, 1867, 256, 41, 7, 1, false⟩,
   ⟨1867, 1931, 256, 41, 7, 1, false⟩, ⟨1931, 1995, 256, 41, 7, 1, false⟩,
   ⟨1995, 2059, 256, 41, 6, 1, false⟩, ⟨2059, 2123, 256, 40, 6, 1, false⟩,
   ⟨2123, 2187, 256, 40, 6, 1, false⟩, ⟨2187, 2251, 256, 40, 5, 1, false⟩,
   ⟨2251, 2315, 256, 40, 5, 1, false⟩, ⟨2315, 2379, 256, 39, 5, 1, false⟩,
   ⟨2379, 2507, 256, 39, 8, 1, false⟩, ⟨2507, 2635, 256, 39, 7, 1, false⟩]
def pcp108_od2_s1_boxes_c1 : List OddFastBox :=
  [⟨2635, 2763, 256, 38, 6, 1, false⟩, ⟨2763, 2891, 256, 38, 6, 1, false⟩,
   ⟨2891, 3019, 256, 37, 5, 1, false⟩, ⟨3019, 3147, 256, 37, 5, 1, false⟩,
   ⟨3147, 3275, 256, 36, 5, 1, false⟩, ⟨3275, 3403, 256, 36, 7, 0, false⟩,
   ⟨3403, 3531, 256, 35, 5, 0, false⟩, ⟨3531, 3659, 256, 35, 5, 0, false⟩,
   ⟨3659, 3787, 256, 34, 5, 0, false⟩, ⟨3787, 4043, 256, 34, 7, 1, false⟩,
   ⟨4043, 4299, 256, 33, 8, 0, false⟩, ⟨4299, 4555, 256, 32, 6, 0, false⟩,
   ⟨4555, 4811, 256, 31, 5, 0, false⟩, ⟨4811, 5067, 256, 30, 5, 0, false⟩,
   ⟨5067, 5323, 256, 29, 4, 0, false⟩, ⟨5323, 5579, 256, 28, 4, 0, false⟩,
   ⟨5579, 5835, 256, 27, 4, 0, false⟩, ⟨5835, 6091, 256, 26, 4, 0, false⟩,
   ⟨6091, 6603, 256, 25, 7, 1, false⟩, ⟨6603, 7115, 256, 23, 6, 0, false⟩,
   ⟨7115, 7627, 256, 21, 5, 0, false⟩, ⟨7627, 8139, 256, 19, 5, 0, false⟩,
   ⟨8139, 8651, 256, 17, 4, 0, false⟩, ⟨8651, 9163, 256, 15, 4, 0, false⟩,
   ⟨9163, 9675, 256, 13, 4, 0, false⟩, ⟨9675, 10187, 256, 11, 4, 0, false⟩,
   ⟨10187, 10699, 256, 9, 4, 0, false⟩, ⟨10699, 11723, 256, 7, 6, 0, false⟩,
   ⟨11723, 12288, 256, 3, 3, 0, false⟩]
def pcp108_od2_s1_boxes : List OddFastBox :=
  pcp108_od2_s1_boxes_c0 ++ pcp108_od2_s1_boxes_c1
private theorem pcp108_od2_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 2 48 1 12288 256
      2635 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 2 48 1 12288 256
      861 256 (pcp108_od2_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_59 <|
  hr
private theorem pcp108_od2_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 2 48 1 12288 256
      2635 256 pcp108_od2_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp108_od2_s1_88 <|
  checkOddSegFast_nil (by decide)
theorem pcp108_od2_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp108_pPos pcp108_pNeg pcp108_pPosCol pcp108_pNegCol
      2585 2592 6045 6075 5000 2 48 1 12288 256
      861 256 pcp108_od2_s1_boxes = true :=
  pcp108_od2_s1_ok_s0 <|
  pcp108_od2_s1_ok_last

theorem pcp108_od2_s1 :
    OnRect 2585 2592 6045 6075 5000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp108_alpha 48 1 2
        861 256 12288 256) :=
  pcp108_oddSeg 2 861 256 (by decide) 12288 256 (by decide)
    pcp108_od2_s1_boxes rfl pcp108_od2_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
