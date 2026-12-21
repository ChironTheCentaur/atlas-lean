/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP068Core

/-!
# Parent Odd Continuum Chunk 3 for `[517/1000,324/625]x[2499/2000,1257/1000]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp068_od3_s0_0 :
    pcp068_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_1 :
    pcp068_odBoxOk 3
      ⟨129, 130, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_2 :
    pcp068_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_3 :
    pcp068_odBoxOk 3
      ⟨131, 132, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_4 :
    pcp068_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_5 :
    pcp068_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_6 :
    pcp068_odBoxOk 3
      ⟨134, 135, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_7 :
    pcp068_odBoxOk 3
      ⟨135, 136, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_8 :
    pcp068_odBoxOk 3
      ⟨136, 137, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_9 :
    pcp068_odBoxOk 3
      ⟨137, 138, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_10 :
    pcp068_odBoxOk 3
      ⟨138, 139, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_11 :
    pcp068_odBoxOk 3
      ⟨139, 140, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_12 :
    pcp068_odBoxOk 3
      ⟨280, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_13 :
    pcp068_odBoxOk 3
      ⟨281, 282, 64, 44, 16, 5, true⟩ = true := by
  decide +kernel
theorem pcp068_od3_s0_14 :
    pcp068_odBoxOk 3
      ⟨1128, 1129, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp068_od3_s0_boxes : List OddFastBox :=
  [⟨128, 129, 32, 44, 13, 4, true⟩, ⟨129, 130, 32, 44, 13, 1, true⟩,
   ⟨130, 131, 32, 44, 12, 1, true⟩, ⟨131, 132, 32, 44, 12, 1, true⟩,
   ⟨132, 133, 32, 44, 12, 1, true⟩, ⟨133, 134, 32, 44, 12, 1, true⟩,
   ⟨134, 135, 32, 44, 12, 1, true⟩, ⟨135, 136, 32, 44, 12, 1, true⟩,
   ⟨136, 137, 32, 44, 13, 1, true⟩, ⟨137, 138, 32, 44, 13, 1, true⟩,
   ⟨138, 139, 32, 44, 14, 1, true⟩, ⟨139, 140, 32, 44, 14, 4, true⟩,
   ⟨280, 281, 64, 44, 16, 1, true⟩, ⟨281, 282, 64, 44, 16, 5, true⟩,
   ⟨1128, 1129, 256, 50, 16, 5, true⟩]
theorem pcp068_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 3 48 1 1129 256 128 32 pcp068_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s0_14 <|
  checkOddSegFast_nil (by decide)

theorem pcp068_od3_s0 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 3
        128 32 1129 256) :=
  pcp068_oddSeg 3 128 32 (by decide) 1129 256 (by decide)
    pcp068_od3_s0_boxes rfl pcp068_od3_s0_ok

theorem pcp068_od3_s1_0 :
    pcp068_odBoxOk 3
      ⟨1205, 1207, 256, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_1 :
    pcp068_odBoxOk 3
      ⟨1207, 1211, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_2 :
    pcp068_odBoxOk 3
      ⟨1211, 1215, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_3 :
    pcp068_odBoxOk 3
      ⟨1215, 1219, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_4 :
    pcp068_odBoxOk 3
      ⟨1219, 1227, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_5 :
    pcp068_odBoxOk 3
      ⟨1227, 1235, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_6 :
    pcp068_odBoxOk 3
      ⟨1235, 1243, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_7 :
    pcp068_odBoxOk 3
      ⟨1243, 1251, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_8 :
    pcp068_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_9 :
    pcp068_odBoxOk 3
      ⟨1259, 1275, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_10 :
    pcp068_odBoxOk 3
      ⟨1275, 1291, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_11 :
    pcp068_odBoxOk 3
      ⟨1291, 1307, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_12 :
    pcp068_odBoxOk 3
      ⟨1307, 1323, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_13 :
    pcp068_odBoxOk 3
      ⟨1323, 1339, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_14 :
    pcp068_odBoxOk 3
      ⟨1339, 1355, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_15 :
    pcp068_odBoxOk 3
      ⟨1355, 1371, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_16 :
    pcp068_odBoxOk 3
      ⟨1371, 1387, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_17 :
    pcp068_odBoxOk 3
      ⟨1387, 1403, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_18 :
    pcp068_odBoxOk 3
      ⟨1403, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_19 :
    pcp068_odBoxOk 3
      ⟨1435, 1467, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_20 :
    pcp068_odBoxOk 3
      ⟨1467, 1499, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_21 :
    pcp068_odBoxOk 3
      ⟨1499, 1531, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_22 :
    pcp068_odBoxOk 3
      ⟨1531, 1563, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_23 :
    pcp068_odBoxOk 3
      ⟨1563, 1595, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_24 :
    pcp068_odBoxOk 3
      ⟨1595, 1627, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_25 :
    pcp068_odBoxOk 3
      ⟨1627, 1659, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_26 :
    pcp068_odBoxOk 3
      ⟨1659, 1691, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_27 :
    pcp068_odBoxOk 3
      ⟨1691, 1723, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_28 :
    pcp068_odBoxOk 3
      ⟨1723, 1755, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_29 :
    pcp068_odBoxOk 3
      ⟨1755, 1787, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_30 :
    pcp068_odBoxOk 3
      ⟨1787, 1819, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_31 :
    pcp068_odBoxOk 3
      ⟨1819, 1851, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_32 :
    pcp068_odBoxOk 3
      ⟨1851, 1883, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_33 :
    pcp068_odBoxOk 3
      ⟨1883, 1915, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_34 :
    pcp068_odBoxOk 3
      ⟨1915, 1947, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_35 :
    pcp068_odBoxOk 3
      ⟨1947, 1979, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_36 :
    pcp068_odBoxOk 3
      ⟨1979, 2011, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_37 :
    pcp068_odBoxOk 3
      ⟨2011, 2043, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_38 :
    pcp068_odBoxOk 3
      ⟨2043, 2075, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_39 :
    pcp068_odBoxOk 3
      ⟨2075, 2107, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_40 :
    pcp068_odBoxOk 3
      ⟨2107, 2139, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_41 :
    pcp068_odBoxOk 3
      ⟨2139, 2171, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_42 :
    pcp068_odBoxOk 3
      ⟨2171, 2203, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_43 :
    pcp068_odBoxOk 3
      ⟨2203, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_44 :
    pcp068_odBoxOk 3
      ⟨2235, 2267, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_45 :
    pcp068_odBoxOk 3
      ⟨2267, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_46 :
    pcp068_odBoxOk 3
      ⟨2299, 2331, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_47 :
    pcp068_odBoxOk 3
      ⟨2331, 2363, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_48 :
    pcp068_odBoxOk 3
      ⟨2363, 2395, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_49 :
    pcp068_odBoxOk 3
      ⟨2395, 2427, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_50 :
    pcp068_odBoxOk 3
      ⟨2427, 2459, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_51 :
    pcp068_odBoxOk 3
      ⟨2459, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_52 :
    pcp068_odBoxOk 3
      ⟨2491, 2523, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_53 :
    pcp068_odBoxOk 3
      ⟨2523, 2555, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_54 :
    pcp068_odBoxOk 3
      ⟨2555, 2587, 256, 39, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_55 :
    pcp068_odBoxOk 3
      ⟨2587, 2651, 256, 38, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_56 :
    pcp068_odBoxOk 3
      ⟨2651, 2715, 256, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_57 :
    pcp068_odBoxOk 3
      ⟨2715, 2779, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_58 :
    pcp068_odBoxOk 3
      ⟨2779, 2843, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_59 :
    pcp068_odBoxOk 3
      ⟨2843, 2907, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_60 :
    pcp068_odBoxOk 3
      ⟨2907, 2971, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_61 :
    pcp068_odBoxOk 3
      ⟨2971, 3035, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_62 :
    pcp068_odBoxOk 3
      ⟨3035, 3099, 256, 37, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_63 :
    pcp068_odBoxOk 3
      ⟨3099, 3163, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_64 :
    pcp068_odBoxOk 3
      ⟨3163, 3227, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_65 :
    pcp068_odBoxOk 3
      ⟨3227, 3291, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_66 :
    pcp068_odBoxOk 3
      ⟨3291, 3419, 256, 36, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_67 :
    pcp068_odBoxOk 3
      ⟨3419, 3547, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_68 :
    pcp068_odBoxOk 3
      ⟨3547, 3675, 256, 35, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_69 :
    pcp068_odBoxOk 3
      ⟨3675, 3803, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_70 :
    pcp068_odBoxOk 3
      ⟨3803, 3931, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_71 :
    pcp068_odBoxOk 3
      ⟨3931, 4059, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_72 :
    pcp068_odBoxOk 3
      ⟨4059, 4187, 256, 33, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_73 :
    pcp068_odBoxOk 3
      ⟨4187, 4315, 256, 32, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_74 :
    pcp068_odBoxOk 3
      ⟨4315, 4443, 256, 32, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_75 :
    pcp068_odBoxOk 3
      ⟨4443, 4571, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_76 :
    pcp068_odBoxOk 3
      ⟨4571, 4699, 256, 31, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_77 :
    pcp068_odBoxOk 3
      ⟨4699, 4955, 256, 30, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_78 :
    pcp068_odBoxOk 3
      ⟨4955, 5211, 256, 29, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_79 :
    pcp068_odBoxOk 3
      ⟨5211, 5467, 256, 28, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_80 :
    pcp068_odBoxOk 3
      ⟨5467, 5723, 256, 27, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_81 :
    pcp068_odBoxOk 3
      ⟨5723, 5979, 256, 26, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_82 :
    pcp068_odBoxOk 3
      ⟨5979, 6235, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_83 :
    pcp068_odBoxOk 3
      ⟨6235, 6491, 256, 24, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_84 :
    pcp068_odBoxOk 3
      ⟨6491, 6747, 256, 23, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_85 :
    pcp068_odBoxOk 3
      ⟨6747, 7003, 256, 22, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_86 :
    pcp068_odBoxOk 3
      ⟨7003, 7259, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_87 :
    pcp068_odBoxOk 3
      ⟨7259, 7515, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_88 :
    pcp068_odBoxOk 3
      ⟨7515, 8027, 256, 19, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_89 :
    pcp068_odBoxOk 3
      ⟨8027, 8539, 256, 17, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_90 :
    pcp068_odBoxOk 3
      ⟨8539, 9051, 256, 15, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_91 :
    pcp068_odBoxOk 3
      ⟨9051, 9563, 256, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_92 :
    pcp068_odBoxOk 3
      ⟨9563, 10075, 256, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_93 :
    pcp068_odBoxOk 3
      ⟨10075, 10587, 256, 9, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_94 :
    pcp068_odBoxOk 3
      ⟨10587, 11099, 256, 7, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_95 :
    pcp068_odBoxOk 3
      ⟨11099, 11611, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp068_od3_s1_96 :
    pcp068_odBoxOk 3
      ⟨11611, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp068_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1205, 1207, 256, 44, 16, 1, false⟩, ⟨1207, 1211, 256, 44, 15, 1, false⟩,
   ⟨1211, 1215, 256, 44, 13, 1, false⟩, ⟨1215, 1219, 256, 44, 12, 1, false⟩,
   ⟨1219, 1227, 256, 44, 14, 1, false⟩, ⟨1227, 1235, 256, 44, 12, 1, false⟩,
   ⟨1235, 1243, 256, 44, 12, 1, false⟩, ⟨1243, 1251, 256, 44, 11, 1, false⟩,
   ⟨1251, 1259, 256, 44, 11, 1, false⟩, ⟨1259, 1275, 256, 44, 13, 1, false⟩,
   ⟨1275, 1291, 256, 44, 11, 1, false⟩, ⟨1291, 1307, 256, 43, 10, 1, false⟩,
   ⟨1307, 1323, 256, 43, 10, 1, false⟩, ⟨1323, 1339, 256, 43, 10, 1, false⟩,
   ⟨1339, 1355, 256, 43, 9, 1, false⟩, ⟨1355, 1371, 256, 43, 9, 1, false⟩,
   ⟨1371, 1387, 256, 43, 9, 1, false⟩, ⟨1387, 1403, 256, 43, 9, 1, false⟩,
   ⟨1403, 1435, 256, 43, 11, 1, false⟩, ⟨1435, 1467, 256, 43, 10, 1, false⟩,
   ⟨1467, 1499, 256, 43, 9, 1, false⟩, ⟨1499, 1531, 256, 43, 9, 1, false⟩,
   ⟨1531, 1563, 256, 43, 9, 1, false⟩, ⟨1563, 1595, 256, 42, 8, 1, false⟩,
   ⟨1595, 1627, 256, 42, 8, 1, false⟩, ⟨1627, 1659, 256, 42, 8, 1, false⟩,
   ⟨1659, 1691, 256, 42, 8, 1, false⟩, ⟨1691, 1723, 256, 42, 8, 1, false⟩,
   ⟨1723, 1755, 256, 42, 8, 1, false⟩, ⟨1755, 1787, 256, 42, 8, 1, false⟩,
   ⟨1787, 1819, 256, 42, 8, 1, false⟩, ⟨1819, 1851, 256, 41, 8, 1, false⟩,
   ⟨1851, 1883, 256, 41, 7, 1, false⟩, ⟨1883, 1915, 256, 41, 7, 1, false⟩,
   ⟨1915, 1947, 256, 41, 7, 1, false⟩, ⟨1947, 1979, 256, 41, 7, 1, false⟩,
   ⟨1979, 2011, 256, 41, 7, 1, false⟩, ⟨2011, 2043, 256, 41, 7, 1, false⟩,
   ⟨2043, 2075, 256, 41, 7, 1, false⟩, ⟨2075, 2107, 256, 40, 7, 1, false⟩,
   ⟨2107, 2139, 256, 40, 7, 1, false⟩, ⟨2139, 2171, 256, 40, 7, 1, false⟩,
   ⟨2171, 2203, 256, 40, 7, 1, false⟩, ⟨2203, 2235, 256, 40, 7, 1, false⟩,
   ⟨2235, 2267, 256, 40, 7, 1, false⟩, ⟨2267, 2299, 256, 40, 7, 1, false⟩,
   ⟨2299, 2331, 256, 40, 7, 1, false⟩, ⟨2331, 2363, 256, 39, 7, 1, false⟩,
   ⟨2363, 2395, 256, 39, 7, 1, false⟩, ⟨2395, 2427, 256, 39, 7, 1, false⟩,
   ⟨2427, 2459, 256, 39, 7, 1, false⟩, ⟨2459, 2491, 256, 39, 7, 1, false⟩,
   ⟨2491, 2523, 256, 39, 7, 1, false⟩, ⟨2523, 2555, 256, 39, 6, 1, false⟩,
   ⟨2555, 2587, 256, 39, 6, 1, false⟩, ⟨2587, 2651, 256, 38, 10, 1, false⟩,
   ⟨2651, 2715, 256, 38, 8, 1, false⟩, ⟨2715, 2779, 256, 38, 7, 1, false⟩,
   ⟨2779, 2843, 256, 38, 7, 1, false⟩, ⟨2843, 2907, 256, 37, 6, 1, false⟩]
def pcp068_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨2907, 2971, 256, 37, 6, 1, false⟩, ⟨2971, 3035, 256, 37, 6, 1, false⟩,
   ⟨3035, 3099, 256, 37, 5, 1, false⟩, ⟨3099, 3163, 256, 36, 5, 1, false⟩,
   ⟨3163, 3227, 256, 36, 5, 1, false⟩, ⟨3227, 3291, 256, 36, 5, 1, false⟩,
   ⟨3291, 3419, 256, 36, 8, 1, false⟩, ⟨3419, 3547, 256, 35, 6, 1, false⟩,
   ⟨3547, 3675, 256, 35, 6, 1, false⟩, ⟨3675, 3803, 256, 34, 5, 1, false⟩,
   ⟨3803, 3931, 256, 34, 5, 1, false⟩, ⟨3931, 4059, 256, 33, 5, 1, false⟩,
   ⟨4059, 4187, 256, 33, 7, 0, false⟩, ⟨4187, 4315, 256, 32, 6, 0, false⟩,
   ⟨4315, 4443, 256, 32, 5, 0, false⟩, ⟨4443, 4571, 256, 31, 5, 0, false⟩,
   ⟨4571, 4699, 256, 31, 5, 0, false⟩, ⟨4699, 4955, 256, 30, 6, 1, false⟩,
   ⟨4955, 5211, 256, 29, 7, 0, false⟩, ⟨5211, 5467, 256, 28, 6, 0, false⟩,
   ⟨5467, 5723, 256, 27, 5, 0, false⟩, ⟨5723, 5979, 256, 26, 5, 0, false⟩,
   ⟨5979, 6235, 256, 25, 5, 0, false⟩, ⟨6235, 6491, 256, 24, 4, 0, false⟩,
   ⟨6491, 6747, 256, 23, 4, 0, false⟩, ⟨6747, 7003, 256, 22, 4, 0, false⟩,
   ⟨7003, 7259, 256, 21, 4, 0, false⟩, ⟨7259, 7515, 256, 20, 4, 0, false⟩,
   ⟨7515, 8027, 256, 19, 6, 0, false⟩, ⟨8027, 8539, 256, 17, 5, 0, false⟩,
   ⟨8539, 9051, 256, 15, 5, 0, false⟩, ⟨9051, 9563, 256, 13, 5, 0, false⟩,
   ⟨9563, 10075, 256, 11, 5, 0, false⟩, ⟨10075, 10587, 256, 9, 4, 0, false⟩,
   ⟨10587, 11099, 256, 7, 4, 0, false⟩, ⟨11099, 11611, 256, 5, 4, 0, false⟩,
   ⟨11611, 12288, 256, 3, 3, 0, false⟩]
def pcp068_od3_s1_boxes : List OddFastBox :=
  pcp068_od3_s1_boxes_c0 ++ pcp068_od3_s1_boxes_c1
private theorem pcp068_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 3 48 1 12288 256
      2907 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 3 48 1 12288 256
      1205 256 (pcp068_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_59 <|
  hr
private theorem pcp068_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 3 48 1 12288 256
      2907 256 pcp068_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp068_od3_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp068_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp068_pPos pcp068_pNeg pcp068_pPosCol pcp068_pNegCol
      5170 5184 12495 12570 10000 3 48 1 12288 256
      1205 256 pcp068_od3_s1_boxes = true :=
  pcp068_od3_s1_ok_s0 <|
  pcp068_od3_s1_ok_last

theorem pcp068_od3_s1 :
    OnRect 5170 5184 12495 12570 10000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp068_alpha 48 1 3
        1205 256 12288 256) :=
  pcp068_oddSeg 3 1205 256 (by decide) 12288 256 (by decide)
    pcp068_od3_s1_boxes rfl pcp068_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
