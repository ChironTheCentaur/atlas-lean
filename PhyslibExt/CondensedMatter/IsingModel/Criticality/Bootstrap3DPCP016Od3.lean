/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP016Core

/-!
# Parent Odd Continuum Chunk 3 for `[103/200,517/1000]x[7/5,701/500]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp016_od3_s0_0 :
    pcp016_odBoxOk 3
      ⟨257, 259, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_1 :
    pcp016_odBoxOk 3
      ⟨259, 261, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_2 :
    pcp016_odBoxOk 3
      ⟨261, 265, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_3 :
    pcp016_odBoxOk 3
      ⟨265, 269, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_4 :
    pcp016_odBoxOk 3
      ⟨269, 273, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_5 :
    pcp016_odBoxOk 3
      ⟨273, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_6 :
    pcp016_odBoxOk 3
      ⟨277, 281, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_7 :
    pcp016_odBoxOk 3
      ⟨281, 283, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_8 :
    pcp016_odBoxOk 3
      ⟨283, 285, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_9 :
    pcp016_odBoxOk 3
      ⟨285, 287, 64, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_10 :
    pcp016_odBoxOk 3
      ⟨287, 289, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_11 :
    pcp016_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_12 :
    pcp016_odBoxOk 3
      ⟨290, 291, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_13 :
    pcp016_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_14 :
    pcp016_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_15 :
    pcp016_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_16 :
    pcp016_odBoxOk 3
      ⟨587, 588, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_17 :
    pcp016_odBoxOk 3
      ⟨588, 589, 128, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_18 :
    pcp016_odBoxOk 3
      ⟨589, 590, 128, 44, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s0_19 :
    pcp016_odBoxOk 3
      ⟨1180, 1181, 256, 50, 19, 2, false⟩ = true := by
  decide +kernel
def pcp016_od3_s0_boxes : List OddFastBox :=
  [⟨257, 259, 64, 44, 13, 1, true⟩, ⟨259, 261, 64, 44, 12, 1, true⟩,
   ⟨261, 265, 64, 44, 14, 1, true⟩, ⟨265, 269, 64, 44, 13, 1, true⟩,
   ⟨269, 273, 64, 44, 12, 1, true⟩, ⟨273, 277, 64, 44, 13, 1, true⟩,
   ⟨277, 281, 64, 44, 16, 1, true⟩, ⟨281, 283, 64, 44, 12, 1, true⟩,
   ⟨283, 285, 64, 44, 12, 1, true⟩, ⟨285, 287, 64, 44, 12, 1, true⟩,
   ⟨287, 289, 64, 44, 13, 1, true⟩, ⟨289, 290, 64, 44, 13, 1, false⟩,
   ⟨290, 291, 64, 44, 13, 1, false⟩, ⟨291, 292, 64, 44, 14, 1, false⟩,
   ⟨292, 293, 64, 44, 15, 1, false⟩, ⟨586, 587, 128, 44, 13, 1, false⟩,
   ⟨587, 588, 128, 44, 14, 1, false⟩, ⟨588, 589, 128, 44, 15, 1, false⟩,
   ⟨589, 590, 128, 44, 18, 1, false⟩, ⟨1180, 1181, 256, 50, 19, 2, false⟩]
theorem pcp016_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 3 48 1 1181 256 257 64 pcp016_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s0_19 <|
  checkOddSegFast_nil (by decide)

theorem pcp016_od3_s0 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 3
        257 64 1181 256) :=
  pcp016_oddSeg 3 257 64 (by decide) 1181 256 (by decide)
    pcp016_od3_s0_boxes rfl pcp016_od3_s0_ok

theorem pcp016_od3_s1_0 :
    pcp016_odBoxOk 3
      ⟨1209, 1211, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_1 :
    pcp016_odBoxOk 3
      ⟨1211, 1215, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_2 :
    pcp016_odBoxOk 3
      ⟨1215, 1219, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_3 :
    pcp016_odBoxOk 3
      ⟨1219, 1223, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_4 :
    pcp016_odBoxOk 3
      ⟨1223, 1227, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_5 :
    pcp016_odBoxOk 3
      ⟨1227, 1235, 256, 44, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_6 :
    pcp016_odBoxOk 3
      ⟨1235, 1243, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_7 :
    pcp016_odBoxOk 3
      ⟨1243, 1251, 256, 44, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_8 :
    pcp016_odBoxOk 3
      ⟨1251, 1259, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_9 :
    pcp016_odBoxOk 3
      ⟨1259, 1267, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_10 :
    pcp016_odBoxOk 3
      ⟨1267, 1275, 256, 44, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_11 :
    pcp016_odBoxOk 3
      ⟨1275, 1291, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_12 :
    pcp016_odBoxOk 3
      ⟨1291, 1307, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_13 :
    pcp016_odBoxOk 3
      ⟨1307, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_14 :
    pcp016_odBoxOk 3
      ⟨1323, 1339, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_15 :
    pcp016_odBoxOk 3
      ⟨1339, 1355, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_16 :
    pcp016_odBoxOk 3
      ⟨1355, 1371, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_17 :
    pcp016_odBoxOk 3
      ⟨1371, 1387, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_18 :
    pcp016_odBoxOk 3
      ⟨1387, 1403, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_19 :
    pcp016_odBoxOk 3
      ⟨1403, 1435, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_20 :
    pcp016_odBoxOk 3
      ⟨1435, 1467, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_21 :
    pcp016_odBoxOk 3
      ⟨1467, 1499, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_22 :
    pcp016_odBoxOk 3
      ⟨1499, 1531, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_23 :
    pcp016_odBoxOk 3
      ⟨1531, 1563, 256, 43, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_24 :
    pcp016_odBoxOk 3
      ⟨1563, 1595, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_25 :
    pcp016_odBoxOk 3
      ⟨1595, 1627, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_26 :
    pcp016_odBoxOk 3
      ⟨1627, 1659, 256, 42, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_27 :
    pcp016_odBoxOk 3
      ⟨1659, 1691, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_28 :
    pcp016_odBoxOk 3
      ⟨1691, 1723, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_29 :
    pcp016_odBoxOk 3
      ⟨1723, 1755, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_30 :
    pcp016_odBoxOk 3
      ⟨1755, 1787, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_31 :
    pcp016_odBoxOk 3
      ⟨1787, 1819, 256, 42, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_32 :
    pcp016_odBoxOk 3
      ⟨1819, 1851, 256, 41, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_33 :
    pcp016_odBoxOk 3
      ⟨1851, 1915, 256, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_34 :
    pcp016_odBoxOk 3
      ⟨1915, 1979, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_35 :
    pcp016_odBoxOk 3
      ⟨1979, 2043, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_36 :
    pcp016_odBoxOk 3
      ⟨2043, 2107, 256, 41, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_37 :
    pcp016_odBoxOk 3
      ⟨2107, 2171, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_38 :
    pcp016_odBoxOk 3
      ⟨2171, 2235, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_39 :
    pcp016_odBoxOk 3
      ⟨2235, 2299, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_40 :
    pcp016_odBoxOk 3
      ⟨2299, 2363, 256, 40, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_41 :
    pcp016_odBoxOk 3
      ⟨2363, 2427, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_42 :
    pcp016_odBoxOk 3
      ⟨2427, 2491, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_43 :
    pcp016_odBoxOk 3
      ⟨2491, 2555, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_44 :
    pcp016_odBoxOk 3
      ⟨2555, 2619, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_45 :
    pcp016_odBoxOk 3
      ⟨2619, 2683, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_46 :
    pcp016_odBoxOk 3
      ⟨2683, 2747, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_47 :
    pcp016_odBoxOk 3
      ⟨2747, 2811, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_48 :
    pcp016_odBoxOk 3
      ⟨2811, 2875, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_49 :
    pcp016_odBoxOk 3
      ⟨2875, 2939, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_50 :
    pcp016_odBoxOk 3
      ⟨2939, 3003, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_51 :
    pcp016_odBoxOk 3
      ⟨3003, 3067, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_52 :
    pcp016_odBoxOk 3
      ⟨3067, 3131, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_53 :
    pcp016_odBoxOk 3
      ⟨3131, 3195, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_54 :
    pcp016_odBoxOk 3
      ⟨3195, 3259, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_55 :
    pcp016_odBoxOk 3
      ⟨3259, 3323, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_56 :
    pcp016_odBoxOk 3
      ⟨3323, 3387, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_57 :
    pcp016_odBoxOk 3
      ⟨3387, 3451, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_58 :
    pcp016_odBoxOk 3
      ⟨3451, 3515, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_59 :
    pcp016_odBoxOk 3
      ⟨3515, 3579, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_60 :
    pcp016_odBoxOk 3
      ⟨3579, 3643, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_61 :
    pcp016_odBoxOk 3
      ⟨3643, 3707, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_62 :
    pcp016_odBoxOk 3
      ⟨3707, 3771, 256, 34, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_63 :
    pcp016_odBoxOk 3
      ⟨3771, 3899, 256, 34, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_64 :
    pcp016_odBoxOk 3
      ⟨3899, 4027, 256, 33, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_65 :
    pcp016_odBoxOk 3
      ⟨4027, 4155, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_66 :
    pcp016_odBoxOk 3
      ⟨4155, 4283, 256, 32, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_67 :
    pcp016_odBoxOk 3
      ⟨4283, 4411, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_68 :
    pcp016_odBoxOk 3
      ⟨4411, 4539, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_69 :
    pcp016_odBoxOk 3
      ⟨4539, 4667, 256, 31, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_70 :
    pcp016_odBoxOk 3
      ⟨4667, 4795, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_71 :
    pcp016_odBoxOk 3
      ⟨4795, 4923, 256, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_72 :
    pcp016_odBoxOk 3
      ⟨4923, 5051, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_73 :
    pcp016_odBoxOk 3
      ⟨5051, 5179, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_74 :
    pcp016_odBoxOk 3
      ⟨5179, 5307, 256, 28, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_75 :
    pcp016_odBoxOk 3
      ⟨5307, 5435, 256, 28, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_76 :
    pcp016_odBoxOk 3
      ⟨5435, 5563, 256, 27, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_77 :
    pcp016_odBoxOk 3
      ⟨5563, 5819, 256, 27, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_78 :
    pcp016_odBoxOk 3
      ⟨5819, 6075, 256, 26, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_79 :
    pcp016_odBoxOk 3
      ⟨6075, 6331, 256, 25, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_80 :
    pcp016_odBoxOk 3
      ⟨6331, 6587, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_81 :
    pcp016_odBoxOk 3
      ⟨6587, 6843, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_82 :
    pcp016_odBoxOk 3
      ⟨6843, 7099, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_83 :
    pcp016_odBoxOk 3
      ⟨7099, 7355, 256, 21, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_84 :
    pcp016_odBoxOk 3
      ⟨7355, 7611, 256, 20, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_85 :
    pcp016_odBoxOk 3
      ⟨7611, 7867, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_86 :
    pcp016_odBoxOk 3
      ⟨7867, 8123, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_87 :
    pcp016_odBoxOk 3
      ⟨8123, 8379, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_88 :
    pcp016_odBoxOk 3
      ⟨8379, 8635, 256, 16, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_89 :
    pcp016_odBoxOk 3
      ⟨8635, 8891, 256, 15, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_90 :
    pcp016_odBoxOk 3
      ⟨8891, 9147, 256, 14, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_91 :
    pcp016_odBoxOk 3
      ⟨9147, 9659, 256, 13, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_92 :
    pcp016_odBoxOk 3
      ⟨9659, 10171, 256, 11, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_93 :
    pcp016_odBoxOk 3
      ⟨10171, 10683, 256, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_94 :
    pcp016_odBoxOk 3
      ⟨10683, 11195, 256, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_95 :
    pcp016_odBoxOk 3
      ⟨11195, 11707, 256, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp016_od3_s1_96 :
    pcp016_odBoxOk 3
      ⟨11707, 12288, 256, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp016_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1209, 1211, 256, 44, 14, 1, false⟩, ⟨1211, 1215, 256, 44, 15, 1, false⟩,
   ⟨1215, 1219, 256, 44, 14, 1, false⟩, ⟨1219, 1223, 256, 44, 13, 1, false⟩,
   ⟨1223, 1227, 256, 44, 12, 1, false⟩, ⟨1227, 1235, 256, 44, 15, 1, false⟩,
   ⟨1235, 1243, 256, 44, 13, 1, false⟩, ⟨1243, 1251, 256, 44, 12, 1, false⟩,
   ⟨1251, 1259, 256, 44, 11, 1, false⟩, ⟨1259, 1267, 256, 44, 11, 1, false⟩,
   ⟨1267, 1275, 256, 44, 11, 1, false⟩, ⟨1275, 1291, 256, 44, 13, 1, false⟩,
   ⟨1291, 1307, 256, 43, 11, 1, false⟩, ⟨1307, 1323, 256, 43, 11, 1, false⟩,
   ⟨1323, 1339, 256, 43, 10, 1, false⟩, ⟨1339, 1355, 256, 43, 10, 1, false⟩,
   ⟨1355, 1371, 256, 43, 9, 1, false⟩, ⟨1371, 1387, 256, 43, 9, 1, false⟩,
   ⟨1387, 1403, 256, 43, 9, 1, false⟩, ⟨1403, 1435, 256, 43, 11, 1, false⟩,
   ⟨1435, 1467, 256, 43, 10, 1, false⟩, ⟨1467, 1499, 256, 43, 9, 1, false⟩,
   ⟨1499, 1531, 256, 43, 9, 1, false⟩, ⟨1531, 1563, 256, 43, 9, 1, false⟩,
   ⟨1563, 1595, 256, 42, 8, 1, false⟩, ⟨1595, 1627, 256, 42, 8, 1, false⟩,
   ⟨1627, 1659, 256, 42, 8, 1, false⟩, ⟨1659, 1691, 256, 42, 7, 1, false⟩,
   ⟨1691, 1723, 256, 42, 7, 1, false⟩, ⟨1723, 1755, 256, 42, 7, 1, false⟩,
   ⟨1755, 1787, 256, 42, 7, 1, false⟩, ⟨1787, 1819, 256, 42, 7, 1, false⟩,
   ⟨1819, 1851, 256, 41, 7, 1, false⟩, ⟨1851, 1915, 256, 41, 10, 1, false⟩,
   ⟨1915, 1979, 256, 41, 9, 1, false⟩, ⟨1979, 2043, 256, 41, 9, 1, false⟩,
   ⟨2043, 2107, 256, 41, 8, 1, false⟩, ⟨2107, 2171, 256, 40, 8, 1, false⟩,
   ⟨2171, 2235, 256, 40, 7, 1, false⟩, ⟨2235, 2299, 256, 40, 7, 1, false⟩,
   ⟨2299, 2363, 256, 40, 7, 1, false⟩, ⟨2363, 2427, 256, 39, 7, 1, false⟩,
   ⟨2427, 2491, 256, 39, 7, 1, false⟩, ⟨2491, 2555, 256, 39, 7, 1, false⟩,
   ⟨2555, 2619, 256, 39, 7, 1, false⟩, ⟨2619, 2683, 256, 38, 7, 1, false⟩,
   ⟨2683, 2747, 256, 38, 7, 1, false⟩, ⟨2747, 2811, 256, 38, 7, 1, false⟩,
   ⟨2811, 2875, 256, 38, 6, 1, false⟩, ⟨2875, 2939, 256, 37, 6, 1, false⟩,
   ⟨2939, 3003, 256, 37, 6, 1, false⟩, ⟨3003, 3067, 256, 37, 6, 1, false⟩,
   ⟨3067, 3131, 256, 37, 6, 1, false⟩, ⟨3131, 3195, 256, 36, 6, 1, false⟩,
   ⟨3195, 3259, 256, 36, 6, 1, false⟩, ⟨3259, 3323, 256, 36, 5, 1, false⟩,
   ⟨3323, 3387, 256, 36, 5, 1, false⟩, ⟨3387, 3451, 256, 35, 5, 1, false⟩,
   ⟨3451, 3515, 256, 35, 5, 1, false⟩, ⟨3515, 3579, 256, 35, 5, 1, false⟩]
def pcp016_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨3579, 3643, 256, 35, 5, 1, false⟩, ⟨3643, 3707, 256, 34, 5, 1, false⟩,
   ⟨3707, 3771, 256, 34, 5, 1, false⟩, ⟨3771, 3899, 256, 34, 8, 1, false⟩,
   ⟨3899, 4027, 256, 33, 7, 1, false⟩, ⟨4027, 4155, 256, 33, 6, 1, false⟩,
   ⟨4155, 4283, 256, 32, 6, 1, false⟩, ⟨4283, 4411, 256, 32, 5, 1, false⟩,
   ⟨4411, 4539, 256, 31, 6, 0, false⟩, ⟨4539, 4667, 256, 31, 6, 0, false⟩,
   ⟨4667, 4795, 256, 30, 5, 0, false⟩, ⟨4795, 4923, 256, 30, 5, 0, false⟩,
   ⟨4923, 5051, 256, 29, 5, 0, false⟩, ⟨5051, 5179, 256, 29, 5, 0, false⟩,
   ⟨5179, 5307, 256, 28, 5, 0, false⟩, ⟨5307, 5435, 256, 28, 4, 0, false⟩,
   ⟨5435, 5563, 256, 27, 4, 0, false⟩, ⟨5563, 5819, 256, 27, 8, 1, false⟩,
   ⟨5819, 6075, 256, 26, 7, 0, false⟩, ⟨6075, 6331, 256, 25, 6, 0, false⟩,
   ⟨6331, 6587, 256, 24, 5, 0, false⟩, ⟨6587, 6843, 256, 23, 5, 0, false⟩,
   ⟨6843, 7099, 256, 22, 5, 0, false⟩, ⟨7099, 7355, 256, 21, 5, 0, false⟩,
   ⟨7355, 7611, 256, 20, 5, 0, false⟩, ⟨7611, 7867, 256, 19, 4, 0, false⟩,
   ⟨7867, 8123, 256, 18, 4, 0, false⟩, ⟨8123, 8379, 256, 17, 4, 0, false⟩,
   ⟨8379, 8635, 256, 16, 4, 0, false⟩, ⟨8635, 8891, 256, 15, 4, 0, false⟩,
   ⟨8891, 9147, 256, 14, 4, 0, false⟩, ⟨9147, 9659, 256, 13, 7, 0, false⟩,
   ⟨9659, 10171, 256, 11, 6, 0, false⟩, ⟨10171, 10683, 256, 9, 5, 0, false⟩,
   ⟨10683, 11195, 256, 7, 5, 0, false⟩, ⟨11195, 11707, 256, 5, 4, 0, false⟩,
   ⟨11707, 12288, 256, 3, 3, 0, false⟩]
def pcp016_od3_s1_boxes : List OddFastBox :=
  pcp016_od3_s1_boxes_c0 ++ pcp016_od3_s1_boxes_c1
private theorem pcp016_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 3 48 1 12288 256
      3579 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 3 48 1 12288 256
      1209 256 (pcp016_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_59 <|
  hr
private theorem pcp016_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 3 48 1 12288 256
      3579 256 pcp016_od3_s1_boxes_c1 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp016_od3_s1_96 <|
  checkOddSegFast_nil (by decide)
theorem pcp016_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp016_pPos pcp016_pNeg pcp016_pPosCol pcp016_pNegCol
      515 517 1400 1402 1000 3 48 1 12288 256
      1209 256 pcp016_od3_s1_boxes = true :=
  pcp016_od3_s1_ok_s0 <|
  pcp016_od3_s1_ok_last

theorem pcp016_od3_s1 :
    OnRect 515 517 1400 1402 1000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp016_alpha 48 1 3
        1209 256 12288 256) :=
  pcp016_oddSeg 3 1209 256 (by decide) 12288 256 (by decide)
    pcp016_od3_s1_boxes rfl pcp016_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
