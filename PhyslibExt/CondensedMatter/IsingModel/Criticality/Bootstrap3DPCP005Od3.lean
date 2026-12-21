/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP005Core

/-!
# Parent Odd Continuum Chunk 3 for `[1027/2000,103/200]x[123/100,31/25]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp005_od3_s0_0 :
    pcp005_odBoxOk 3
      ⟨64, 65, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_1 :
    pcp005_odBoxOk 3
      ⟨130, 131, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_2 :
    pcp005_odBoxOk 3
      ⟨131, 132, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_3 :
    pcp005_odBoxOk 3
      ⟨132, 133, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_4 :
    pcp005_odBoxOk 3
      ⟨133, 134, 32, 44, 15, 4, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_5 :
    pcp005_odBoxOk 3
      ⟨268, 269, 64, 44, 16, 4, true⟩ = true := by
  decide +kernel
theorem pcp005_od3_s0_6 :
    pcp005_odBoxOk 3
      ⟨1076, 1077, 256, 50, 16, 5, true⟩ = true := by
  decide +kernel
def pcp005_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 13, 4, true⟩, ⟨130, 131, 32, 44, 12, 1, true⟩,
   ⟨131, 132, 32, 44, 13, 1, true⟩, ⟨132, 133, 32, 44, 14, 1, true⟩,
   ⟨133, 134, 32, 44, 15, 4, true⟩, ⟨268, 269, 64, 44, 16, 4, true⟩,
   ⟨1076, 1077, 256, 50, 16, 5, true⟩]
theorem pcp005_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 1077 256 64 16 pcp005_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s0_6 <|
  checkOddSegFast_nil (by decide)

theorem pcp005_od3_s0 :
    OnRect 1027 1030 2460 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp005_alpha 48 1 3
        64 16 1077 256) :=
  pcp005_oddSeg 3 64 16 (by decide) 1077 256 (by decide)
    pcp005_od3_s0_boxes rfl pcp005_od3_s0_ok

theorem pcp005_od3_s1_0 :
    pcp005_odBoxOk 3
      ⟨1273, 1275, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_1 :
    pcp005_odBoxOk 3
      ⟨1275, 1279, 256, 44, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_2 :
    pcp005_odBoxOk 3
      ⟨1279, 1283, 256, 44, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_3 :
    pcp005_odBoxOk 3
      ⟨1283, 1291, 256, 43, 15, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_4 :
    pcp005_odBoxOk 3
      ⟨1291, 1299, 256, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_5 :
    pcp005_odBoxOk 3
      ⟨1299, 1307, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_6 :
    pcp005_odBoxOk 3
      ⟨1307, 1315, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_7 :
    pcp005_odBoxOk 3
      ⟨1315, 1323, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_8 :
    pcp005_odBoxOk 3
      ⟨1323, 1331, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_9 :
    pcp005_odBoxOk 3
      ⟨1331, 1339, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_10 :
    pcp005_odBoxOk 3
      ⟨1339, 1347, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_11 :
    pcp005_odBoxOk 3
      ⟨1347, 1363, 256, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_12 :
    pcp005_odBoxOk 3
      ⟨1363, 1379, 256, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_13 :
    pcp005_odBoxOk 3
      ⟨1379, 1395, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_14 :
    pcp005_odBoxOk 3
      ⟨1395, 1411, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_15 :
    pcp005_odBoxOk 3
      ⟨1411, 1427, 256, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_16 :
    pcp005_odBoxOk 3
      ⟨1427, 1443, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_17 :
    pcp005_odBoxOk 3
      ⟨1443, 1459, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_18 :
    pcp005_odBoxOk 3
      ⟨1459, 1475, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_19 :
    pcp005_odBoxOk 3
      ⟨1475, 1491, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_20 :
    pcp005_odBoxOk 3
      ⟨1491, 1507, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_21 :
    pcp005_odBoxOk 3
      ⟨1507, 1523, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_22 :
    pcp005_odBoxOk 3
      ⟨1523, 1539, 256, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_23 :
    pcp005_odBoxOk 3
      ⟨1539, 1555, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_24 :
    pcp005_odBoxOk 3
      ⟨1555, 1571, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_25 :
    pcp005_odBoxOk 3
      ⟨1571, 1587, 256, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_26 :
    pcp005_odBoxOk 3
      ⟨1587, 1603, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_27 :
    pcp005_odBoxOk 3
      ⟨1603, 1619, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_28 :
    pcp005_odBoxOk 3
      ⟨1619, 1635, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_29 :
    pcp005_odBoxOk 3
      ⟨1635, 1651, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_30 :
    pcp005_odBoxOk 3
      ⟨1651, 1667, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_31 :
    pcp005_odBoxOk 3
      ⟨1667, 1683, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_32 :
    pcp005_odBoxOk 3
      ⟨1683, 1699, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_33 :
    pcp005_odBoxOk 3
      ⟨1699, 1715, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_34 :
    pcp005_odBoxOk 3
      ⟨1715, 1731, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_35 :
    pcp005_odBoxOk 3
      ⟨1731, 1747, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_36 :
    pcp005_odBoxOk 3
      ⟨1747, 1763, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_37 :
    pcp005_odBoxOk 3
      ⟨1763, 1779, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_38 :
    pcp005_odBoxOk 3
      ⟨1779, 1795, 256, 42, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_39 :
    pcp005_odBoxOk 3
      ⟨1795, 1811, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_40 :
    pcp005_odBoxOk 3
      ⟨1811, 1827, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_41 :
    pcp005_odBoxOk 3
      ⟨1827, 1843, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_42 :
    pcp005_odBoxOk 3
      ⟨1843, 1859, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_43 :
    pcp005_odBoxOk 3
      ⟨1859, 1875, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_44 :
    pcp005_odBoxOk 3
      ⟨1875, 1891, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_45 :
    pcp005_odBoxOk 3
      ⟨1891, 1907, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_46 :
    pcp005_odBoxOk 3
      ⟨1907, 1923, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_47 :
    pcp005_odBoxOk 3
      ⟨1923, 1939, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_48 :
    pcp005_odBoxOk 3
      ⟨1939, 1955, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_49 :
    pcp005_odBoxOk 3
      ⟨1955, 1971, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_50 :
    pcp005_odBoxOk 3
      ⟨1971, 1987, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_51 :
    pcp005_odBoxOk 3
      ⟨1987, 2003, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_52 :
    pcp005_odBoxOk 3
      ⟨2003, 2019, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_53 :
    pcp005_odBoxOk 3
      ⟨2019, 2035, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_54 :
    pcp005_odBoxOk 3
      ⟨2035, 2051, 256, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_55 :
    pcp005_odBoxOk 3
      ⟨2051, 2067, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_56 :
    pcp005_odBoxOk 3
      ⟨2067, 2083, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_57 :
    pcp005_odBoxOk 3
      ⟨2083, 2099, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_58 :
    pcp005_odBoxOk 3
      ⟨2099, 2115, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_59 :
    pcp005_odBoxOk 3
      ⟨2115, 2131, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_60 :
    pcp005_odBoxOk 3
      ⟨2131, 2147, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_61 :
    pcp005_odBoxOk 3
      ⟨2147, 2163, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_62 :
    pcp005_odBoxOk 3
      ⟨2163, 2179, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_63 :
    pcp005_odBoxOk 3
      ⟨2179, 2195, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_64 :
    pcp005_odBoxOk 3
      ⟨2195, 2211, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_65 :
    pcp005_odBoxOk 3
      ⟨2211, 2227, 256, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_66 :
    pcp005_odBoxOk 3
      ⟨2227, 2259, 256, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_67 :
    pcp005_odBoxOk 3
      ⟨2259, 2291, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_68 :
    pcp005_odBoxOk 3
      ⟨2291, 2323, 256, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_69 :
    pcp005_odBoxOk 3
      ⟨2323, 2355, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_70 :
    pcp005_odBoxOk 3
      ⟨2355, 2387, 256, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_71 :
    pcp005_odBoxOk 3
      ⟨2387, 2419, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_72 :
    pcp005_odBoxOk 3
      ⟨2419, 2451, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_73 :
    pcp005_odBoxOk 3
      ⟨2451, 2483, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_74 :
    pcp005_odBoxOk 3
      ⟨2483, 2515, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_75 :
    pcp005_odBoxOk 3
      ⟨2515, 2547, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_76 :
    pcp005_odBoxOk 3
      ⟨2547, 2579, 256, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_77 :
    pcp005_odBoxOk 3
      ⟨2579, 2611, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_78 :
    pcp005_odBoxOk 3
      ⟨2611, 2643, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_79 :
    pcp005_odBoxOk 3
      ⟨2643, 2675, 256, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_80 :
    pcp005_odBoxOk 3
      ⟨2675, 2739, 256, 38, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_81 :
    pcp005_odBoxOk 3
      ⟨2739, 2803, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_82 :
    pcp005_odBoxOk 3
      ⟨2803, 2867, 256, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_83 :
    pcp005_odBoxOk 3
      ⟨2867, 2931, 256, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_84 :
    pcp005_odBoxOk 3
      ⟨2931, 2995, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_85 :
    pcp005_odBoxOk 3
      ⟨2995, 3059, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_86 :
    pcp005_odBoxOk 3
      ⟨3059, 3123, 256, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_87 :
    pcp005_odBoxOk 3
      ⟨3123, 3187, 256, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_88 :
    pcp005_odBoxOk 3
      ⟨3187, 3251, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_89 :
    pcp005_odBoxOk 3
      ⟨3251, 3315, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_90 :
    pcp005_odBoxOk 3
      ⟨3315, 3379, 256, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_91 :
    pcp005_odBoxOk 3
      ⟨3379, 3443, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_92 :
    pcp005_odBoxOk 3
      ⟨3443, 3507, 256, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_93 :
    pcp005_odBoxOk 3
      ⟨3507, 3635, 256, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_94 :
    pcp005_odBoxOk 3
      ⟨3635, 3763, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_95 :
    pcp005_odBoxOk 3
      ⟨3763, 3891, 256, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_96 :
    pcp005_odBoxOk 3
      ⟨3891, 4019, 256, 33, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_97 :
    pcp005_odBoxOk 3
      ⟨4019, 4147, 256, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_98 :
    pcp005_odBoxOk 3
      ⟨4147, 4275, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_99 :
    pcp005_odBoxOk 3
      ⟨4275, 4403, 256, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_100 :
    pcp005_odBoxOk 3
      ⟨4403, 4531, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_101 :
    pcp005_odBoxOk 3
      ⟨4531, 4659, 256, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_102 :
    pcp005_odBoxOk 3
      ⟨4659, 4787, 256, 30, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_103 :
    pcp005_odBoxOk 3
      ⟨4787, 4915, 256, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_104 :
    pcp005_odBoxOk 3
      ⟨4915, 5043, 256, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_105 :
    pcp005_odBoxOk 3
      ⟨5043, 5299, 256, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_106 :
    pcp005_odBoxOk 3
      ⟨5299, 5555, 256, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_107 :
    pcp005_odBoxOk 3
      ⟨5555, 5811, 256, 27, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_108 :
    pcp005_odBoxOk 3
      ⟨5811, 6067, 256, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_109 :
    pcp005_odBoxOk 3
      ⟨6067, 6323, 256, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_110 :
    pcp005_odBoxOk 3
      ⟨6323, 6579, 256, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_111 :
    pcp005_odBoxOk 3
      ⟨6579, 6835, 256, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_112 :
    pcp005_odBoxOk 3
      ⟨6835, 7091, 256, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_113 :
    pcp005_odBoxOk 3
      ⟨7091, 7347, 256, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_114 :
    pcp005_odBoxOk 3
      ⟨7347, 7603, 256, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_115 :
    pcp005_odBoxOk 3
      ⟨7603, 7859, 256, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_116 :
    pcp005_odBoxOk 3
      ⟨7859, 8115, 256, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_117 :
    pcp005_odBoxOk 3
      ⟨8115, 8371, 256, 17, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_118 :
    pcp005_odBoxOk 3
      ⟨8371, 8883, 256, 16, 12, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_119 :
    pcp005_odBoxOk 3
      ⟨8883, 9395, 256, 14, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_120 :
    pcp005_odBoxOk 3
      ⟨9395, 9907, 256, 12, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_121 :
    pcp005_odBoxOk 3
      ⟨9907, 10419, 256, 10, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_122 :
    pcp005_odBoxOk 3
      ⟨10419, 10931, 256, 8, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_123 :
    pcp005_odBoxOk 3
      ⟨10931, 11443, 256, 6, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_124 :
    pcp005_odBoxOk 3
      ⟨22886, 23731, 512, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp005_od3_s1_125 :
    pcp005_odBoxOk 3
      ⟨23731, 24576, 512, 2, 2, 0, false⟩ = true := by
  decide +kernel
def pcp005_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨1273, 1275, 256, 44, 14, 1, false⟩, ⟨1275, 1279, 256, 44, 14, 1, false⟩,
   ⟨1279, 1283, 256, 44, 13, 1, false⟩, ⟨1283, 1291, 256, 43, 15, 1, false⟩,
   ⟨1291, 1299, 256, 43, 13, 1, false⟩, ⟨1299, 1307, 256, 43, 12, 1, false⟩,
   ⟨1307, 1315, 256, 43, 12, 1, false⟩, ⟨1315, 1323, 256, 43, 11, 1, false⟩,
   ⟨1323, 1331, 256, 43, 11, 1, false⟩, ⟨1331, 1339, 256, 43, 11, 1, false⟩,
   ⟨1339, 1347, 256, 43, 11, 1, false⟩, ⟨1347, 1363, 256, 43, 14, 1, false⟩,
   ⟨1363, 1379, 256, 43, 12, 1, false⟩, ⟨1379, 1395, 256, 43, 11, 1, false⟩,
   ⟨1395, 1411, 256, 43, 11, 1, false⟩, ⟨1411, 1427, 256, 43, 11, 1, false⟩,
   ⟨1427, 1443, 256, 43, 10, 1, false⟩, ⟨1443, 1459, 256, 43, 10, 1, false⟩,
   ⟨1459, 1475, 256, 43, 10, 1, false⟩, ⟨1475, 1491, 256, 43, 10, 1, false⟩,
   ⟨1491, 1507, 256, 43, 10, 1, false⟩, ⟨1507, 1523, 256, 43, 10, 1, false⟩,
   ⟨1523, 1539, 256, 43, 10, 1, false⟩, ⟨1539, 1555, 256, 42, 10, 1, false⟩,
   ⟨1555, 1571, 256, 42, 10, 1, false⟩, ⟨1571, 1587, 256, 42, 10, 1, false⟩,
   ⟨1587, 1603, 256, 42, 9, 1, false⟩, ⟨1603, 1619, 256, 42, 9, 1, false⟩,
   ⟨1619, 1635, 256, 42, 9, 1, false⟩, ⟨1635, 1651, 256, 42, 9, 1, false⟩,
   ⟨1651, 1667, 256, 42, 9, 1, false⟩, ⟨1667, 1683, 256, 42, 9, 1, false⟩,
   ⟨1683, 1699, 256, 42, 9, 1, false⟩, ⟨1699, 1715, 256, 42, 9, 1, false⟩,
   ⟨1715, 1731, 256, 42, 9, 1, false⟩, ⟨1731, 1747, 256, 42, 9, 1, false⟩,
   ⟨1747, 1763, 256, 42, 9, 1, false⟩, ⟨1763, 1779, 256, 42, 9, 1, false⟩,
   ⟨1779, 1795, 256, 42, 9, 1, false⟩, ⟨1795, 1811, 256, 41, 9, 1, false⟩,
   ⟨1811, 1827, 256, 41, 9, 1, false⟩, ⟨1827, 1843, 256, 41, 9, 1, false⟩,
   ⟨1843, 1859, 256, 41, 9, 1, false⟩, ⟨1859, 1875, 256, 41, 9, 1, false⟩,
   ⟨1875, 1891, 256, 41, 9, 1, false⟩, ⟨1891, 1907, 256, 41, 9, 1, false⟩,
   ⟨1907, 1923, 256, 41, 9, 1, false⟩, ⟨1923, 1939, 256, 41, 9, 1, false⟩,
   ⟨1939, 1955, 256, 41, 9, 1, false⟩, ⟨1955, 1971, 256, 41, 9, 1, false⟩,
   ⟨1971, 1987, 256, 41, 9, 1, false⟩, ⟨1987, 2003, 256, 41, 9, 1, false⟩,
   ⟨2003, 2019, 256, 41, 9, 1, false⟩, ⟨2019, 2035, 256, 41, 9, 1, false⟩,
   ⟨2035, 2051, 256, 41, 9, 1, false⟩, ⟨2051, 2067, 256, 40, 9, 1, false⟩,
   ⟨2067, 2083, 256, 40, 9, 1, false⟩, ⟨2083, 2099, 256, 40, 9, 1, false⟩,
   ⟨2099, 2115, 256, 40, 8, 1, false⟩, ⟨2115, 2131, 256, 40, 8, 1, false⟩]
def pcp005_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨2131, 2147, 256, 40, 8, 1, false⟩, ⟨2147, 2163, 256, 40, 8, 1, false⟩,
   ⟨2163, 2179, 256, 40, 8, 1, false⟩, ⟨2179, 2195, 256, 40, 8, 1, false⟩,
   ⟨2195, 2211, 256, 40, 8, 1, false⟩, ⟨2211, 2227, 256, 40, 8, 1, false⟩,
   ⟨2227, 2259, 256, 40, 10, 1, false⟩, ⟨2259, 2291, 256, 40, 9, 1, false⟩,
   ⟨2291, 2323, 256, 40, 9, 1, false⟩, ⟨2323, 2355, 256, 39, 8, 1, false⟩,
   ⟨2355, 2387, 256, 39, 8, 1, false⟩, ⟨2387, 2419, 256, 39, 7, 1, false⟩,
   ⟨2419, 2451, 256, 39, 7, 1, false⟩, ⟨2451, 2483, 256, 39, 7, 1, false⟩,
   ⟨2483, 2515, 256, 39, 7, 1, false⟩, ⟨2515, 2547, 256, 39, 7, 1, false⟩,
   ⟨2547, 2579, 256, 39, 7, 1, false⟩, ⟨2579, 2611, 256, 38, 6, 1, false⟩,
   ⟨2611, 2643, 256, 38, 6, 1, false⟩, ⟨2643, 2675, 256, 38, 6, 1, false⟩,
   ⟨2675, 2739, 256, 38, 9, 1, false⟩, ⟨2739, 2803, 256, 38, 7, 1, false⟩,
   ⟨2803, 2867, 256, 38, 7, 1, false⟩, ⟨2867, 2931, 256, 37, 7, 1, false⟩,
   ⟨2931, 2995, 256, 37, 6, 1, false⟩, ⟨2995, 3059, 256, 37, 6, 1, false⟩,
   ⟨3059, 3123, 256, 37, 6, 1, false⟩, ⟨3123, 3187, 256, 36, 6, 1, false⟩,
   ⟨3187, 3251, 256, 36, 5, 1, false⟩, ⟨3251, 3315, 256, 36, 5, 1, false⟩,
   ⟨3315, 3379, 256, 36, 5, 1, false⟩, ⟨3379, 3443, 256, 35, 5, 1, false⟩,
   ⟨3443, 3507, 256, 35, 5, 1, false⟩, ⟨3507, 3635, 256, 35, 7, 1, false⟩,
   ⟨3635, 3763, 256, 34, 6, 1, false⟩, ⟨3763, 3891, 256, 34, 6, 1, false⟩,
   ⟨3891, 4019, 256, 33, 6, 1, false⟩, ⟨4019, 4147, 256, 33, 5, 1, false⟩,
   ⟨4147, 4275, 256, 32, 5, 1, false⟩, ⟨4275, 4403, 256, 32, 5, 1, false⟩,
   ⟨4403, 4531, 256, 31, 5, 1, false⟩, ⟨4531, 4659, 256, 31, 5, 1, false⟩,
   ⟨4659, 4787, 256, 30, 7, 0, false⟩, ⟨4787, 4915, 256, 30, 6, 0, false⟩,
   ⟨4915, 5043, 256, 29, 5, 0, false⟩, ⟨5043, 5299, 256, 29, 7, 1, false⟩,
   ⟨5299, 5555, 256, 28, 6, 1, false⟩, ⟨5555, 5811, 256, 27, 5, 1, false⟩,
   ⟨5811, 6067, 256, 26, 6, 0, false⟩, ⟨6067, 6323, 256, 25, 5, 0, false⟩,
   ⟨6323, 6579, 256, 24, 5, 0, false⟩, ⟨6579, 6835, 256, 23, 5, 0, false⟩,
   ⟨6835, 7091, 256, 22, 5, 0, false⟩, ⟨7091, 7347, 256, 21, 4, 0, false⟩,
   ⟨7347, 7603, 256, 20, 4, 0, false⟩, ⟨7603, 7859, 256, 19, 4, 0, false⟩,
   ⟨7859, 8115, 256, 18, 4, 0, false⟩, ⟨8115, 8371, 256, 17, 4, 0, false⟩,
   ⟨8371, 8883, 256, 16, 12, 0, false⟩, ⟨8883, 9395, 256, 14, 6, 0, false⟩]
def pcp005_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨9395, 9907, 256, 12, 5, 0, false⟩, ⟨9907, 10419, 256, 10, 5, 0, false⟩,
   ⟨10419, 10931, 256, 8, 5, 0, false⟩, ⟨10931, 11443, 256, 6, 4, 0, false⟩,
   ⟨22886, 23731, 512, 4, 4, 0, false⟩, ⟨23731, 24576, 512, 2, 2, 0, false⟩]
def pcp005_od3_s1_boxes : List OddFastBox :=
  pcp005_od3_s1_boxes_c0 ++ pcp005_od3_s1_boxes_c1 ++ pcp005_od3_s1_boxes_c2
private theorem pcp005_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      2131 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      1273 256 (pcp005_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_59 <|
  hr
private theorem pcp005_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      9395 256 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      2131 256 (pcp005_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_119 <|
  hr
private theorem pcp005_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      9395 256 pcp005_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp005_od3_s1_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp005_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp005_pPos pcp005_pNeg pcp005_pPosCol pcp005_pNegCol
      1027 1030 2460 2480 2000 3 48 1 24576 512
      1273 256 pcp005_od3_s1_boxes = true :=
  pcp005_od3_s1_ok_s0 <|
  pcp005_od3_s1_ok_s1 <|
  pcp005_od3_s1_ok_last

theorem pcp005_od3_s1 :
    OnRect 1027 1030 2460 2480 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp005_alpha 48 1 3
        1273 256 24576 512) :=
  pcp005_oddSeg 3 1273 256 (by decide) 24576 512 (by decide)
    pcp005_od3_s1_boxes rfl pcp005_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
