/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DPCP119Core

/-!
# Parent Odd Continuum Chunk 3 for `[64/125,1027/2000]x[6/5,121/100]`
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

theorem pcp119_od3_s0_0 :
    pcp119_odBoxOk 3
      ⟨64, 65, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_1 :
    pcp119_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_2 :
    pcp119_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_3 :
    pcp119_odBoxOk 3
      ⟨133, 134, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_4 :
    pcp119_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_5 :
    pcp119_odBoxOk 3
      ⟨270, 271, 64, 44, 13, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_6 :
    pcp119_odBoxOk 3
      ⟨542, 543, 128, 44, 14, 4, true⟩ = true := by
  decide +kernel
theorem pcp119_od3_s0_7 :
    pcp119_odBoxOk 3
      ⟨543, 544, 128, 44, 18, 5, true⟩ = true := by
  decide +kernel
def pcp119_od3_s0_boxes : List OddFastBox :=
  [⟨64, 65, 16, 44, 14, 1, true⟩, ⟨65, 66, 16, 44, 13, 4, true⟩, ⟨132, 133, 32, 44, 12, 1, true⟩,
   ⟨133, 134, 32, 44, 13, 1, true⟩, ⟨134, 135, 32, 44, 13, 4, true⟩,
   ⟨270, 271, 64, 44, 13, 4, true⟩, ⟨542, 543, 128, 44, 14, 4, true⟩,
   ⟨543, 544, 128, 44, 18, 5, true⟩]
theorem pcp119_od3_s0_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 544 128 64 16 pcp119_od3_s0_boxes = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s0_7 <|
  checkOddSegFast_nil (by decide)

theorem pcp119_od3_s0 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 3
        64 16 544 128) :=
  pcp119_oddSeg 3 64 16 (by decide) 544 128 (by decide)
    pcp119_od3_s0_boxes rfl pcp119_od3_s0_ok

theorem pcp119_od3_s1_0 :
    pcp119_odBoxOk 3
      ⟨638, 639, 128, 44, 18, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_1 :
    pcp119_odBoxOk 3
      ⟨639, 641, 128, 44, 16, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_2 :
    pcp119_odBoxOk 3
      ⟨641, 643, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_3 :
    pcp119_odBoxOk 3
      ⟨643, 645, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_4 :
    pcp119_odBoxOk 3
      ⟨645, 649, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_5 :
    pcp119_odBoxOk 3
      ⟨649, 653, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_6 :
    pcp119_odBoxOk 3
      ⟨653, 657, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_7 :
    pcp119_odBoxOk 3
      ⟨657, 661, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_8 :
    pcp119_odBoxOk 3
      ⟨661, 665, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_9 :
    pcp119_odBoxOk 3
      ⟨665, 669, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_10 :
    pcp119_odBoxOk 3
      ⟨669, 673, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_11 :
    pcp119_odBoxOk 3
      ⟨673, 677, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_12 :
    pcp119_odBoxOk 3
      ⟨677, 681, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_13 :
    pcp119_odBoxOk 3
      ⟨681, 689, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_14 :
    pcp119_odBoxOk 3
      ⟨689, 697, 128, 43, 12, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_15 :
    pcp119_odBoxOk 3
      ⟨697, 705, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_16 :
    pcp119_odBoxOk 3
      ⟨705, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_17 :
    pcp119_odBoxOk 3
      ⟨713, 721, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_18 :
    pcp119_odBoxOk 3
      ⟨721, 729, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_19 :
    pcp119_odBoxOk 3
      ⟨729, 737, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_20 :
    pcp119_odBoxOk 3
      ⟨737, 745, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_21 :
    pcp119_odBoxOk 3
      ⟨745, 753, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_22 :
    pcp119_odBoxOk 3
      ⟨753, 761, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_23 :
    pcp119_odBoxOk 3
      ⟨761, 769, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_24 :
    pcp119_odBoxOk 3
      ⟨769, 777, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_25 :
    pcp119_odBoxOk 3
      ⟨777, 785, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_26 :
    pcp119_odBoxOk 3
      ⟨785, 793, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_27 :
    pcp119_odBoxOk 3
      ⟨793, 801, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_28 :
    pcp119_odBoxOk 3
      ⟨801, 809, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_29 :
    pcp119_odBoxOk 3
      ⟨809, 817, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_30 :
    pcp119_odBoxOk 3
      ⟨817, 825, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_31 :
    pcp119_odBoxOk 3
      ⟨825, 833, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_32 :
    pcp119_odBoxOk 3
      ⟨833, 841, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_33 :
    pcp119_odBoxOk 3
      ⟨841, 849, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_34 :
    pcp119_odBoxOk 3
      ⟨849, 857, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_35 :
    pcp119_odBoxOk 3
      ⟨857, 865, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_36 :
    pcp119_odBoxOk 3
      ⟨865, 873, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_37 :
    pcp119_odBoxOk 3
      ⟨873, 881, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_38 :
    pcp119_odBoxOk 3
      ⟨881, 889, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_39 :
    pcp119_odBoxOk 3
      ⟨889, 897, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_40 :
    pcp119_odBoxOk 3
      ⟨897, 905, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_41 :
    pcp119_odBoxOk 3
      ⟨905, 913, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_42 :
    pcp119_odBoxOk 3
      ⟨913, 921, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_43 :
    pcp119_odBoxOk 3
      ⟨921, 929, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_44 :
    pcp119_odBoxOk 3
      ⟨929, 937, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_45 :
    pcp119_odBoxOk 3
      ⟨937, 945, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_46 :
    pcp119_odBoxOk 3
      ⟨945, 953, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_47 :
    pcp119_odBoxOk 3
      ⟨953, 961, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_48 :
    pcp119_odBoxOk 3
      ⟨961, 969, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_49 :
    pcp119_odBoxOk 3
      ⟨969, 977, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_50 :
    pcp119_odBoxOk 3
      ⟨977, 985, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_51 :
    pcp119_odBoxOk 3
      ⟨985, 993, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_52 :
    pcp119_odBoxOk 3
      ⟨993, 1001, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_53 :
    pcp119_odBoxOk 3
      ⟨1001, 1009, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_54 :
    pcp119_odBoxOk 3
      ⟨1009, 1017, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_55 :
    pcp119_odBoxOk 3
      ⟨1017, 1025, 128, 41, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_56 :
    pcp119_odBoxOk 3
      ⟨1025, 1033, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_57 :
    pcp119_odBoxOk 3
      ⟨1033, 1041, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_58 :
    pcp119_odBoxOk 3
      ⟨1041, 1049, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_59 :
    pcp119_odBoxOk 3
      ⟨1049, 1057, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_60 :
    pcp119_odBoxOk 3
      ⟨1057, 1065, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_61 :
    pcp119_odBoxOk 3
      ⟨1065, 1073, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_62 :
    pcp119_odBoxOk 3
      ⟨1073, 1081, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_63 :
    pcp119_odBoxOk 3
      ⟨1081, 1089, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_64 :
    pcp119_odBoxOk 3
      ⟨1089, 1097, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_65 :
    pcp119_odBoxOk 3
      ⟨1097, 1105, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_66 :
    pcp119_odBoxOk 3
      ⟨1105, 1113, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_67 :
    pcp119_odBoxOk 3
      ⟨1113, 1129, 128, 40, 10, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_68 :
    pcp119_odBoxOk 3
      ⟨1129, 1145, 128, 40, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_69 :
    pcp119_odBoxOk 3
      ⟨1145, 1161, 128, 40, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_70 :
    pcp119_odBoxOk 3
      ⟨1161, 1177, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_71 :
    pcp119_odBoxOk 3
      ⟨1177, 1193, 128, 39, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_72 :
    pcp119_odBoxOk 3
      ⟨1193, 1209, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_73 :
    pcp119_odBoxOk 3
      ⟨1209, 1225, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_74 :
    pcp119_odBoxOk 3
      ⟨1225, 1241, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_75 :
    pcp119_odBoxOk 3
      ⟨1241, 1257, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_76 :
    pcp119_odBoxOk 3
      ⟨1257, 1273, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_77 :
    pcp119_odBoxOk 3
      ⟨1273, 1289, 128, 39, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_78 :
    pcp119_odBoxOk 3
      ⟨1289, 1305, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_79 :
    pcp119_odBoxOk 3
      ⟨1305, 1321, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_80 :
    pcp119_odBoxOk 3
      ⟨1321, 1337, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_81 :
    pcp119_odBoxOk 3
      ⟨1337, 1369, 128, 38, 8, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_82 :
    pcp119_odBoxOk 3
      ⟨1369, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_83 :
    pcp119_odBoxOk 3
      ⟨1401, 1433, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_84 :
    pcp119_odBoxOk 3
      ⟨1433, 1465, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_85 :
    pcp119_odBoxOk 3
      ⟨1465, 1497, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_86 :
    pcp119_odBoxOk 3
      ⟨1497, 1529, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_87 :
    pcp119_odBoxOk 3
      ⟨1529, 1561, 128, 37, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_88 :
    pcp119_odBoxOk 3
      ⟨1561, 1593, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_89 :
    pcp119_odBoxOk 3
      ⟨1593, 1625, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_90 :
    pcp119_odBoxOk 3
      ⟨1625, 1657, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_91 :
    pcp119_odBoxOk 3
      ⟨1657, 1689, 128, 36, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_92 :
    pcp119_odBoxOk 3
      ⟨1689, 1721, 128, 35, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_93 :
    pcp119_odBoxOk 3
      ⟨1721, 1785, 128, 35, 9, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_94 :
    pcp119_odBoxOk 3
      ⟨1785, 1849, 128, 35, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_95 :
    pcp119_odBoxOk 3
      ⟨1849, 1913, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_96 :
    pcp119_odBoxOk 3
      ⟨1913, 1977, 128, 34, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_97 :
    pcp119_odBoxOk 3
      ⟨1977, 2041, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_98 :
    pcp119_odBoxOk 3
      ⟨2041, 2105, 128, 33, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_99 :
    pcp119_odBoxOk 3
      ⟨2105, 2169, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_100 :
    pcp119_odBoxOk 3
      ⟨2169, 2233, 128, 32, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_101 :
    pcp119_odBoxOk 3
      ⟨2233, 2297, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_102 :
    pcp119_odBoxOk 3
      ⟨2297, 2361, 128, 31, 5, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_103 :
    pcp119_odBoxOk 3
      ⟨2361, 2425, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_104 :
    pcp119_odBoxOk 3
      ⟨2425, 2489, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_105 :
    pcp119_odBoxOk 3
      ⟨2489, 2553, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_106 :
    pcp119_odBoxOk 3
      ⟨2553, 2681, 128, 29, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_107 :
    pcp119_odBoxOk 3
      ⟨2681, 2809, 128, 28, 6, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_108 :
    pcp119_odBoxOk 3
      ⟨2809, 2937, 128, 27, 7, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_109 :
    pcp119_odBoxOk 3
      ⟨2937, 3065, 128, 26, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_110 :
    pcp119_odBoxOk 3
      ⟨3065, 3193, 128, 25, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_111 :
    pcp119_odBoxOk 3
      ⟨3193, 3321, 128, 24, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_112 :
    pcp119_odBoxOk 3
      ⟨3321, 3449, 128, 23, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_113 :
    pcp119_odBoxOk 3
      ⟨3449, 3577, 128, 22, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_114 :
    pcp119_odBoxOk 3
      ⟨3577, 3705, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_115 :
    pcp119_odBoxOk 3
      ⟨3705, 3833, 128, 20, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_116 :
    pcp119_odBoxOk 3
      ⟨3833, 3961, 128, 19, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_117 :
    pcp119_odBoxOk 3
      ⟨3961, 4089, 128, 18, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_118 :
    pcp119_odBoxOk 3
      ⟨4089, 4345, 128, 17, 7, 1, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_119 :
    pcp119_odBoxOk 3
      ⟨4345, 4601, 128, 15, 6, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_120 :
    pcp119_odBoxOk 3
      ⟨4601, 4857, 128, 13, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_121 :
    pcp119_odBoxOk 3
      ⟨4857, 5113, 128, 11, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_122 :
    pcp119_odBoxOk 3
      ⟨5113, 5369, 128, 9, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_123 :
    pcp119_odBoxOk 3
      ⟨5369, 5625, 128, 7, 5, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_124 :
    pcp119_odBoxOk 3
      ⟨5625, 5881, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
theorem pcp119_od3_s1_125 :
    pcp119_odBoxOk 3
      ⟨5881, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
def pcp119_od3_s1_boxes_c0 : List OddFastBox :=
  [⟨638, 639, 128, 44, 18, 1, false⟩, ⟨639, 641, 128, 44, 16, 1, false⟩,
   ⟨641, 643, 128, 43, 13, 1, false⟩, ⟨643, 645, 128, 43, 12, 1, false⟩,
   ⟨645, 649, 128, 43, 14, 1, false⟩, ⟨649, 653, 128, 43, 12, 1, false⟩,
   ⟨653, 657, 128, 43, 12, 1, false⟩, ⟨657, 661, 128, 43, 12, 1, false⟩,
   ⟨661, 665, 128, 43, 11, 1, false⟩, ⟨665, 669, 128, 43, 11, 1, false⟩,
   ⟨669, 673, 128, 43, 11, 1, false⟩, ⟨673, 677, 128, 43, 11, 1, false⟩,
   ⟨677, 681, 128, 43, 10, 1, false⟩, ⟨681, 689, 128, 43, 13, 1, false⟩,
   ⟨689, 697, 128, 43, 12, 1, false⟩, ⟨697, 705, 128, 43, 11, 1, false⟩,
   ⟨705, 713, 128, 43, 11, 1, false⟩, ⟨713, 721, 128, 43, 11, 1, false⟩,
   ⟨721, 729, 128, 43, 10, 1, false⟩, ⟨729, 737, 128, 43, 10, 1, false⟩,
   ⟨737, 745, 128, 43, 10, 1, false⟩, ⟨745, 753, 128, 43, 10, 1, false⟩,
   ⟨753, 761, 128, 43, 10, 1, false⟩, ⟨761, 769, 128, 43, 10, 1, false⟩,
   ⟨769, 777, 128, 42, 10, 1, false⟩, ⟨777, 785, 128, 42, 10, 1, false⟩,
   ⟨785, 793, 128, 42, 10, 1, false⟩, ⟨793, 801, 128, 42, 10, 1, false⟩,
   ⟨801, 809, 128, 42, 10, 1, false⟩, ⟨809, 817, 128, 42, 10, 1, false⟩,
   ⟨817, 825, 128, 42, 10, 1, false⟩, ⟨825, 833, 128, 42, 10, 1, false⟩,
   ⟨833, 841, 128, 42, 10, 1, false⟩, ⟨841, 849, 128, 42, 10, 1, false⟩,
   ⟨849, 857, 128, 42, 10, 1, false⟩, ⟨857, 865, 128, 42, 10, 1, false⟩,
   ⟨865, 873, 128, 42, 10, 1, false⟩, ⟨873, 881, 128, 42, 10, 1, false⟩,
   ⟨881, 889, 128, 42, 10, 1, false⟩, ⟨889, 897, 128, 42, 10, 1, false⟩,
   ⟨897, 905, 128, 41, 10, 1, false⟩, ⟨905, 913, 128, 41, 10, 1, false⟩,
   ⟨913, 921, 128, 41, 10, 1, false⟩, ⟨921, 929, 128, 41, 10, 1, false⟩,
   ⟨929, 937, 128, 41, 10, 1, false⟩, ⟨937, 945, 128, 41, 10, 1, false⟩,
   ⟨945, 953, 128, 41, 10, 1, false⟩, ⟨953, 961, 128, 41, 10, 1, false⟩,
   ⟨961, 969, 128, 41, 10, 1, false⟩, ⟨969, 977, 128, 41, 10, 1, false⟩,
   ⟨977, 985, 128, 41, 10, 1, false⟩, ⟨985, 993, 128, 41, 10, 1, false⟩,
   ⟨993, 1001, 128, 41, 10, 1, false⟩, ⟨1001, 1009, 128, 41, 10, 1, false⟩,
   ⟨1009, 1017, 128, 41, 10, 1, false⟩, ⟨1017, 1025, 128, 41, 9, 1, false⟩,
   ⟨1025, 1033, 128, 40, 9, 1, false⟩, ⟨1033, 1041, 128, 40, 9, 1, false⟩,
   ⟨1041, 1049, 128, 40, 9, 1, false⟩, ⟨1049, 1057, 128, 40, 9, 1, false⟩]
def pcp119_od3_s1_boxes_c1 : List OddFastBox :=
  [⟨1057, 1065, 128, 40, 9, 1, false⟩, ⟨1065, 1073, 128, 40, 8, 1, false⟩,
   ⟨1073, 1081, 128, 40, 8, 1, false⟩, ⟨1081, 1089, 128, 40, 8, 1, false⟩,
   ⟨1089, 1097, 128, 40, 8, 1, false⟩, ⟨1097, 1105, 128, 40, 8, 1, false⟩,
   ⟨1105, 1113, 128, 40, 8, 1, false⟩, ⟨1113, 1129, 128, 40, 10, 1, false⟩,
   ⟨1129, 1145, 128, 40, 9, 1, false⟩, ⟨1145, 1161, 128, 40, 8, 1, false⟩,
   ⟨1161, 1177, 128, 39, 8, 1, false⟩, ⟨1177, 1193, 128, 39, 8, 1, false⟩,
   ⟨1193, 1209, 128, 39, 7, 1, false⟩, ⟨1209, 1225, 128, 39, 7, 1, false⟩,
   ⟨1225, 1241, 128, 39, 7, 1, false⟩, ⟨1241, 1257, 128, 39, 7, 1, false⟩,
   ⟨1257, 1273, 128, 39, 7, 1, false⟩, ⟨1273, 1289, 128, 39, 7, 1, false⟩,
   ⟨1289, 1305, 128, 38, 6, 1, false⟩, ⟨1305, 1321, 128, 38, 6, 1, false⟩,
   ⟨1321, 1337, 128, 38, 6, 1, false⟩, ⟨1337, 1369, 128, 38, 8, 1, false⟩,
   ⟨1369, 1401, 128, 38, 7, 1, false⟩, ⟨1401, 1433, 128, 38, 7, 1, false⟩,
   ⟨1433, 1465, 128, 37, 7, 1, false⟩, ⟨1465, 1497, 128, 37, 6, 1, false⟩,
   ⟨1497, 1529, 128, 37, 6, 1, false⟩, ⟨1529, 1561, 128, 37, 6, 1, false⟩,
   ⟨1561, 1593, 128, 36, 6, 1, false⟩, ⟨1593, 1625, 128, 36, 5, 1, false⟩,
   ⟨1625, 1657, 128, 36, 5, 1, false⟩, ⟨1657, 1689, 128, 36, 5, 1, false⟩,
   ⟨1689, 1721, 128, 35, 5, 1, false⟩, ⟨1721, 1785, 128, 35, 9, 1, false⟩,
   ⟨1785, 1849, 128, 35, 7, 1, false⟩, ⟨1849, 1913, 128, 34, 6, 1, false⟩,
   ⟨1913, 1977, 128, 34, 6, 1, false⟩, ⟨1977, 2041, 128, 33, 5, 1, false⟩,
   ⟨2041, 2105, 128, 33, 5, 1, false⟩, ⟨2105, 2169, 128, 32, 5, 1, false⟩,
   ⟨2169, 2233, 128, 32, 5, 1, false⟩, ⟨2233, 2297, 128, 31, 5, 1, false⟩,
   ⟨2297, 2361, 128, 31, 5, 1, false⟩, ⟨2361, 2425, 128, 30, 6, 0, false⟩,
   ⟨2425, 2489, 128, 30, 5, 0, false⟩, ⟨2489, 2553, 128, 29, 5, 0, false⟩,
   ⟨2553, 2681, 128, 29, 7, 1, false⟩, ⟨2681, 2809, 128, 28, 6, 1, false⟩,
   ⟨2809, 2937, 128, 27, 7, 0, false⟩, ⟨2937, 3065, 128, 26, 6, 0, false⟩,
   ⟨3065, 3193, 128, 25, 5, 0, false⟩, ⟨3193, 3321, 128, 24, 5, 0, false⟩,
   ⟨3321, 3449, 128, 23, 5, 0, false⟩, ⟨3449, 3577, 128, 22, 5, 0, false⟩,
   ⟨3577, 3705, 128, 21, 4, 0, false⟩, ⟨3705, 3833, 128, 20, 4, 0, false⟩,
   ⟨3833, 3961, 128, 19, 4, 0, false⟩, ⟨3961, 4089, 128, 18, 4, 0, false⟩,
   ⟨4089, 4345, 128, 17, 7, 1, false⟩, ⟨4345, 4601, 128, 15, 6, 0, false⟩]
def pcp119_od3_s1_boxes_c2 : List OddFastBox :=
  [⟨4601, 4857, 128, 13, 5, 0, false⟩, ⟨4857, 5113, 128, 11, 5, 0, false⟩,
   ⟨5113, 5369, 128, 9, 5, 0, false⟩, ⟨5369, 5625, 128, 7, 5, 0, false⟩,
   ⟨5625, 5881, 128, 5, 4, 0, false⟩, ⟨5881, 6144, 128, 3, 3, 0, false⟩]
def pcp119_od3_s1_boxes : List OddFastBox :=
  pcp119_od3_s1_boxes_c0 ++ pcp119_od3_s1_boxes_c1 ++ pcp119_od3_s1_boxes_c2
private theorem pcp119_od3_s1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      1057 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      638 128 (pcp119_od3_s1_boxes_c0 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_0 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_1 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_2 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_3 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_4 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_5 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_6 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_7 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_8 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_9 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_10 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_11 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_12 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_13 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_14 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_15 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_16 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_17 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_18 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_19 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_20 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_21 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_22 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_23 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_24 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_25 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_26 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_27 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_28 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_29 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_30 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_31 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_32 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_33 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_34 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_35 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_36 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_37 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_38 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_39 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_40 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_41 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_42 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_43 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_44 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_45 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_46 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_47 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_48 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_49 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_50 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_51 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_52 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_53 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_54 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_55 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_56 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_57 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_58 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_59 <|
  hr
private theorem pcp119_od3_s1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      4601 128 rest = true) :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      1057 128 (pcp119_od3_s1_boxes_c1 ++ rest) = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_60 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_61 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_62 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_63 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_64 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_65 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_66 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_67 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_68 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_69 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_70 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_71 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_72 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_73 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_74 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_75 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_76 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_77 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_78 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_79 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_80 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_81 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_82 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_83 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_84 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_85 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_86 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_87 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_88 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_89 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_90 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_91 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_92 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_93 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_94 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_95 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_96 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_97 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_98 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_99 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_100 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_101 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_102 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_103 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_104 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_105 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_106 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_107 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_108 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_109 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_110 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_111 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_112 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_113 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_114 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_115 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_116 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_117 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_118 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_119 <|
  hr
private theorem pcp119_od3_s1_ok_last :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      4601 128 pcp119_od3_s1_boxes_c2 = true :=
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_120 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_121 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_122 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_123 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_124 <|
  checkOddSegFast_cons (by decide) (by decide) pcp119_od3_s1_125 <|
  checkOddSegFast_nil (by decide)
theorem pcp119_od3_s1_ok :
    checkOddSegFast s35_scale 11 s35_sqrt2I
      pcp119_pPos pcp119_pNeg pcp119_pPosCol pcp119_pNegCol
      1024 1027 2400 2420 2000 3 48 1 6144 128
      638 128 pcp119_od3_s1_boxes = true :=
  pcp119_od3_s1_ok_s0 <|
  pcp119_od3_s1_ok_s1 <|
  pcp119_od3_s1_ok_last

theorem pcp119_od3_s1 :
    OnRect 1024 1027 2400 2420 2000
      (OddSegSem 11 (by decide) 10000000000000000000000000 pcp119_alpha 48 1 3
        638 128 6144 128) :=
  pcp119_oddSeg 3 638 128 (by decide) 6144 128 (by decide)
    pcp119_od3_s1_boxes rfl pcp119_od3_s1_ok


end Bootstrap3D
end Criticality
end Ising
end StatMech
