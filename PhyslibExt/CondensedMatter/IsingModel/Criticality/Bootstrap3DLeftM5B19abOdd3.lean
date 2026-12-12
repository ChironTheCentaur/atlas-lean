/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B19abCore

/-!
# Mixed Odd Chunk 3 for `[0.51125,0.512]x[1.245,1.2475]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5b_19ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_19ab_od3_0 :
    m5b_19ab_odBoxOk 3
      ⟨64, 65, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_1 :
    m5b_19ab_odBoxOk 3
      ⟨130, 131, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_2 :
    m5b_19ab_odBoxOk 3
      ⟨131, 132, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_3 :
    m5b_19ab_odBoxOk 3
      ⟨132, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_4 :
    m5b_19ab_odBoxOk 3
      ⟨133, 134, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_5 :
    m5b_19ab_odBoxOk 3
      ⟨134, 135, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_6 :
    m5b_19ab_odBoxOk 3
      ⟨135, 136, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_7 :
    m5b_19ab_odBoxOk 3
      ⟨136, 137, 32, 44, 18, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_8 :
    m5b_19ab_odBoxOk 3
      ⟨274, 275, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_9 :
    m5b_19ab_odBoxOk 3
      ⟨275, 276, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_10 :
    m5b_19ab_odBoxOk 3
      ⟨276, 277, 64, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_11 :
    m5b_19ab_odBoxOk 3
      ⟨277, 278, 64, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_12 :
    m5b_19ab_odBoxOk 3
      ⟨278, 279, 64, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_13 :
    m5b_19ab_odBoxOk 3
      ⟨279, 280, 64, 44, 17, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_14 :
    m5b_19ab_odBoxOk 3
      ⟨560, 561, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_15 :
    m5b_19ab_odBoxOk 3
      ⟨561, 562, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_16 :
    m5b_19ab_odBoxOk 3
      ⟨562, 563, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_17 :
    m5b_19ab_odBoxOk 3
      ⟨563, 564, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_18 :
    m5b_19ab_odBoxOk 3
      ⟨564, 565, 128, 44, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_19 :
    m5b_19ab_odBoxOk 3
      ⟨565, 567, 128, 44, 16, 5, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_20 :
    m5b_19ab_odBoxOk 3
      ⟨567, 569, 128, 44, 16, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_21 :
    m5b_19ab_odBoxOk 3
      ⟨569, 571, 128, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_22 :
    m5b_19ab_odBoxOk 3
      ⟨571, 573, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_23 :
    m5b_19ab_odBoxOk 3
      ⟨573, 575, 128, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_24 :
    m5b_19ab_odBoxOk 3
      ⟨575, 577, 128, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_25 :
    m5b_19ab_odBoxOk 3
      ⟨577, 579, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_26 :
    m5b_19ab_odBoxOk 3
      ⟨579, 581, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_27 :
    m5b_19ab_odBoxOk 3
      ⟨581, 583, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_28 :
    m5b_19ab_odBoxOk 3
      ⟨583, 585, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_29 :
    m5b_19ab_odBoxOk 3
      ⟨585, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_30 :
    m5b_19ab_odBoxOk 3
      ⟨589, 593, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_31 :
    m5b_19ab_odBoxOk 3
      ⟨593, 597, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_32 :
    m5b_19ab_odBoxOk 3
      ⟨597, 601, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_33 :
    m5b_19ab_odBoxOk 3
      ⟨601, 605, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_34 :
    m5b_19ab_odBoxOk 3
      ⟨605, 609, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_35 :
    m5b_19ab_odBoxOk 3
      ⟨609, 613, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_36 :
    m5b_19ab_odBoxOk 3
      ⟨613, 617, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_37 :
    m5b_19ab_odBoxOk 3
      ⟨617, 625, 128, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_38 :
    m5b_19ab_odBoxOk 3
      ⟨625, 633, 128, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_39 :
    m5b_19ab_odBoxOk 3
      ⟨633, 641, 128, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_40 :
    m5b_19ab_odBoxOk 3
      ⟨641, 649, 128, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_41 :
    m5b_19ab_odBoxOk 3
      ⟨649, 657, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_42 :
    m5b_19ab_odBoxOk 3
      ⟨657, 665, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_43 :
    m5b_19ab_odBoxOk 3
      ⟨665, 673, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_44 :
    m5b_19ab_odBoxOk 3
      ⟨673, 681, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_45 :
    m5b_19ab_odBoxOk 3
      ⟨681, 689, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_46 :
    m5b_19ab_odBoxOk 3
      ⟨689, 697, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_47 :
    m5b_19ab_odBoxOk 3
      ⟨697, 713, 128, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_48 :
    m5b_19ab_odBoxOk 3
      ⟨713, 729, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_49 :
    m5b_19ab_odBoxOk 3
      ⟨729, 745, 128, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_50 :
    m5b_19ab_odBoxOk 3
      ⟨745, 761, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_51 :
    m5b_19ab_odBoxOk 3
      ⟨761, 777, 128, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_52 :
    m5b_19ab_odBoxOk 3
      ⟨777, 793, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_53 :
    m5b_19ab_odBoxOk 3
      ⟨793, 809, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_54 :
    m5b_19ab_odBoxOk 3
      ⟨809, 825, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_55 :
    m5b_19ab_odBoxOk 3
      ⟨825, 841, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_56 :
    m5b_19ab_odBoxOk 3
      ⟨841, 857, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_57 :
    m5b_19ab_odBoxOk 3
      ⟨857, 873, 128, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_58 :
    m5b_19ab_odBoxOk 3
      ⟨873, 889, 128, 42, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_59 :
    m5b_19ab_odBoxOk 3
      ⟨889, 921, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_60 :
    m5b_19ab_odBoxOk 3
      ⟨921, 953, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_61 :
    m5b_19ab_odBoxOk 3
      ⟨953, 985, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_62 :
    m5b_19ab_odBoxOk 3
      ⟨985, 1017, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_63 :
    m5b_19ab_odBoxOk 3
      ⟨1017, 1049, 128, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_64 :
    m5b_19ab_odBoxOk 3
      ⟨1049, 1081, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_65 :
    m5b_19ab_odBoxOk 3
      ⟨1081, 1113, 128, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_66 :
    m5b_19ab_odBoxOk 3
      ⟨1113, 1145, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_67 :
    m5b_19ab_odBoxOk 3
      ⟨1145, 1177, 128, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_68 :
    m5b_19ab_odBoxOk 3
      ⟨1177, 1209, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_69 :
    m5b_19ab_odBoxOk 3
      ⟨1209, 1241, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_70 :
    m5b_19ab_odBoxOk 3
      ⟨1241, 1273, 128, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_71 :
    m5b_19ab_odBoxOk 3
      ⟨1273, 1337, 128, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_72 :
    m5b_19ab_odBoxOk 3
      ⟨1337, 1401, 128, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_73 :
    m5b_19ab_odBoxOk 3
      ⟨1401, 1465, 128, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_74 :
    m5b_19ab_odBoxOk 3
      ⟨1465, 1529, 128, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_75 :
    m5b_19ab_odBoxOk 3
      ⟨1529, 1593, 128, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_76 :
    m5b_19ab_odBoxOk 3
      ⟨1593, 1657, 128, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_77 :
    m5b_19ab_odBoxOk 3
      ⟨1657, 1721, 128, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_78 :
    m5b_19ab_odBoxOk 3
      ⟨1721, 1785, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_79 :
    m5b_19ab_odBoxOk 3
      ⟨1785, 1849, 128, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_80 :
    m5b_19ab_odBoxOk 3
      ⟨1849, 1913, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_81 :
    m5b_19ab_odBoxOk 3
      ⟨1913, 1977, 128, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_82 :
    m5b_19ab_odBoxOk 3
      ⟨1977, 2041, 128, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_83 :
    m5b_19ab_odBoxOk 3
      ⟨2041, 2169, 128, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_84 :
    m5b_19ab_odBoxOk 3
      ⟨2169, 2297, 128, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_85 :
    m5b_19ab_odBoxOk 3
      ⟨2297, 2425, 128, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_86 :
    m5b_19ab_odBoxOk 3
      ⟨2425, 2553, 128, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_87 :
    m5b_19ab_odBoxOk 3
      ⟨2553, 2681, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_88 :
    m5b_19ab_odBoxOk 3
      ⟨2681, 2809, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_89 :
    m5b_19ab_odBoxOk 3
      ⟨2809, 2937, 128, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_90 :
    m5b_19ab_odBoxOk 3
      ⟨2937, 3065, 128, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_91 :
    m5b_19ab_odBoxOk 3
      ⟨3065, 3193, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_92 :
    m5b_19ab_odBoxOk 3
      ⟨3193, 3321, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_93 :
    m5b_19ab_odBoxOk 3
      ⟨3321, 3449, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_94 :
    m5b_19ab_odBoxOk 3
      ⟨3449, 3577, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_95 :
    m5b_19ab_odBoxOk 3
      ⟨3577, 3833, 128, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_96 :
    m5b_19ab_odBoxOk 3
      ⟨3833, 4089, 128, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_97 :
    m5b_19ab_odBoxOk 3
      ⟨4089, 4345, 128, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_98 :
    m5b_19ab_odBoxOk 3
      ⟨4345, 4601, 128, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_99 :
    m5b_19ab_odBoxOk 3
      ⟨4601, 4857, 128, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_100 :
    m5b_19ab_odBoxOk 3
      ⟨4857, 5113, 128, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_101 :
    m5b_19ab_odBoxOk 3
      ⟨5113, 5369, 128, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_102 :
    m5b_19ab_odBoxOk 3
      ⟨5369, 5625, 128, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_103 :
    m5b_19ab_odBoxOk 3
      ⟨5625, 5881, 128, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_104 :
    m5b_19ab_odBoxOk 3
      ⟨5881, 6144, 128, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_19ab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 3
      48 1
      921 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 3
      48 1
      4 1 (m5b_19ab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_59 <|
  hr
private theorem m5b_19ab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 3
      48 1
      921 128 m5b_19ab_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_19ab_od3_104 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_19ab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_19ab_pPos m5b_19ab_pNeg m5b_19ab_pPosCol m5b_19ab_pNegCol
      2045 2048 4980 4990 4000 3
      48 1
      4 1 m5b_19ab_od3_boxes = true :=
  m5b_19ab_od3_ok_s0 <|
  m5b_19ab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
