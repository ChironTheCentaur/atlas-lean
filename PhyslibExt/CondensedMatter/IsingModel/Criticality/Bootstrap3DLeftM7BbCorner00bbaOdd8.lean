/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner00bbaCore

/-!
# Mixed Odd Chunk 8 for `[0.51425,0.515]x[1.355625,1.356562]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m7bbco_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_00bba_od8_0 :
    m7bbco_00bba_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_1 :
    m7bbco_00bba_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_2 :
    m7bbco_00bba_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_3 :
    m7bbco_00bba_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_4 :
    m7bbco_00bba_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_5 :
    m7bbco_00bba_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_6 :
    m7bbco_00bba_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_7 :
    m7bbco_00bba_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_8 :
    m7bbco_00bba_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_9 :
    m7bbco_00bba_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_10 :
    m7bbco_00bba_odBoxOk 8
      ⟨316, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_11 :
    m7bbco_00bba_odBoxOk 8
      ⟨317, 318, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_12 :
    m7bbco_00bba_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_13 :
    m7bbco_00bba_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_14 :
    m7bbco_00bba_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_15 :
    m7bbco_00bba_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_16 :
    m7bbco_00bba_odBoxOk 8
      ⟨322, 323, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_17 :
    m7bbco_00bba_odBoxOk 8
      ⟨323, 324, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_18 :
    m7bbco_00bba_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_19 :
    m7bbco_00bba_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_20 :
    m7bbco_00bba_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_21 :
    m7bbco_00bba_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_22 :
    m7bbco_00bba_odBoxOk 8
      ⟨652, 653, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_23 :
    m7bbco_00bba_odBoxOk 8
      ⟨653, 655, 64, 38, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_24 :
    m7bbco_00bba_odBoxOk 8
      ⟨655, 657, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_25 :
    m7bbco_00bba_odBoxOk 8
      ⟨657, 659, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_26 :
    m7bbco_00bba_odBoxOk 8
      ⟨659, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_27 :
    m7bbco_00bba_odBoxOk 8
      ⟨661, 663, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_28 :
    m7bbco_00bba_odBoxOk 8
      ⟨663, 665, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_29 :
    m7bbco_00bba_odBoxOk 8
      ⟨665, 667, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_30 :
    m7bbco_00bba_odBoxOk 8
      ⟨667, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_31 :
    m7bbco_00bba_odBoxOk 8
      ⟨669, 673, 64, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_32 :
    m7bbco_00bba_odBoxOk 8
      ⟨673, 677, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_33 :
    m7bbco_00bba_odBoxOk 8
      ⟨677, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_34 :
    m7bbco_00bba_odBoxOk 8
      ⟨681, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_35 :
    m7bbco_00bba_odBoxOk 8
      ⟨685, 689, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_36 :
    m7bbco_00bba_odBoxOk 8
      ⟨689, 693, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_37 :
    m7bbco_00bba_odBoxOk 8
      ⟨693, 697, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_38 :
    m7bbco_00bba_odBoxOk 8
      ⟨697, 701, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_39 :
    m7bbco_00bba_odBoxOk 8
      ⟨701, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_40 :
    m7bbco_00bba_odBoxOk 8
      ⟨705, 709, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_41 :
    m7bbco_00bba_odBoxOk 8
      ⟨709, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_42 :
    m7bbco_00bba_odBoxOk 8
      ⟨713, 717, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_43 :
    m7bbco_00bba_odBoxOk 8
      ⟨717, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_44 :
    m7bbco_00bba_odBoxOk 8
      ⟨721, 725, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_45 :
    m7bbco_00bba_odBoxOk 8
      ⟨725, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_46 :
    m7bbco_00bba_odBoxOk 8
      ⟨729, 737, 64, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_47 :
    m7bbco_00bba_odBoxOk 8
      ⟨737, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_48 :
    m7bbco_00bba_odBoxOk 8
      ⟨745, 753, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_49 :
    m7bbco_00bba_odBoxOk 8
      ⟨753, 761, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_50 :
    m7bbco_00bba_odBoxOk 8
      ⟨761, 769, 64, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_51 :
    m7bbco_00bba_odBoxOk 8
      ⟨769, 777, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_52 :
    m7bbco_00bba_odBoxOk 8
      ⟨777, 785, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_53 :
    m7bbco_00bba_odBoxOk 8
      ⟨785, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_54 :
    m7bbco_00bba_odBoxOk 8
      ⟨793, 801, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_55 :
    m7bbco_00bba_odBoxOk 8
      ⟨801, 809, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_56 :
    m7bbco_00bba_odBoxOk 8
      ⟨809, 817, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_57 :
    m7bbco_00bba_odBoxOk 8
      ⟨817, 825, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_58 :
    m7bbco_00bba_odBoxOk 8
      ⟨825, 833, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_59 :
    m7bbco_00bba_odBoxOk 8
      ⟨833, 841, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_60 :
    m7bbco_00bba_odBoxOk 8
      ⟨841, 849, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_61 :
    m7bbco_00bba_odBoxOk 8
      ⟨849, 857, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_62 :
    m7bbco_00bba_odBoxOk 8
      ⟨857, 865, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_63 :
    m7bbco_00bba_odBoxOk 8
      ⟨865, 873, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_64 :
    m7bbco_00bba_odBoxOk 8
      ⟨873, 881, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_65 :
    m7bbco_00bba_odBoxOk 8
      ⟨881, 889, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_66 :
    m7bbco_00bba_odBoxOk 8
      ⟨889, 905, 64, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_67 :
    m7bbco_00bba_odBoxOk 8
      ⟨905, 921, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_68 :
    m7bbco_00bba_odBoxOk 8
      ⟨921, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_69 :
    m7bbco_00bba_odBoxOk 8
      ⟨937, 953, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_70 :
    m7bbco_00bba_odBoxOk 8
      ⟨953, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_71 :
    m7bbco_00bba_odBoxOk 8
      ⟨969, 985, 64, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_72 :
    m7bbco_00bba_odBoxOk 8
      ⟨985, 1001, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_73 :
    m7bbco_00bba_odBoxOk 8
      ⟨1001, 1017, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_74 :
    m7bbco_00bba_odBoxOk 8
      ⟨1017, 1033, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_75 :
    m7bbco_00bba_odBoxOk 8
      ⟨1033, 1049, 64, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_76 :
    m7bbco_00bba_odBoxOk 8
      ⟨1049, 1081, 64, 32, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_77 :
    m7bbco_00bba_odBoxOk 8
      ⟨1081, 1113, 64, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_78 :
    m7bbco_00bba_odBoxOk 8
      ⟨1113, 1145, 64, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_79 :
    m7bbco_00bba_odBoxOk 8
      ⟨1145, 1177, 64, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_80 :
    m7bbco_00bba_odBoxOk 8
      ⟨1177, 1209, 64, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_81 :
    m7bbco_00bba_odBoxOk 8
      ⟨1209, 1241, 64, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_82 :
    m7bbco_00bba_odBoxOk 8
      ⟨1241, 1273, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_83 :
    m7bbco_00bba_odBoxOk 8
      ⟨1273, 1305, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_84 :
    m7bbco_00bba_odBoxOk 8
      ⟨1305, 1337, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_85 :
    m7bbco_00bba_odBoxOk 8
      ⟨1337, 1401, 64, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_86 :
    m7bbco_00bba_odBoxOk 8
      ⟨1401, 1465, 64, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_87 :
    m7bbco_00bba_odBoxOk 8
      ⟨1465, 1529, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_88 :
    m7bbco_00bba_odBoxOk 8
      ⟨1529, 1593, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_89 :
    m7bbco_00bba_odBoxOk 8
      ⟨1593, 1657, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_90 :
    m7bbco_00bba_odBoxOk 8
      ⟨1657, 1721, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_91 :
    m7bbco_00bba_odBoxOk 8
      ⟨1721, 1785, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_92 :
    m7bbco_00bba_odBoxOk 8
      ⟨1785, 1849, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_93 :
    m7bbco_00bba_odBoxOk 8
      ⟨1849, 1913, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_94 :
    m7bbco_00bba_odBoxOk 8
      ⟨1913, 2041, 64, 19, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_95 :
    m7bbco_00bba_odBoxOk 8
      ⟨2041, 2169, 64, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_96 :
    m7bbco_00bba_odBoxOk 8
      ⟨2169, 2297, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_97 :
    m7bbco_00bba_odBoxOk 8
      ⟨2297, 2425, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_98 :
    m7bbco_00bba_odBoxOk 8
      ⟨2425, 2553, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_99 :
    m7bbco_00bba_odBoxOk 8
      ⟨2553, 2681, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_100 :
    m7bbco_00bba_odBoxOk 8
      ⟨2681, 2809, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_101 :
    m7bbco_00bba_odBoxOk 8
      ⟨2809, 2937, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_102 :
    m7bbco_00bba_odBoxOk 8
      ⟨2937, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_00bba_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 8
      48 1
      841 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 8
      48 1
      9 1 (m7bbco_00bba_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_59 <|
  hr
private theorem m7bbco_00bba_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 8
      48 1
      841 64 m7bbco_00bba_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_00bba_od8_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbco_00bba_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_00bba_pPos m7bbco_00bba_pNeg m7bbco_00bba_pPosCol m7bbco_00bba_pNegCol
      8228 8240 21690 21705 16000 8
      48 1
      9 1 m7bbco_00bba_od8_boxes = true :=
  m7bbco_00bba_od8_ok_s0 <|
  m7bbco_00bba_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
