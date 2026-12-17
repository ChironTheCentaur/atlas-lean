/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A35bbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.514625,0.515]x[1.28875,1.29]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_35bbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_35bbbb_od4_0 :
    m7a_35bbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_1 :
    m7a_35bbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_2 :
    m7a_35bbbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_3 :
    m7a_35bbbb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_4 :
    m7a_35bbbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_5 :
    m7a_35bbbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_6 :
    m7a_35bbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_7 :
    m7a_35bbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_8 :
    m7a_35bbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_9 :
    m7a_35bbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_10 :
    m7a_35bbbb_odBoxOk 4
      ⟨182, 183, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_11 :
    m7a_35bbbb_odBoxOk 4
      ⟨183, 184, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_12 :
    m7a_35bbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_13 :
    m7a_35bbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_14 :
    m7a_35bbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_15 :
    m7a_35bbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_16 :
    m7a_35bbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_17 :
    m7a_35bbbb_odBoxOk 4
      ⟨378, 379, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_18 :
    m7a_35bbbb_odBoxOk 4
      ⟨379, 380, 64, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_19 :
    m7a_35bbbb_odBoxOk 4
      ⟨380, 381, 64, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_20 :
    m7a_35bbbb_odBoxOk 4
      ⟨762, 763, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_21 :
    m7a_35bbbb_odBoxOk 4
      ⟨763, 764, 128, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_22 :
    m7a_35bbbb_odBoxOk 4
      ⟨764, 765, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_23 :
    m7a_35bbbb_odBoxOk 4
      ⟨765, 766, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_24 :
    m7a_35bbbb_odBoxOk 4
      ⟨766, 767, 128, 43, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_25 :
    m7a_35bbbb_odBoxOk 4
      ⟨767, 768, 128, 43, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_26 :
    m7a_35bbbb_odBoxOk 4
      ⟨768, 769, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_27 :
    m7a_35bbbb_odBoxOk 4
      ⟨769, 771, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_28 :
    m7a_35bbbb_odBoxOk 4
      ⟨771, 773, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_29 :
    m7a_35bbbb_odBoxOk 4
      ⟨773, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_30 :
    m7a_35bbbb_odBoxOk 4
      ⟨775, 779, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_31 :
    m7a_35bbbb_odBoxOk 4
      ⟨779, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_32 :
    m7a_35bbbb_odBoxOk 4
      ⟨783, 787, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_33 :
    m7a_35bbbb_odBoxOk 4
      ⟨787, 791, 128, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_34 :
    m7a_35bbbb_odBoxOk 4
      ⟨791, 799, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_35 :
    m7a_35bbbb_odBoxOk 4
      ⟨799, 807, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_36 :
    m7a_35bbbb_odBoxOk 4
      ⟨807, 815, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_37 :
    m7a_35bbbb_odBoxOk 4
      ⟨815, 823, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_38 :
    m7a_35bbbb_odBoxOk 4
      ⟨823, 831, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_39 :
    m7a_35bbbb_odBoxOk 4
      ⟨831, 839, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_40 :
    m7a_35bbbb_odBoxOk 4
      ⟨839, 855, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_41 :
    m7a_35bbbb_odBoxOk 4
      ⟨855, 871, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_42 :
    m7a_35bbbb_odBoxOk 4
      ⟨871, 887, 128, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_43 :
    m7a_35bbbb_odBoxOk 4
      ⟨887, 903, 128, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_44 :
    m7a_35bbbb_odBoxOk 4
      ⟨903, 919, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_45 :
    m7a_35bbbb_odBoxOk 4
      ⟨919, 935, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_46 :
    m7a_35bbbb_odBoxOk 4
      ⟨935, 951, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_47 :
    m7a_35bbbb_odBoxOk 4
      ⟨951, 967, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_48 :
    m7a_35bbbb_odBoxOk 4
      ⟨967, 983, 128, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_49 :
    m7a_35bbbb_odBoxOk 4
      ⟨983, 1015, 128, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_50 :
    m7a_35bbbb_odBoxOk 4
      ⟨1015, 1047, 128, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_51 :
    m7a_35bbbb_odBoxOk 4
      ⟨1047, 1079, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_52 :
    m7a_35bbbb_odBoxOk 4
      ⟨1079, 1111, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_53 :
    m7a_35bbbb_odBoxOk 4
      ⟨1111, 1143, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_54 :
    m7a_35bbbb_odBoxOk 4
      ⟨1143, 1175, 128, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_55 :
    m7a_35bbbb_odBoxOk 4
      ⟨1175, 1207, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_56 :
    m7a_35bbbb_odBoxOk 4
      ⟨1207, 1239, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_57 :
    m7a_35bbbb_odBoxOk 4
      ⟨1239, 1271, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_58 :
    m7a_35bbbb_odBoxOk 4
      ⟨1271, 1303, 128, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_59 :
    m7a_35bbbb_odBoxOk 4
      ⟨1303, 1335, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_60 :
    m7a_35bbbb_odBoxOk 4
      ⟨1335, 1367, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_61 :
    m7a_35bbbb_odBoxOk 4
      ⟨1367, 1399, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_62 :
    m7a_35bbbb_odBoxOk 4
      ⟨1399, 1431, 128, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_63 :
    m7a_35bbbb_odBoxOk 4
      ⟨1431, 1495, 128, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_64 :
    m7a_35bbbb_odBoxOk 4
      ⟨1495, 1559, 128, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_65 :
    m7a_35bbbb_odBoxOk 4
      ⟨1559, 1623, 128, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_66 :
    m7a_35bbbb_odBoxOk 4
      ⟨1623, 1687, 128, 36, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_67 :
    m7a_35bbbb_odBoxOk 4
      ⟨1687, 1751, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_68 :
    m7a_35bbbb_odBoxOk 4
      ⟨1751, 1815, 128, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_69 :
    m7a_35bbbb_odBoxOk 4
      ⟨1815, 1879, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_70 :
    m7a_35bbbb_odBoxOk 4
      ⟨1879, 1943, 128, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_71 :
    m7a_35bbbb_odBoxOk 4
      ⟨1943, 2007, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_72 :
    m7a_35bbbb_odBoxOk 4
      ⟨2007, 2071, 128, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_73 :
    m7a_35bbbb_odBoxOk 4
      ⟨2071, 2135, 128, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_74 :
    m7a_35bbbb_odBoxOk 4
      ⟨2135, 2199, 128, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_75 :
    m7a_35bbbb_odBoxOk 4
      ⟨2199, 2327, 128, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_76 :
    m7a_35bbbb_odBoxOk 4
      ⟨2327, 2455, 128, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_77 :
    m7a_35bbbb_odBoxOk 4
      ⟨2455, 2583, 128, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_78 :
    m7a_35bbbb_odBoxOk 4
      ⟨2583, 2711, 128, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_79 :
    m7a_35bbbb_odBoxOk 4
      ⟨2711, 2839, 128, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_80 :
    m7a_35bbbb_odBoxOk 4
      ⟨2839, 2967, 128, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_81 :
    m7a_35bbbb_odBoxOk 4
      ⟨2967, 3095, 128, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_82 :
    m7a_35bbbb_odBoxOk 4
      ⟨3095, 3223, 128, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_83 :
    m7a_35bbbb_odBoxOk 4
      ⟨3223, 3351, 128, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_84 :
    m7a_35bbbb_odBoxOk 4
      ⟨3351, 3479, 128, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_85 :
    m7a_35bbbb_odBoxOk 4
      ⟨3479, 3607, 128, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_86 :
    m7a_35bbbb_odBoxOk 4
      ⟨3607, 3863, 128, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_87 :
    m7a_35bbbb_odBoxOk 4
      ⟨3863, 4119, 128, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_88 :
    m7a_35bbbb_odBoxOk 4
      ⟨4119, 4375, 128, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_89 :
    m7a_35bbbb_odBoxOk 4
      ⟨4375, 4631, 128, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_90 :
    m7a_35bbbb_odBoxOk 4
      ⟨4631, 4887, 128, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_91 :
    m7a_35bbbb_odBoxOk 4
      ⟨4887, 5143, 128, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_92 :
    m7a_35bbbb_odBoxOk 4
      ⟨5143, 5399, 128, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_93 :
    m7a_35bbbb_odBoxOk 4
      ⟨5399, 5655, 128, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_94 :
    m7a_35bbbb_odBoxOk 4
      ⟨11310, 11799, 256, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_95 :
    m7a_35bbbb_odBoxOk 4
      ⟨11799, 12288, 256, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_35bbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 4
      48 1
      1335 128 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 4
      48 1
      5 1 (m7a_35bbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_59 <|
  hr
private theorem m7a_35bbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 4
      48 1
      1335 128 m7a_35bbbb_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_35bbbb_od4_95 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_35bbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_35bbbb_pPos m7a_35bbbb_pNeg m7a_35bbbb_pPosCol m7a_35bbbb_pNegCol
      4117 4120 10310 10320 8000 4
      48 1
      5 1 m7a_35bbbb_od4_boxes = true :=
  m7a_35bbbb_od4_ok_s0 <|
  m7a_35bbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
