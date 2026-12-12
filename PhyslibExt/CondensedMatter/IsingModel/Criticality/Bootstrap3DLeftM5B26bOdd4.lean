/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B26bCore

/-!
# Mixed Odd Chunk 4 for `[0.5105,0.512]x[1.2825,1.285]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_26b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_26b_od4_0 :
    m5b_26b_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_1 :
    m5b_26b_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_2 :
    m5b_26b_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_3 :
    m5b_26b_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_4 :
    m5b_26b_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_5 :
    m5b_26b_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_6 :
    m5b_26b_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_7 :
    m5b_26b_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_8 :
    m5b_26b_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_9 :
    m5b_26b_odBoxOk 4
      ⟨93, 94, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_10 :
    m5b_26b_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_11 :
    m5b_26b_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_12 :
    m5b_26b_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_13 :
    m5b_26b_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_14 :
    m5b_26b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_15 :
    m5b_26b_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_16 :
    m5b_26b_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_17 :
    m5b_26b_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_18 :
    m5b_26b_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_19 :
    m5b_26b_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_20 :
    m5b_26b_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_21 :
    m5b_26b_odBoxOk 4
      ⟨391, 393, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_22 :
    m5b_26b_odBoxOk 4
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_23 :
    m5b_26b_odBoxOk 4
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_24 :
    m5b_26b_odBoxOk 4
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_25 :
    m5b_26b_odBoxOk 4
      ⟨399, 403, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_26 :
    m5b_26b_odBoxOk 4
      ⟨403, 407, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_27 :
    m5b_26b_odBoxOk 4
      ⟨407, 411, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_28 :
    m5b_26b_odBoxOk 4
      ⟨411, 415, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_29 :
    m5b_26b_odBoxOk 4
      ⟨415, 419, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_30 :
    m5b_26b_odBoxOk 4
      ⟨419, 423, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_31 :
    m5b_26b_odBoxOk 4
      ⟨423, 431, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_32 :
    m5b_26b_odBoxOk 4
      ⟨431, 439, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_33 :
    m5b_26b_odBoxOk 4
      ⟨439, 447, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_34 :
    m5b_26b_odBoxOk 4
      ⟨447, 455, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_35 :
    m5b_26b_odBoxOk 4
      ⟨455, 463, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_36 :
    m5b_26b_odBoxOk 4
      ⟨463, 471, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_37 :
    m5b_26b_odBoxOk 4
      ⟨471, 479, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_38 :
    m5b_26b_odBoxOk 4
      ⟨479, 487, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_39 :
    m5b_26b_odBoxOk 4
      ⟨487, 495, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_40 :
    m5b_26b_odBoxOk 4
      ⟨495, 503, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_41 :
    m5b_26b_odBoxOk 4
      ⟨503, 511, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_42 :
    m5b_26b_odBoxOk 4
      ⟨511, 527, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_43 :
    m5b_26b_odBoxOk 4
      ⟨527, 543, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_44 :
    m5b_26b_odBoxOk 4
      ⟨543, 559, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_45 :
    m5b_26b_odBoxOk 4
      ⟨559, 575, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_46 :
    m5b_26b_odBoxOk 4
      ⟨575, 591, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_47 :
    m5b_26b_odBoxOk 4
      ⟨591, 607, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_48 :
    m5b_26b_odBoxOk 4
      ⟨607, 623, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_49 :
    m5b_26b_odBoxOk 4
      ⟨623, 639, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_50 :
    m5b_26b_odBoxOk 4
      ⟨639, 655, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_51 :
    m5b_26b_odBoxOk 4
      ⟨655, 671, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_52 :
    m5b_26b_odBoxOk 4
      ⟨671, 687, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_53 :
    m5b_26b_odBoxOk 4
      ⟨687, 703, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_54 :
    m5b_26b_odBoxOk 4
      ⟨703, 719, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_55 :
    m5b_26b_odBoxOk 4
      ⟨719, 735, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_56 :
    m5b_26b_odBoxOk 4
      ⟨735, 751, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_57 :
    m5b_26b_odBoxOk 4
      ⟨751, 767, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_58 :
    m5b_26b_odBoxOk 4
      ⟨767, 783, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_59 :
    m5b_26b_odBoxOk 4
      ⟨783, 799, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_60 :
    m5b_26b_odBoxOk 4
      ⟨799, 815, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_61 :
    m5b_26b_odBoxOk 4
      ⟨815, 831, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_62 :
    m5b_26b_odBoxOk 4
      ⟨831, 847, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_63 :
    m5b_26b_odBoxOk 4
      ⟨847, 863, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_64 :
    m5b_26b_odBoxOk 4
      ⟨863, 895, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_65 :
    m5b_26b_odBoxOk 4
      ⟨895, 927, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_66 :
    m5b_26b_odBoxOk 4
      ⟨927, 959, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_67 :
    m5b_26b_odBoxOk 4
      ⟨959, 991, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_68 :
    m5b_26b_odBoxOk 4
      ⟨991, 1023, 64, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_69 :
    m5b_26b_odBoxOk 4
      ⟨1023, 1055, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_70 :
    m5b_26b_odBoxOk 4
      ⟨1055, 1087, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_71 :
    m5b_26b_odBoxOk 4
      ⟨1087, 1119, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_72 :
    m5b_26b_odBoxOk 4
      ⟨1119, 1151, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_73 :
    m5b_26b_odBoxOk 4
      ⟨1151, 1183, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_74 :
    m5b_26b_odBoxOk 4
      ⟨1183, 1247, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_75 :
    m5b_26b_odBoxOk 4
      ⟨1247, 1311, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_76 :
    m5b_26b_odBoxOk 4
      ⟨1311, 1375, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_77 :
    m5b_26b_odBoxOk 4
      ⟨1375, 1439, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_78 :
    m5b_26b_odBoxOk 4
      ⟨1439, 1503, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_79 :
    m5b_26b_odBoxOk 4
      ⟨1503, 1567, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_80 :
    m5b_26b_odBoxOk 4
      ⟨1567, 1631, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_81 :
    m5b_26b_odBoxOk 4
      ⟨1631, 1695, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_82 :
    m5b_26b_odBoxOk 4
      ⟨1695, 1759, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_83 :
    m5b_26b_odBoxOk 4
      ⟨1759, 1887, 64, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_84 :
    m5b_26b_odBoxOk 4
      ⟨1887, 2015, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_85 :
    m5b_26b_odBoxOk 4
      ⟨2015, 2143, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_86 :
    m5b_26b_odBoxOk 4
      ⟨2143, 2271, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_87 :
    m5b_26b_odBoxOk 4
      ⟨2271, 2399, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_88 :
    m5b_26b_odBoxOk 4
      ⟨2399, 2527, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_89 :
    m5b_26b_odBoxOk 4
      ⟨2527, 2655, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_90 :
    m5b_26b_odBoxOk 4
      ⟨2655, 2783, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_91 :
    m5b_26b_odBoxOk 4
      ⟨2783, 2911, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_92 :
    m5b_26b_odBoxOk 4
      ⟨2911, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_26b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 4
      48 1
      799 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 4
      48 1
      5 1 (m5b_26b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_59 <|
  hr
private theorem m5b_26b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 4
      48 1
      799 64 m5b_26b_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_26b_od4_92 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_26b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_26b_pPos m5b_26b_pNeg m5b_26b_pPosCol m5b_26b_pNegCol
      1021 1024 2565 2570 2000 4
      48 1
      5 1 m5b_26b_od4_boxes = true :=
  m5b_26b_od4_ok_s0 <|
  m5b_26b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
