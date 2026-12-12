/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B35bbbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51125,0.511625]x[1.32875,1.33]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_35bbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_35bbba_od4_0 :
    m5b_35bbba_odBoxOk 4
      ⟨40, 41, 8, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_1 :
    m5b_35bbba_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_2 :
    m5b_35bbba_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_3 :
    m5b_35bbba_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_4 :
    m5b_35bbba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_5 :
    m5b_35bbba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_6 :
    m5b_35bbba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_7 :
    m5b_35bbba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_8 :
    m5b_35bbba_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_9 :
    m5b_35bbba_odBoxOk 4
      ⟨93, 94, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_10 :
    m5b_35bbba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_11 :
    m5b_35bbba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_12 :
    m5b_35bbba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_13 :
    m5b_35bbba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_14 :
    m5b_35bbba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_15 :
    m5b_35bbba_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_16 :
    m5b_35bbba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_17 :
    m5b_35bbba_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_18 :
    m5b_35bbba_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_19 :
    m5b_35bbba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_20 :
    m5b_35bbba_odBoxOk 4
      ⟨390, 391, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_21 :
    m5b_35bbba_odBoxOk 4
      ⟨391, 393, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_22 :
    m5b_35bbba_odBoxOk 4
      ⟨393, 395, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_23 :
    m5b_35bbba_odBoxOk 4
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_24 :
    m5b_35bbba_odBoxOk 4
      ⟨397, 399, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_25 :
    m5b_35bbba_odBoxOk 4
      ⟨399, 401, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_26 :
    m5b_35bbba_odBoxOk 4
      ⟨401, 405, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_27 :
    m5b_35bbba_odBoxOk 4
      ⟨405, 409, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_28 :
    m5b_35bbba_odBoxOk 4
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_29 :
    m5b_35bbba_odBoxOk 4
      ⟨413, 417, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_30 :
    m5b_35bbba_odBoxOk 4
      ⟨417, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_31 :
    m5b_35bbba_odBoxOk 4
      ⟨421, 425, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_32 :
    m5b_35bbba_odBoxOk 4
      ⟨425, 433, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_33 :
    m5b_35bbba_odBoxOk 4
      ⟨433, 441, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_34 :
    m5b_35bbba_odBoxOk 4
      ⟨441, 449, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_35 :
    m5b_35bbba_odBoxOk 4
      ⟨449, 457, 64, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_36 :
    m5b_35bbba_odBoxOk 4
      ⟨457, 465, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_37 :
    m5b_35bbba_odBoxOk 4
      ⟨465, 473, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_38 :
    m5b_35bbba_odBoxOk 4
      ⟨473, 481, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_39 :
    m5b_35bbba_odBoxOk 4
      ⟨481, 489, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_40 :
    m5b_35bbba_odBoxOk 4
      ⟨489, 497, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_41 :
    m5b_35bbba_odBoxOk 4
      ⟨497, 505, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_42 :
    m5b_35bbba_odBoxOk 4
      ⟨505, 513, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_43 :
    m5b_35bbba_odBoxOk 4
      ⟨513, 521, 64, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_44 :
    m5b_35bbba_odBoxOk 4
      ⟨521, 537, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_45 :
    m5b_35bbba_odBoxOk 4
      ⟨537, 553, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_46 :
    m5b_35bbba_odBoxOk 4
      ⟨553, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_47 :
    m5b_35bbba_odBoxOk 4
      ⟨569, 585, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_48 :
    m5b_35bbba_odBoxOk 4
      ⟨585, 601, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_49 :
    m5b_35bbba_odBoxOk 4
      ⟨601, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_50 :
    m5b_35bbba_odBoxOk 4
      ⟨617, 633, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_51 :
    m5b_35bbba_odBoxOk 4
      ⟨633, 649, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_52 :
    m5b_35bbba_odBoxOk 4
      ⟨649, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_53 :
    m5b_35bbba_odBoxOk 4
      ⟨665, 681, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_54 :
    m5b_35bbba_odBoxOk 4
      ⟨681, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_55 :
    m5b_35bbba_odBoxOk 4
      ⟨697, 713, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_56 :
    m5b_35bbba_odBoxOk 4
      ⟨713, 729, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_57 :
    m5b_35bbba_odBoxOk 4
      ⟨729, 745, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_58 :
    m5b_35bbba_odBoxOk 4
      ⟨745, 761, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_59 :
    m5b_35bbba_odBoxOk 4
      ⟨761, 777, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_60 :
    m5b_35bbba_odBoxOk 4
      ⟨777, 793, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_61 :
    m5b_35bbba_odBoxOk 4
      ⟨793, 809, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_62 :
    m5b_35bbba_odBoxOk 4
      ⟨809, 825, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_63 :
    m5b_35bbba_odBoxOk 4
      ⟨825, 841, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_64 :
    m5b_35bbba_odBoxOk 4
      ⟨841, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_65 :
    m5b_35bbba_odBoxOk 4
      ⟨857, 889, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_66 :
    m5b_35bbba_odBoxOk 4
      ⟨889, 921, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_67 :
    m5b_35bbba_odBoxOk 4
      ⟨921, 953, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_68 :
    m5b_35bbba_odBoxOk 4
      ⟨953, 985, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_69 :
    m5b_35bbba_odBoxOk 4
      ⟨985, 1017, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_70 :
    m5b_35bbba_odBoxOk 4
      ⟨1017, 1049, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_71 :
    m5b_35bbba_odBoxOk 4
      ⟨1049, 1081, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_72 :
    m5b_35bbba_odBoxOk 4
      ⟨1081, 1113, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_73 :
    m5b_35bbba_odBoxOk 4
      ⟨1113, 1145, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_74 :
    m5b_35bbba_odBoxOk 4
      ⟨1145, 1177, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_75 :
    m5b_35bbba_odBoxOk 4
      ⟨1177, 1241, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_76 :
    m5b_35bbba_odBoxOk 4
      ⟨1241, 1305, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_77 :
    m5b_35bbba_odBoxOk 4
      ⟨1305, 1369, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_78 :
    m5b_35bbba_odBoxOk 4
      ⟨1369, 1433, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_79 :
    m5b_35bbba_odBoxOk 4
      ⟨1433, 1497, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_80 :
    m5b_35bbba_odBoxOk 4
      ⟨1497, 1561, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_81 :
    m5b_35bbba_odBoxOk 4
      ⟨1561, 1625, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_82 :
    m5b_35bbba_odBoxOk 4
      ⟨1625, 1689, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_83 :
    m5b_35bbba_odBoxOk 4
      ⟨1689, 1753, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_84 :
    m5b_35bbba_odBoxOk 4
      ⟨1753, 1881, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_85 :
    m5b_35bbba_odBoxOk 4
      ⟨1881, 2009, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_86 :
    m5b_35bbba_odBoxOk 4
      ⟨2009, 2137, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_87 :
    m5b_35bbba_odBoxOk 4
      ⟨2137, 2265, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_88 :
    m5b_35bbba_odBoxOk 4
      ⟨2265, 2393, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_89 :
    m5b_35bbba_odBoxOk 4
      ⟨2393, 2521, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_90 :
    m5b_35bbba_odBoxOk 4
      ⟨2521, 2649, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_91 :
    m5b_35bbba_odBoxOk 4
      ⟨2649, 2777, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_92 :
    m5b_35bbba_odBoxOk 4
      ⟨2777, 2905, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_93 :
    m5b_35bbba_odBoxOk 4
      ⟨2905, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_35bbba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 4
      48 1
      777 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 4
      48 1
      5 1 (m5b_35bbba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_59 <|
  hr
private theorem m5b_35bbba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 4
      48 1
      777 64 m5b_35bbba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_35bbba_od4_93 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_35bbba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_35bbba_pPos m5b_35bbba_pNeg m5b_35bbba_pPosCol m5b_35bbba_pNegCol
      4090 4093 10630 10640 8000 4
      48 1
      5 1 m5b_35bbba_od4_boxes = true :=
  m5b_35bbba_od4_ok_s0 <|
  m5b_35bbba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
