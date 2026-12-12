/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18baCore

/-!
# Mixed Odd Chunk 4 for `[0.5105,0.51125]x[1.2425,1.245]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m5b_18ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18ba_od4_0 :
    m5b_18ba_odBoxOk 4
      ⟨40, 41, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_1 :
    m5b_18ba_odBoxOk 4
      ⟨41, 42, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_2 :
    m5b_18ba_odBoxOk 4
      ⟨42, 43, 8, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_3 :
    m5b_18ba_odBoxOk 4
      ⟨43, 44, 8, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_4 :
    m5b_18ba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_5 :
    m5b_18ba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_6 :
    m5b_18ba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_7 :
    m5b_18ba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_8 :
    m5b_18ba_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_9 :
    m5b_18ba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_10 :
    m5b_18ba_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_11 :
    m5b_18ba_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_12 :
    m5b_18ba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_13 :
    m5b_18ba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_14 :
    m5b_18ba_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_15 :
    m5b_18ba_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_16 :
    m5b_18ba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_17 :
    m5b_18ba_odBoxOk 4
      ⟨387, 389, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_18 :
    m5b_18ba_odBoxOk 4
      ⟨389, 391, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_19 :
    m5b_18ba_odBoxOk 4
      ⟨391, 393, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_20 :
    m5b_18ba_odBoxOk 4
      ⟨393, 395, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_21 :
    m5b_18ba_odBoxOk 4
      ⟨395, 397, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_22 :
    m5b_18ba_odBoxOk 4
      ⟨397, 401, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_23 :
    m5b_18ba_odBoxOk 4
      ⟨401, 405, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_24 :
    m5b_18ba_odBoxOk 4
      ⟨405, 409, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_25 :
    m5b_18ba_odBoxOk 4
      ⟨409, 413, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_26 :
    m5b_18ba_odBoxOk 4
      ⟨413, 417, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_27 :
    m5b_18ba_odBoxOk 4
      ⟨417, 421, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_28 :
    m5b_18ba_odBoxOk 4
      ⟨421, 429, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_29 :
    m5b_18ba_odBoxOk 4
      ⟨429, 437, 64, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_30 :
    m5b_18ba_odBoxOk 4
      ⟨437, 445, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_31 :
    m5b_18ba_odBoxOk 4
      ⟨445, 453, 64, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_32 :
    m5b_18ba_odBoxOk 4
      ⟨453, 461, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_33 :
    m5b_18ba_odBoxOk 4
      ⟨461, 469, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_34 :
    m5b_18ba_odBoxOk 4
      ⟨469, 477, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_35 :
    m5b_18ba_odBoxOk 4
      ⟨477, 485, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_36 :
    m5b_18ba_odBoxOk 4
      ⟨485, 493, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_37 :
    m5b_18ba_odBoxOk 4
      ⟨493, 501, 64, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_38 :
    m5b_18ba_odBoxOk 4
      ⟨501, 509, 64, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_39 :
    m5b_18ba_odBoxOk 4
      ⟨509, 525, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_40 :
    m5b_18ba_odBoxOk 4
      ⟨525, 541, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_41 :
    m5b_18ba_odBoxOk 4
      ⟨541, 557, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_42 :
    m5b_18ba_odBoxOk 4
      ⟨557, 573, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_43 :
    m5b_18ba_odBoxOk 4
      ⟨573, 589, 64, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_44 :
    m5b_18ba_odBoxOk 4
      ⟨589, 605, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_45 :
    m5b_18ba_odBoxOk 4
      ⟨605, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_46 :
    m5b_18ba_odBoxOk 4
      ⟨621, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_47 :
    m5b_18ba_odBoxOk 4
      ⟨637, 653, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_48 :
    m5b_18ba_odBoxOk 4
      ⟨653, 669, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_49 :
    m5b_18ba_odBoxOk 4
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_50 :
    m5b_18ba_odBoxOk 4
      ⟨685, 701, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_51 :
    m5b_18ba_odBoxOk 4
      ⟨701, 717, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_52 :
    m5b_18ba_odBoxOk 4
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_53 :
    m5b_18ba_odBoxOk 4
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_54 :
    m5b_18ba_odBoxOk 4
      ⟨749, 765, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_55 :
    m5b_18ba_odBoxOk 4
      ⟨765, 781, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_56 :
    m5b_18ba_odBoxOk 4
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_57 :
    m5b_18ba_odBoxOk 4
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_58 :
    m5b_18ba_odBoxOk 4
      ⟨813, 829, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_59 :
    m5b_18ba_odBoxOk 4
      ⟨829, 845, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_60 :
    m5b_18ba_odBoxOk 4
      ⟨845, 861, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_61 :
    m5b_18ba_odBoxOk 4
      ⟨861, 893, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_62 :
    m5b_18ba_odBoxOk 4
      ⟨893, 925, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_63 :
    m5b_18ba_odBoxOk 4
      ⟨925, 957, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_64 :
    m5b_18ba_odBoxOk 4
      ⟨957, 989, 64, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_65 :
    m5b_18ba_odBoxOk 4
      ⟨989, 1021, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_66 :
    m5b_18ba_odBoxOk 4
      ⟨1021, 1053, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_67 :
    m5b_18ba_odBoxOk 4
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_68 :
    m5b_18ba_odBoxOk 4
      ⟨1085, 1117, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_69 :
    m5b_18ba_odBoxOk 4
      ⟨1117, 1149, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_70 :
    m5b_18ba_odBoxOk 4
      ⟨1149, 1181, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_71 :
    m5b_18ba_odBoxOk 4
      ⟨1181, 1245, 64, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_72 :
    m5b_18ba_odBoxOk 4
      ⟨1245, 1309, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_73 :
    m5b_18ba_odBoxOk 4
      ⟨1309, 1373, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_74 :
    m5b_18ba_odBoxOk 4
      ⟨1373, 1437, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_75 :
    m5b_18ba_odBoxOk 4
      ⟨1437, 1501, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_76 :
    m5b_18ba_odBoxOk 4
      ⟨1501, 1565, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_77 :
    m5b_18ba_odBoxOk 4
      ⟨1565, 1629, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_78 :
    m5b_18ba_odBoxOk 4
      ⟨1629, 1693, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_79 :
    m5b_18ba_odBoxOk 4
      ⟨1693, 1757, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_80 :
    m5b_18ba_odBoxOk 4
      ⟨1757, 1885, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_81 :
    m5b_18ba_odBoxOk 4
      ⟨1885, 2013, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_82 :
    m5b_18ba_odBoxOk 4
      ⟨2013, 2141, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_83 :
    m5b_18ba_odBoxOk 4
      ⟨2141, 2269, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_84 :
    m5b_18ba_odBoxOk 4
      ⟨2269, 2397, 64, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_85 :
    m5b_18ba_odBoxOk 4
      ⟨2397, 2525, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_86 :
    m5b_18ba_odBoxOk 4
      ⟨2525, 2653, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_87 :
    m5b_18ba_odBoxOk 4
      ⟨2653, 2781, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_88 :
    m5b_18ba_odBoxOk 4
      ⟨2781, 2909, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_89 :
    m5b_18ba_odBoxOk 4
      ⟨2909, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18ba_pPos m5b_18ba_pNeg m5b_18ba_pPosCol m5b_18ba_pNegCol
      2042 2045 4970 4980 4000 4
      48 1
      845 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18ba_pPos m5b_18ba_pNeg m5b_18ba_pPosCol m5b_18ba_pNegCol
      2042 2045 4970 4980 4000 4
      48 1
      5 1 (m5b_18ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_59 <|
  hr
private theorem m5b_18ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18ba_pPos m5b_18ba_pNeg m5b_18ba_pPosCol m5b_18ba_pNegCol
      2042 2045 4970 4980 4000 4
      48 1
      845 64 m5b_18ba_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18ba_od4_89 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18ba_pPos m5b_18ba_pNeg m5b_18ba_pPosCol m5b_18ba_pNegCol
      2042 2045 4970 4980 4000 4
      48 1
      5 1 m5b_18ba_od4_boxes = true :=
  m5b_18ba_od4_ok_s0 <|
  m5b_18ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
