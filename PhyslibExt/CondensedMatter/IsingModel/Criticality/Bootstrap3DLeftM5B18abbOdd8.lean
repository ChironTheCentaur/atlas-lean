/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18abbCore

/-!
# Mixed Odd Chunk 8 for `[0.51125,0.512]x[1.24125,1.2425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m5b_18abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18abb_od8_0 :
    m5b_18abb_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_1 :
    m5b_18abb_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_2 :
    m5b_18abb_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_3 :
    m5b_18abb_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_4 :
    m5b_18abb_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_5 :
    m5b_18abb_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_6 :
    m5b_18abb_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_7 :
    m5b_18abb_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_8 :
    m5b_18abb_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_9 :
    m5b_18abb_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_10 :
    m5b_18abb_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_11 :
    m5b_18abb_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_12 :
    m5b_18abb_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_13 :
    m5b_18abb_odBoxOk 8
      ⟨320, 321, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_14 :
    m5b_18abb_odBoxOk 8
      ⟨321, 322, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_15 :
    m5b_18abb_odBoxOk 8
      ⟨322, 323, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_16 :
    m5b_18abb_odBoxOk 8
      ⟨646, 647, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_17 :
    m5b_18abb_odBoxOk 8
      ⟨647, 648, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_18 :
    m5b_18abb_odBoxOk 8
      ⟨648, 649, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_19 :
    m5b_18abb_odBoxOk 8
      ⟨649, 650, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_20 :
    m5b_18abb_odBoxOk 8
      ⟨650, 651, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_21 :
    m5b_18abb_odBoxOk 8
      ⟨651, 652, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_22 :
    m5b_18abb_odBoxOk 8
      ⟨326, 327, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_23 :
    m5b_18abb_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_24 :
    m5b_18abb_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_25 :
    m5b_18abb_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_26 :
    m5b_18abb_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_27 :
    m5b_18abb_odBoxOk 8
      ⟨331, 333, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_28 :
    m5b_18abb_odBoxOk 8
      ⟨333, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_29 :
    m5b_18abb_odBoxOk 8
      ⟨335, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_30 :
    m5b_18abb_odBoxOk 8
      ⟨337, 339, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_31 :
    m5b_18abb_odBoxOk 8
      ⟨339, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_32 :
    m5b_18abb_odBoxOk 8
      ⟨341, 343, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_33 :
    m5b_18abb_odBoxOk 8
      ⟨343, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_34 :
    m5b_18abb_odBoxOk 8
      ⟨345, 349, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_35 :
    m5b_18abb_odBoxOk 8
      ⟨349, 353, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_36 :
    m5b_18abb_odBoxOk 8
      ⟨353, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_37 :
    m5b_18abb_odBoxOk 8
      ⟨357, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_38 :
    m5b_18abb_odBoxOk 8
      ⟨361, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_39 :
    m5b_18abb_odBoxOk 8
      ⟨365, 369, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_40 :
    m5b_18abb_odBoxOk 8
      ⟨369, 373, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_41 :
    m5b_18abb_odBoxOk 8
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_42 :
    m5b_18abb_odBoxOk 8
      ⟨377, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_43 :
    m5b_18abb_odBoxOk 8
      ⟨381, 385, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_44 :
    m5b_18abb_odBoxOk 8
      ⟨385, 389, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_45 :
    m5b_18abb_odBoxOk 8
      ⟨389, 397, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_46 :
    m5b_18abb_odBoxOk 8
      ⟨397, 405, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_47 :
    m5b_18abb_odBoxOk 8
      ⟨405, 413, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_48 :
    m5b_18abb_odBoxOk 8
      ⟨413, 421, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_49 :
    m5b_18abb_odBoxOk 8
      ⟨421, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_50 :
    m5b_18abb_odBoxOk 8
      ⟨429, 437, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_51 :
    m5b_18abb_odBoxOk 8
      ⟨437, 445, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_52 :
    m5b_18abb_odBoxOk 8
      ⟨445, 453, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_53 :
    m5b_18abb_odBoxOk 8
      ⟨453, 461, 32, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_54 :
    m5b_18abb_odBoxOk 8
      ⟨461, 469, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_55 :
    m5b_18abb_odBoxOk 8
      ⟨469, 477, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_56 :
    m5b_18abb_odBoxOk 8
      ⟨477, 485, 32, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_57 :
    m5b_18abb_odBoxOk 8
      ⟨485, 493, 32, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_58 :
    m5b_18abb_odBoxOk 8
      ⟨493, 509, 32, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_59 :
    m5b_18abb_odBoxOk 8
      ⟨509, 525, 32, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_60 :
    m5b_18abb_odBoxOk 8
      ⟨525, 541, 32, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_61 :
    m5b_18abb_odBoxOk 8
      ⟨541, 557, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_62 :
    m5b_18abb_odBoxOk 8
      ⟨557, 573, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_63 :
    m5b_18abb_odBoxOk 8
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_64 :
    m5b_18abb_odBoxOk 8
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_65 :
    m5b_18abb_odBoxOk 8
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_66 :
    m5b_18abb_odBoxOk 8
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_67 :
    m5b_18abb_odBoxOk 8
      ⟨637, 669, 32, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_68 :
    m5b_18abb_odBoxOk 8
      ⟨669, 701, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_69 :
    m5b_18abb_odBoxOk 8
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_70 :
    m5b_18abb_odBoxOk 8
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_71 :
    m5b_18abb_odBoxOk 8
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_72 :
    m5b_18abb_odBoxOk 8
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_73 :
    m5b_18abb_odBoxOk 8
      ⟨829, 861, 32, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_74 :
    m5b_18abb_odBoxOk 8
      ⟨861, 893, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_75 :
    m5b_18abb_odBoxOk 8
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_76 :
    m5b_18abb_odBoxOk 8
      ⟨925, 989, 32, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_77 :
    m5b_18abb_odBoxOk 8
      ⟨989, 1053, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_78 :
    m5b_18abb_odBoxOk 8
      ⟨1053, 1117, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_79 :
    m5b_18abb_odBoxOk 8
      ⟨1117, 1181, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_80 :
    m5b_18abb_odBoxOk 8
      ⟨1181, 1245, 32, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_81 :
    m5b_18abb_odBoxOk 8
      ⟨1245, 1309, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_82 :
    m5b_18abb_odBoxOk 8
      ⟨1309, 1373, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_83 :
    m5b_18abb_odBoxOk 8
      ⟨1373, 1437, 32, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_84 :
    m5b_18abb_odBoxOk 8
      ⟨1437, 1536, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18abb_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 8
      48 1
      525 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 8
      48 1
      9 1 (m5b_18abb_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_59 <|
  hr
private theorem m5b_18abb_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 8
      48 1
      525 32 m5b_18abb_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18abb_od8_84 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m5b_18abb_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18abb_pPos m5b_18abb_pNeg m5b_18abb_pPosCol m5b_18abb_pNegCol
      2045 2048 4965 4970 4000 8
      48 1
      9 1 m5b_18abb_od8_boxes = true :=
  m5b_18abb_od8_ok_s0 <|
  m5b_18abb_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
