/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA07bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.5165,0.51675]x[1.365469,1.36625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9aaa_07bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_07bba_od7_0 :
    m9aaa_07bba_odBoxOk 7
      ⟨128, 129, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_1 :
    m9aaa_07bba_odBoxOk 7
      ⟨129, 130, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_2 :
    m9aaa_07bba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_3 :
    m9aaa_07bba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_4 :
    m9aaa_07bba_odBoxOk 7
      ⟨132, 133, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_5 :
    m9aaa_07bba_odBoxOk 7
      ⟨133, 134, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_6 :
    m9aaa_07bba_odBoxOk 7
      ⟨134, 135, 16, 40, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_7 :
    m9aaa_07bba_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_8 :
    m9aaa_07bba_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_9 :
    m9aaa_07bba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_10 :
    m9aaa_07bba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_11 :
    m9aaa_07bba_odBoxOk 7
      ⟨274, 275, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_12 :
    m9aaa_07bba_odBoxOk 7
      ⟨275, 276, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_13 :
    m9aaa_07bba_odBoxOk 7
      ⟨276, 277, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_14 :
    m9aaa_07bba_odBoxOk 7
      ⟨554, 555, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_15 :
    m9aaa_07bba_odBoxOk 7
      ⟨555, 556, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_16 :
    m9aaa_07bba_odBoxOk 7
      ⟨556, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_17 :
    m9aaa_07bba_odBoxOk 7
      ⟨557, 558, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_18 :
    m9aaa_07bba_odBoxOk 7
      ⟨558, 559, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_19 :
    m9aaa_07bba_odBoxOk 7
      ⟨559, 560, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_20 :
    m9aaa_07bba_odBoxOk 7
      ⟨560, 561, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_21 :
    m9aaa_07bba_odBoxOk 7
      ⟨561, 562, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_22 :
    m9aaa_07bba_odBoxOk 7
      ⟨562, 563, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_23 :
    m9aaa_07bba_odBoxOk 7
      ⟨563, 564, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_24 :
    m9aaa_07bba_odBoxOk 7
      ⟨564, 565, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_25 :
    m9aaa_07bba_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_26 :
    m9aaa_07bba_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_27 :
    m9aaa_07bba_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_28 :
    m9aaa_07bba_odBoxOk 7
      ⟨568, 569, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_29 :
    m9aaa_07bba_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_30 :
    m9aaa_07bba_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_31 :
    m9aaa_07bba_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_32 :
    m9aaa_07bba_odBoxOk 7
      ⟨575, 577, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_33 :
    m9aaa_07bba_odBoxOk 7
      ⟨577, 579, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_34 :
    m9aaa_07bba_odBoxOk 7
      ⟨579, 581, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_35 :
    m9aaa_07bba_odBoxOk 7
      ⟨581, 585, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_36 :
    m9aaa_07bba_odBoxOk 7
      ⟨585, 589, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_37 :
    m9aaa_07bba_odBoxOk 7
      ⟨589, 593, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_38 :
    m9aaa_07bba_odBoxOk 7
      ⟨593, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_39 :
    m9aaa_07bba_odBoxOk 7
      ⟨597, 601, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_40 :
    m9aaa_07bba_odBoxOk 7
      ⟨601, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_41 :
    m9aaa_07bba_odBoxOk 7
      ⟨605, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_42 :
    m9aaa_07bba_odBoxOk 7
      ⟨609, 617, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_43 :
    m9aaa_07bba_odBoxOk 7
      ⟨617, 625, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_44 :
    m9aaa_07bba_odBoxOk 7
      ⟨625, 633, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_45 :
    m9aaa_07bba_odBoxOk 7
      ⟨633, 641, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_46 :
    m9aaa_07bba_odBoxOk 7
      ⟨641, 649, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_47 :
    m9aaa_07bba_odBoxOk 7
      ⟨649, 657, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_48 :
    m9aaa_07bba_odBoxOk 7
      ⟨657, 665, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_49 :
    m9aaa_07bba_odBoxOk 7
      ⟨665, 673, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_50 :
    m9aaa_07bba_odBoxOk 7
      ⟨673, 689, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_51 :
    m9aaa_07bba_odBoxOk 7
      ⟨689, 705, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_52 :
    m9aaa_07bba_odBoxOk 7
      ⟨705, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_53 :
    m9aaa_07bba_odBoxOk 7
      ⟨721, 737, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_54 :
    m9aaa_07bba_odBoxOk 7
      ⟨737, 753, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_55 :
    m9aaa_07bba_odBoxOk 7
      ⟨753, 769, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_56 :
    m9aaa_07bba_odBoxOk 7
      ⟨769, 785, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_57 :
    m9aaa_07bba_odBoxOk 7
      ⟨785, 801, 64, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_58 :
    m9aaa_07bba_odBoxOk 7
      ⟨801, 817, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_59 :
    m9aaa_07bba_odBoxOk 7
      ⟨817, 833, 64, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_60 :
    m9aaa_07bba_odBoxOk 7
      ⟨833, 849, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_61 :
    m9aaa_07bba_odBoxOk 7
      ⟨849, 881, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_62 :
    m9aaa_07bba_odBoxOk 7
      ⟨881, 913, 64, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_63 :
    m9aaa_07bba_odBoxOk 7
      ⟨913, 945, 64, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_64 :
    m9aaa_07bba_odBoxOk 7
      ⟨945, 977, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_65 :
    m9aaa_07bba_odBoxOk 7
      ⟨977, 1009, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_66 :
    m9aaa_07bba_odBoxOk 7
      ⟨1009, 1041, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_67 :
    m9aaa_07bba_odBoxOk 7
      ⟨1041, 1073, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_68 :
    m9aaa_07bba_odBoxOk 7
      ⟨1073, 1105, 64, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_69 :
    m9aaa_07bba_odBoxOk 7
      ⟨1105, 1137, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_70 :
    m9aaa_07bba_odBoxOk 7
      ⟨1137, 1169, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_71 :
    m9aaa_07bba_odBoxOk 7
      ⟨1169, 1233, 64, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_72 :
    m9aaa_07bba_odBoxOk 7
      ⟨1233, 1297, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_73 :
    m9aaa_07bba_odBoxOk 7
      ⟨1297, 1361, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_74 :
    m9aaa_07bba_odBoxOk 7
      ⟨1361, 1425, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_75 :
    m9aaa_07bba_odBoxOk 7
      ⟨1425, 1489, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_76 :
    m9aaa_07bba_odBoxOk 7
      ⟨1489, 1553, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_77 :
    m9aaa_07bba_odBoxOk 7
      ⟨1553, 1617, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_78 :
    m9aaa_07bba_odBoxOk 7
      ⟨1617, 1681, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_79 :
    m9aaa_07bba_odBoxOk 7
      ⟨1681, 1809, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_80 :
    m9aaa_07bba_odBoxOk 7
      ⟨1809, 1937, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_81 :
    m9aaa_07bba_odBoxOk 7
      ⟨1937, 2065, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_82 :
    m9aaa_07bba_odBoxOk 7
      ⟨2065, 2193, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_83 :
    m9aaa_07bba_odBoxOk 7
      ⟨2193, 2321, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_84 :
    m9aaa_07bba_odBoxOk 7
      ⟨2321, 2449, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_85 :
    m9aaa_07bba_odBoxOk 7
      ⟨2449, 2577, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_86 :
    m9aaa_07bba_odBoxOk 7
      ⟨2577, 2833, 64, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_87 :
    m9aaa_07bba_odBoxOk 7
      ⟨2833, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_07bba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 7
      48 1
      833 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 7
      48 1
      8 1 (m9aaa_07bba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_59 <|
  hr
private theorem m9aaa_07bba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 7
      48 1
      833 64 m9aaa_07bba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_07bba_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_07bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_07bba_pPos m9aaa_07bba_pNeg m9aaa_07bba_pPosCol m9aaa_07bba_pNegCol
      16528 16536 43695 43720 32000 7
      48 1
      8 1 m9aaa_07bba_od7_boxes = true :=
  m9aaa_07bba_od7_ok_s0 <|
  m9aaa_07bba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
