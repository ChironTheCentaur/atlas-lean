/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0204bbaaCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.516875]x[1.386,1.38625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t02_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t02_04bbaa_od7_0 :
    m9t02_04bbaa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_1 :
    m9t02_04bbaa_odBoxOk 7
      ⟨65, 66, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_2 :
    m9t02_04bbaa_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_3 :
    m9t02_04bbaa_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_4 :
    m9t02_04bbaa_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_5 :
    m9t02_04bbaa_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_6 :
    m9t02_04bbaa_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_7 :
    m9t02_04bbaa_odBoxOk 7
      ⟨137, 138, 16, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_8 :
    m9t02_04bbaa_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_9 :
    m9t02_04bbaa_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_10 :
    m9t02_04bbaa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_11 :
    m9t02_04bbaa_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_12 :
    m9t02_04bbaa_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_13 :
    m9t02_04bbaa_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_14 :
    m9t02_04bbaa_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_15 :
    m9t02_04bbaa_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_16 :
    m9t02_04bbaa_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_17 :
    m9t02_04bbaa_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_18 :
    m9t02_04bbaa_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_19 :
    m9t02_04bbaa_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_20 :
    m9t02_04bbaa_odBoxOk 7
      ⟨569, 571, 64, 40, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_21 :
    m9t02_04bbaa_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_22 :
    m9t02_04bbaa_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_23 :
    m9t02_04bbaa_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_24 :
    m9t02_04bbaa_odBoxOk 7
      ⟨577, 581, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_25 :
    m9t02_04bbaa_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_26 :
    m9t02_04bbaa_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_27 :
    m9t02_04bbaa_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_28 :
    m9t02_04bbaa_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_29 :
    m9t02_04bbaa_odBoxOk 7
      ⟨597, 605, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_30 :
    m9t02_04bbaa_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_31 :
    m9t02_04bbaa_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_32 :
    m9t02_04bbaa_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_33 :
    m9t02_04bbaa_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_34 :
    m9t02_04bbaa_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_35 :
    m9t02_04bbaa_odBoxOk 7
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_36 :
    m9t02_04bbaa_odBoxOk 7
      ⟨653, 669, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_37 :
    m9t02_04bbaa_odBoxOk 7
      ⟨669, 685, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_38 :
    m9t02_04bbaa_odBoxOk 7
      ⟨685, 701, 64, 38, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_39 :
    m9t02_04bbaa_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_40 :
    m9t02_04bbaa_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_41 :
    m9t02_04bbaa_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_42 :
    m9t02_04bbaa_odBoxOk 7
      ⟨749, 765, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_43 :
    m9t02_04bbaa_odBoxOk 7
      ⟨765, 781, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_44 :
    m9t02_04bbaa_odBoxOk 7
      ⟨781, 797, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_45 :
    m9t02_04bbaa_odBoxOk 7
      ⟨797, 813, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_46 :
    m9t02_04bbaa_odBoxOk 7
      ⟨813, 845, 64, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_47 :
    m9t02_04bbaa_odBoxOk 7
      ⟨845, 877, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_48 :
    m9t02_04bbaa_odBoxOk 7
      ⟨877, 909, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_49 :
    m9t02_04bbaa_odBoxOk 7
      ⟨909, 941, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_50 :
    m9t02_04bbaa_odBoxOk 7
      ⟨941, 973, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_51 :
    m9t02_04bbaa_odBoxOk 7
      ⟨973, 1005, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_52 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1005, 1037, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_53 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1037, 1069, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_54 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1069, 1101, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_55 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1101, 1133, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_56 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1133, 1165, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_57 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1165, 1197, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_58 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1197, 1229, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_59 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1229, 1261, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_60 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1261, 1293, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_61 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1293, 1325, 64, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_62 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1325, 1389, 64, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_63 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1389, 1453, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_64 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1453, 1517, 64, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_65 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1517, 1581, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_66 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1581, 1645, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_67 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1645, 1709, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_68 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1709, 1773, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_69 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1773, 1837, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_70 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1837, 1901, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_71 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1901, 1965, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_72 :
    m9t02_04bbaa_odBoxOk 7
      ⟨1965, 2029, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_73 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2029, 2093, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_74 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2093, 2157, 64, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_75 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2157, 2285, 64, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_76 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2285, 2413, 64, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_77 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2413, 2541, 64, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_78 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2541, 2669, 64, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_79 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2669, 2797, 64, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_80 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2797, 2925, 64, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_81 :
    m9t02_04bbaa_odBoxOk 7
      ⟨2925, 3072, 64, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t02_04bbaa_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 7
      48 1
      1261 64 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 7
      48 1
      8 1 (m9t02_04bbaa_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_59 <|
  hr
private theorem m9t02_04bbaa_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 7
      48 1
      1261 64 m9t02_04bbaa_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t02_04bbaa_od7_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t02_04bbaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t02_04bbaa_pPos m9t02_04bbaa_pNeg m9t02_04bbaa_pPosCol m9t02_04bbaa_pNegCol
      4134 4135 11088 11090 8000 7
      48 1
      8 1 m9t02_04bbaa_od7_boxes = true :=
  m9t02_04bbaa_od7_ok_s0 <|
  m9t02_04bbaa_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
