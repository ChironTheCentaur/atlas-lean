/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5B18bbaCore

/-!
# Mixed Odd Chunk 7 for `[0.51125,0.512]x[1.2425,1.24375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m5b_18bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5b_18bba_od7_0 :
    m5b_18bba_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 4, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_1 :
    m5b_18bba_odBoxOk 7
      ⟨130, 131, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_2 :
    m5b_18bba_odBoxOk 7
      ⟨131, 132, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_3 :
    m5b_18bba_odBoxOk 7
      ⟨264, 265, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_4 :
    m5b_18bba_odBoxOk 7
      ⟨265, 266, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_5 :
    m5b_18bba_odBoxOk 7
      ⟨266, 267, 32, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_6 :
    m5b_18bba_odBoxOk 7
      ⟨267, 268, 32, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_7 :
    m5b_18bba_odBoxOk 7
      ⟨536, 537, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_8 :
    m5b_18bba_odBoxOk 7
      ⟨537, 538, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_9 :
    m5b_18bba_odBoxOk 7
      ⟨538, 539, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_10 :
    m5b_18bba_odBoxOk 7
      ⟨539, 540, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_11 :
    m5b_18bba_odBoxOk 7
      ⟨540, 541, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_12 :
    m5b_18bba_odBoxOk 7
      ⟨541, 543, 64, 40, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_13 :
    m5b_18bba_odBoxOk 7
      ⟨543, 545, 64, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_14 :
    m5b_18bba_odBoxOk 7
      ⟨545, 547, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_15 :
    m5b_18bba_odBoxOk 7
      ⟨547, 549, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_16 :
    m5b_18bba_odBoxOk 7
      ⟨549, 551, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_17 :
    m5b_18bba_odBoxOk 7
      ⟨551, 553, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_18 :
    m5b_18bba_odBoxOk 7
      ⟨553, 557, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_19 :
    m5b_18bba_odBoxOk 7
      ⟨557, 561, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_20 :
    m5b_18bba_odBoxOk 7
      ⟨561, 565, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_21 :
    m5b_18bba_odBoxOk 7
      ⟨565, 569, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_22 :
    m5b_18bba_odBoxOk 7
      ⟨569, 573, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_23 :
    m5b_18bba_odBoxOk 7
      ⟨573, 577, 64, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_24 :
    m5b_18bba_odBoxOk 7
      ⟨577, 581, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_25 :
    m5b_18bba_odBoxOk 7
      ⟨581, 585, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_26 :
    m5b_18bba_odBoxOk 7
      ⟨585, 589, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_27 :
    m5b_18bba_odBoxOk 7
      ⟨589, 597, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_28 :
    m5b_18bba_odBoxOk 7
      ⟨597, 605, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_29 :
    m5b_18bba_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_30 :
    m5b_18bba_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_31 :
    m5b_18bba_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_32 :
    m5b_18bba_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_33 :
    m5b_18bba_odBoxOk 7
      ⟨637, 645, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_34 :
    m5b_18bba_odBoxOk 7
      ⟨645, 653, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_35 :
    m5b_18bba_odBoxOk 7
      ⟨653, 661, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_36 :
    m5b_18bba_odBoxOk 7
      ⟨661, 669, 64, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_37 :
    m5b_18bba_odBoxOk 7
      ⟨669, 685, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_38 :
    m5b_18bba_odBoxOk 7
      ⟨685, 701, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_39 :
    m5b_18bba_odBoxOk 7
      ⟨701, 717, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_40 :
    m5b_18bba_odBoxOk 7
      ⟨717, 733, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_41 :
    m5b_18bba_odBoxOk 7
      ⟨733, 749, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_42 :
    m5b_18bba_odBoxOk 7
      ⟨749, 765, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_43 :
    m5b_18bba_odBoxOk 7
      ⟨765, 781, 64, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_44 :
    m5b_18bba_odBoxOk 7
      ⟨781, 797, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_45 :
    m5b_18bba_odBoxOk 7
      ⟨797, 813, 64, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_46 :
    m5b_18bba_odBoxOk 7
      ⟨813, 829, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_47 :
    m5b_18bba_odBoxOk 7
      ⟨829, 861, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_48 :
    m5b_18bba_odBoxOk 7
      ⟨861, 893, 64, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_49 :
    m5b_18bba_odBoxOk 7
      ⟨893, 925, 64, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_50 :
    m5b_18bba_odBoxOk 7
      ⟨925, 957, 64, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_51 :
    m5b_18bba_odBoxOk 7
      ⟨957, 989, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_52 :
    m5b_18bba_odBoxOk 7
      ⟨989, 1021, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_53 :
    m5b_18bba_odBoxOk 7
      ⟨1021, 1053, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_54 :
    m5b_18bba_odBoxOk 7
      ⟨1053, 1085, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_55 :
    m5b_18bba_odBoxOk 7
      ⟨1085, 1117, 64, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_56 :
    m5b_18bba_odBoxOk 7
      ⟨1117, 1149, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_57 :
    m5b_18bba_odBoxOk 7
      ⟨1149, 1213, 64, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_58 :
    m5b_18bba_odBoxOk 7
      ⟨1213, 1277, 64, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_59 :
    m5b_18bba_odBoxOk 7
      ⟨1277, 1341, 64, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_60 :
    m5b_18bba_odBoxOk 7
      ⟨1341, 1405, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_61 :
    m5b_18bba_odBoxOk 7
      ⟨1405, 1469, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_62 :
    m5b_18bba_odBoxOk 7
      ⟨1469, 1533, 64, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_63 :
    m5b_18bba_odBoxOk 7
      ⟨1533, 1597, 64, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_64 :
    m5b_18bba_odBoxOk 7
      ⟨1597, 1661, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_65 :
    m5b_18bba_odBoxOk 7
      ⟨1661, 1725, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_66 :
    m5b_18bba_odBoxOk 7
      ⟨1725, 1789, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_67 :
    m5b_18bba_odBoxOk 7
      ⟨1789, 1853, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_68 :
    m5b_18bba_odBoxOk 7
      ⟨1853, 1981, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_69 :
    m5b_18bba_odBoxOk 7
      ⟨1981, 2109, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_70 :
    m5b_18bba_odBoxOk 7
      ⟨2109, 2237, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_71 :
    m5b_18bba_odBoxOk 7
      ⟨2237, 2365, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_72 :
    m5b_18bba_odBoxOk 7
      ⟨2365, 2493, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_73 :
    m5b_18bba_odBoxOk 7
      ⟨2493, 2621, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_74 :
    m5b_18bba_odBoxOk 7
      ⟨2621, 2749, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_75 :
    m5b_18bba_odBoxOk 7
      ⟨2749, 2877, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5b_18bba_od7_76 :
    m5b_18bba_odBoxOk 7
      ⟨2877, 3072, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
theorem m5b_18bba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m5b_18bba_pPos m5b_18bba_pNeg m5b_18bba_pPosCol m5b_18bba_pNegCol
      2045 2048 4970 4975 4000 7
      48 1 8 1 m5b_18bba_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5b_18bba_od7_76 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
