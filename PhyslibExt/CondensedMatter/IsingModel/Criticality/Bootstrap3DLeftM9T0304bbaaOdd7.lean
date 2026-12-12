/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbaaCore

/-!
# Mixed Odd Chunk 7 for `[0.51675,0.516875]x[1.388,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t03_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbaa_od7_0 :
    m9t03_04bbaa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_1 :
    m9t03_04bbaa_odBoxOk 7
      ⟨65, 66, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_2 :
    m9t03_04bbaa_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_3 :
    m9t03_04bbaa_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_4 :
    m9t03_04bbaa_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_5 :
    m9t03_04bbaa_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_6 :
    m9t03_04bbaa_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_7 :
    m9t03_04bbaa_odBoxOk 7
      ⟨137, 138, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_8 :
    m9t03_04bbaa_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_9 :
    m9t03_04bbaa_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_10 :
    m9t03_04bbaa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_11 :
    m9t03_04bbaa_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_12 :
    m9t03_04bbaa_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_13 :
    m9t03_04bbaa_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_14 :
    m9t03_04bbaa_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_15 :
    m9t03_04bbaa_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_16 :
    m9t03_04bbaa_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_17 :
    m9t03_04bbaa_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_18 :
    m9t03_04bbaa_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_19 :
    m9t03_04bbaa_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_20 :
    m9t03_04bbaa_odBoxOk 7
      ⟨569, 571, 64, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_21 :
    m9t03_04bbaa_odBoxOk 7
      ⟨571, 573, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_22 :
    m9t03_04bbaa_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_23 :
    m9t03_04bbaa_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_24 :
    m9t03_04bbaa_odBoxOk 7
      ⟨577, 581, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_25 :
    m9t03_04bbaa_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_26 :
    m9t03_04bbaa_odBoxOk 7
      ⟨585, 589, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_27 :
    m9t03_04bbaa_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_28 :
    m9t03_04bbaa_odBoxOk 7
      ⟨593, 597, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_29 :
    m9t03_04bbaa_odBoxOk 7
      ⟨597, 605, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_30 :
    m9t03_04bbaa_odBoxOk 7
      ⟨605, 613, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_31 :
    m9t03_04bbaa_odBoxOk 7
      ⟨613, 621, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_32 :
    m9t03_04bbaa_odBoxOk 7
      ⟨621, 629, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_33 :
    m9t03_04bbaa_odBoxOk 7
      ⟨629, 637, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_34 :
    m9t03_04bbaa_odBoxOk 7
      ⟨637, 645, 64, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_35 :
    m9t03_04bbaa_odBoxOk 7
      ⟨645, 661, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_36 :
    m9t03_04bbaa_odBoxOk 7
      ⟨661, 677, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_37 :
    m9t03_04bbaa_odBoxOk 7
      ⟨677, 693, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_38 :
    m9t03_04bbaa_odBoxOk 7
      ⟨693, 709, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_39 :
    m9t03_04bbaa_odBoxOk 7
      ⟨709, 725, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_40 :
    m9t03_04bbaa_odBoxOk 7
      ⟨725, 741, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_41 :
    m9t03_04bbaa_odBoxOk 7
      ⟨741, 757, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_42 :
    m9t03_04bbaa_odBoxOk 7
      ⟨757, 773, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_43 :
    m9t03_04bbaa_odBoxOk 7
      ⟨773, 789, 64, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_44 :
    m9t03_04bbaa_odBoxOk 7
      ⟨789, 821, 64, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_45 :
    m9t03_04bbaa_odBoxOk 7
      ⟨821, 853, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_46 :
    m9t03_04bbaa_odBoxOk 7
      ⟨853, 885, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_47 :
    m9t03_04bbaa_odBoxOk 7
      ⟨885, 917, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_48 :
    m9t03_04bbaa_odBoxOk 7
      ⟨917, 949, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_49 :
    m9t03_04bbaa_odBoxOk 7
      ⟨949, 981, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_50 :
    m9t03_04bbaa_odBoxOk 7
      ⟨981, 1013, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_51 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1013, 1045, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_52 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1045, 1077, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_53 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1077, 1109, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_54 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1109, 1141, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_55 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1141, 1173, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_56 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1173, 1205, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_57 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1205, 1237, 64, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_58 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1237, 1269, 64, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_59 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1269, 1333, 64, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_60 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1333, 1397, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_61 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1397, 1461, 64, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_62 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1461, 1525, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_63 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1525, 1589, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_64 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1589, 1653, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_65 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1653, 1717, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_66 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1717, 1781, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_67 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1781, 1845, 64, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_68 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1845, 1909, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_69 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1909, 1973, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_70 :
    m9t03_04bbaa_odBoxOk 7
      ⟨1973, 2037, 64, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_71 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2037, 2101, 64, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_72 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2101, 2229, 64, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_73 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2229, 2357, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_74 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2357, 2485, 64, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_75 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2485, 2613, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_76 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2613, 2741, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_77 :
    m9t03_04bbaa_odBoxOk 7
      ⟨2741, 2869, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_78 :
    m9t03_04bbaa_odBoxOk 7
      ⟨5738, 5941, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od7_79 :
    m9t03_04bbaa_odBoxOk 7
      ⟨5941, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbaa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 7
      48 1 8 1 m9t03_04bbaa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od7_79 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
