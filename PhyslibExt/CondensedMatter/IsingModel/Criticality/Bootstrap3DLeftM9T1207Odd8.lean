/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1207Core

/-!
# Mixed Odd Chunk 8 for `[0.516,0.517]x[1.4075,1.408]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t12_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_07_od8_0 :
    m9t12_07_odBoxOk 8
      ⟨72, 73, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_1 :
    m9t12_07_odBoxOk 8
      ⟨73, 74, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_2 :
    m9t12_07_odBoxOk 8
      ⟨148, 149, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_3 :
    m9t12_07_odBoxOk 8
      ⟨149, 150, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_4 :
    m9t12_07_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_5 :
    m9t12_07_odBoxOk 8
      ⟨151, 152, 16, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_6 :
    m9t12_07_odBoxOk 8
      ⟨152, 153, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_7 :
    m9t12_07_odBoxOk 8
      ⟨153, 154, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_8 :
    m9t12_07_odBoxOk 8
      ⟨154, 155, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_9 :
    m9t12_07_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_10 :
    m9t12_07_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_11 :
    m9t12_07_odBoxOk 8
      ⟨312, 313, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_12 :
    m9t12_07_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_13 :
    m9t12_07_odBoxOk 8
      ⟨314, 315, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_14 :
    m9t12_07_odBoxOk 8
      ⟨315, 316, 32, 39, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_15 :
    m9t12_07_odBoxOk 8
      ⟨632, 633, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_16 :
    m9t12_07_odBoxOk 8
      ⟨633, 634, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_17 :
    m9t12_07_odBoxOk 8
      ⟨634, 635, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_18 :
    m9t12_07_odBoxOk 8
      ⟨635, 636, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_19 :
    m9t12_07_odBoxOk 8
      ⟨636, 637, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_20 :
    m9t12_07_odBoxOk 8
      ⟨637, 638, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_21 :
    m9t12_07_odBoxOk 8
      ⟨638, 639, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_22 :
    m9t12_07_odBoxOk 8
      ⟨639, 641, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_23 :
    m9t12_07_odBoxOk 8
      ⟨641, 643, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_24 :
    m9t12_07_odBoxOk 8
      ⟨643, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_25 :
    m9t12_07_odBoxOk 8
      ⟨645, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_26 :
    m9t12_07_odBoxOk 8
      ⟨647, 649, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_27 :
    m9t12_07_odBoxOk 8
      ⟨649, 653, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_28 :
    m9t12_07_odBoxOk 8
      ⟨653, 657, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_29 :
    m9t12_07_odBoxOk 8
      ⟨657, 661, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_30 :
    m9t12_07_odBoxOk 8
      ⟨661, 665, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_31 :
    m9t12_07_odBoxOk 8
      ⟨665, 669, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_32 :
    m9t12_07_odBoxOk 8
      ⟨669, 673, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_33 :
    m9t12_07_odBoxOk 8
      ⟨673, 681, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_34 :
    m9t12_07_odBoxOk 8
      ⟨681, 689, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_35 :
    m9t12_07_odBoxOk 8
      ⟨689, 697, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_36 :
    m9t12_07_odBoxOk 8
      ⟨697, 705, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_37 :
    m9t12_07_odBoxOk 8
      ⟨705, 713, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_38 :
    m9t12_07_odBoxOk 8
      ⟨713, 721, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_39 :
    m9t12_07_odBoxOk 8
      ⟨721, 729, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_40 :
    m9t12_07_odBoxOk 8
      ⟨729, 745, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_41 :
    m9t12_07_odBoxOk 8
      ⟨745, 761, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_42 :
    m9t12_07_odBoxOk 8
      ⟨761, 777, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_43 :
    m9t12_07_odBoxOk 8
      ⟨777, 793, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_44 :
    m9t12_07_odBoxOk 8
      ⟨793, 809, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_45 :
    m9t12_07_odBoxOk 8
      ⟨809, 825, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_46 :
    m9t12_07_odBoxOk 8
      ⟨825, 841, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_47 :
    m9t12_07_odBoxOk 8
      ⟨841, 857, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_48 :
    m9t12_07_odBoxOk 8
      ⟨857, 873, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_49 :
    m9t12_07_odBoxOk 8
      ⟨873, 905, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_50 :
    m9t12_07_odBoxOk 8
      ⟨905, 937, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_51 :
    m9t12_07_odBoxOk 8
      ⟨937, 969, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_52 :
    m9t12_07_odBoxOk 8
      ⟨969, 1001, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_53 :
    m9t12_07_odBoxOk 8
      ⟨1001, 1033, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_54 :
    m9t12_07_odBoxOk 8
      ⟨1033, 1065, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_55 :
    m9t12_07_odBoxOk 8
      ⟨1065, 1097, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_56 :
    m9t12_07_odBoxOk 8
      ⟨1097, 1129, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_57 :
    m9t12_07_odBoxOk 8
      ⟨1129, 1161, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_58 :
    m9t12_07_odBoxOk 8
      ⟨1161, 1225, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_59 :
    m9t12_07_odBoxOk 8
      ⟨1225, 1289, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_60 :
    m9t12_07_odBoxOk 8
      ⟨1289, 1353, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_61 :
    m9t12_07_odBoxOk 8
      ⟨1353, 1417, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_62 :
    m9t12_07_odBoxOk 8
      ⟨1417, 1481, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_63 :
    m9t12_07_odBoxOk 8
      ⟨1481, 1545, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_64 :
    m9t12_07_odBoxOk 8
      ⟨1545, 1609, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_65 :
    m9t12_07_odBoxOk 8
      ⟨1609, 1673, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_66 :
    m9t12_07_odBoxOk 8
      ⟨1673, 1801, 64, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_67 :
    m9t12_07_odBoxOk 8
      ⟨1801, 1929, 64, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_68 :
    m9t12_07_odBoxOk 8
      ⟨1929, 2057, 64, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_69 :
    m9t12_07_odBoxOk 8
      ⟨2057, 2185, 64, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_70 :
    m9t12_07_odBoxOk 8
      ⟨2185, 2313, 64, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_71 :
    m9t12_07_odBoxOk 8
      ⟨2313, 2441, 64, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_72 :
    m9t12_07_odBoxOk 8
      ⟨2441, 2569, 64, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_73 :
    m9t12_07_odBoxOk 8
      ⟨2569, 2697, 64, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_74 :
    m9t12_07_odBoxOk 8
      ⟨2697, 2953, 64, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od8_75 :
    m9t12_07_odBoxOk 8
      ⟨2953, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9t12_07_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 8
      48 1 9 1 m9t12_07_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od8_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
