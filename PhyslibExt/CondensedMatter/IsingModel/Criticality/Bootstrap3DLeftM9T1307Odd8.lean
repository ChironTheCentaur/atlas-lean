/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1307Core

/-!
# Mixed Odd Chunk 8 for `[0.516,0.517]x[1.4095,1.41]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `m9t13_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t13_07_od8_0 :
    m9t13_07_odBoxOk 8
      ⟨72, 73, 8, 39, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_1 :
    m9t13_07_odBoxOk 8
      ⟨73, 74, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_2 :
    m9t13_07_odBoxOk 8
      ⟨74, 75, 8, 39, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_3 :
    m9t13_07_odBoxOk 8
      ⟨150, 151, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_4 :
    m9t13_07_odBoxOk 8
      ⟨151, 152, 16, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_5 :
    m9t13_07_odBoxOk 8
      ⟨152, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_6 :
    m9t13_07_odBoxOk 8
      ⟨153, 154, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_7 :
    m9t13_07_odBoxOk 8
      ⟨154, 155, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_8 :
    m9t13_07_odBoxOk 8
      ⟨310, 311, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_9 :
    m9t13_07_odBoxOk 8
      ⟨311, 312, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_10 :
    m9t13_07_odBoxOk 8
      ⟨312, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_11 :
    m9t13_07_odBoxOk 8
      ⟨313, 314, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_12 :
    m9t13_07_odBoxOk 8
      ⟨314, 315, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_13 :
    m9t13_07_odBoxOk 8
      ⟨315, 316, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_14 :
    m9t13_07_odBoxOk 8
      ⟨632, 633, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_15 :
    m9t13_07_odBoxOk 8
      ⟨633, 634, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_16 :
    m9t13_07_odBoxOk 8
      ⟨634, 635, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_17 :
    m9t13_07_odBoxOk 8
      ⟨635, 636, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_18 :
    m9t13_07_odBoxOk 8
      ⟨636, 637, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_19 :
    m9t13_07_odBoxOk 8
      ⟨637, 638, 64, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_20 :
    m9t13_07_odBoxOk 8
      ⟨638, 639, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_21 :
    m9t13_07_odBoxOk 8
      ⟨639, 641, 64, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_22 :
    m9t13_07_odBoxOk 8
      ⟨641, 643, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_23 :
    m9t13_07_odBoxOk 8
      ⟨643, 645, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_24 :
    m9t13_07_odBoxOk 8
      ⟨645, 647, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_25 :
    m9t13_07_odBoxOk 8
      ⟨647, 651, 64, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_26 :
    m9t13_07_odBoxOk 8
      ⟨651, 655, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_27 :
    m9t13_07_odBoxOk 8
      ⟨655, 659, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_28 :
    m9t13_07_odBoxOk 8
      ⟨659, 663, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_29 :
    m9t13_07_odBoxOk 8
      ⟨663, 667, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_30 :
    m9t13_07_odBoxOk 8
      ⟨667, 675, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_31 :
    m9t13_07_odBoxOk 8
      ⟨675, 683, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_32 :
    m9t13_07_odBoxOk 8
      ⟨683, 691, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_33 :
    m9t13_07_odBoxOk 8
      ⟨691, 699, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_34 :
    m9t13_07_odBoxOk 8
      ⟨699, 707, 64, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_35 :
    m9t13_07_odBoxOk 8
      ⟨707, 715, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_36 :
    m9t13_07_odBoxOk 8
      ⟨715, 723, 64, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_37 :
    m9t13_07_odBoxOk 8
      ⟨723, 739, 64, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_38 :
    m9t13_07_odBoxOk 8
      ⟨739, 755, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_39 :
    m9t13_07_odBoxOk 8
      ⟨755, 771, 64, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_40 :
    m9t13_07_odBoxOk 8
      ⟨771, 787, 64, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_41 :
    m9t13_07_odBoxOk 8
      ⟨787, 803, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_42 :
    m9t13_07_odBoxOk 8
      ⟨803, 819, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_43 :
    m9t13_07_odBoxOk 8
      ⟨819, 835, 64, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_44 :
    m9t13_07_odBoxOk 8
      ⟨835, 851, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_45 :
    m9t13_07_odBoxOk 8
      ⟨851, 867, 64, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_46 :
    m9t13_07_odBoxOk 8
      ⟨867, 899, 64, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_47 :
    m9t13_07_odBoxOk 8
      ⟨899, 931, 64, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_48 :
    m9t13_07_odBoxOk 8
      ⟨931, 963, 64, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_49 :
    m9t13_07_odBoxOk 8
      ⟨963, 995, 64, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_50 :
    m9t13_07_odBoxOk 8
      ⟨995, 1027, 64, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_51 :
    m9t13_07_odBoxOk 8
      ⟨1027, 1059, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_52 :
    m9t13_07_odBoxOk 8
      ⟨1059, 1091, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_53 :
    m9t13_07_odBoxOk 8
      ⟨1091, 1123, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_54 :
    m9t13_07_odBoxOk 8
      ⟨1123, 1155, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_55 :
    m9t13_07_odBoxOk 8
      ⟨1155, 1219, 64, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_56 :
    m9t13_07_odBoxOk 8
      ⟨1219, 1283, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_57 :
    m9t13_07_odBoxOk 8
      ⟨1283, 1347, 64, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_58 :
    m9t13_07_odBoxOk 8
      ⟨1347, 1411, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_59 :
    m9t13_07_odBoxOk 8
      ⟨1411, 1475, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_60 :
    m9t13_07_odBoxOk 8
      ⟨1475, 1539, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_61 :
    m9t13_07_odBoxOk 8
      ⟨1539, 1603, 64, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_62 :
    m9t13_07_odBoxOk 8
      ⟨1603, 1667, 64, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_63 :
    m9t13_07_odBoxOk 8
      ⟨1667, 1731, 64, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_64 :
    m9t13_07_odBoxOk 8
      ⟨1731, 1859, 64, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_65 :
    m9t13_07_odBoxOk 8
      ⟨1859, 1987, 64, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_66 :
    m9t13_07_odBoxOk 8
      ⟨1987, 2115, 64, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_67 :
    m9t13_07_odBoxOk 8
      ⟨2115, 2243, 64, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_68 :
    m9t13_07_odBoxOk 8
      ⟨2243, 2371, 64, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_69 :
    m9t13_07_odBoxOk 8
      ⟨2371, 2499, 64, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_70 :
    m9t13_07_odBoxOk 8
      ⟨2499, 2627, 64, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_71 :
    m9t13_07_odBoxOk 8
      ⟨2627, 2755, 64, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_72 :
    m9t13_07_odBoxOk 8
      ⟨2755, 3011, 64, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t13_07_od8_73 :
    m9t13_07_odBoxOk 8
      ⟨3011, 3072, 64, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m9t13_07_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t13_07_pPos m9t13_07_pNeg m9t13_07_pPosCol m9t13_07_pNegCol
      1032 1034 2819 2820 2000 8
      48 1 9 1 m9t13_07_od8_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t13_07_od8_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
