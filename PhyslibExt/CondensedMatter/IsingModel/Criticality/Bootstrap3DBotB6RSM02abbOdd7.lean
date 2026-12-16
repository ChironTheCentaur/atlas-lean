/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6RSM02abbCore

/-!
# Mixed Odd Chunk 7 for `[0.517531,0.517563]x[1.3998,1.3999]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `b6rsm_02abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6rsm_02abb_od7_0 :
    b6rsm_02abb_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_1 :
    b6rsm_02abb_odBoxOk 7
      ⟨65, 66, 8, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_2 :
    b6rsm_02abb_odBoxOk 7
      ⟨66, 67, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_3 :
    b6rsm_02abb_odBoxOk 7
      ⟨134, 135, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_4 :
    b6rsm_02abb_odBoxOk 7
      ⟨135, 136, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_5 :
    b6rsm_02abb_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_6 :
    b6rsm_02abb_odBoxOk 7
      ⟨137, 138, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_7 :
    b6rsm_02abb_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_8 :
    b6rsm_02abb_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_9 :
    b6rsm_02abb_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_10 :
    b6rsm_02abb_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_11 :
    b6rsm_02abb_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_12 :
    b6rsm_02abb_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_13 :
    b6rsm_02abb_odBoxOk 7
      ⟨563, 564, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_14 :
    b6rsm_02abb_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_15 :
    b6rsm_02abb_odBoxOk 7
      ⟨565, 566, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_16 :
    b6rsm_02abb_odBoxOk 7
      ⟨566, 567, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_17 :
    b6rsm_02abb_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_18 :
    b6rsm_02abb_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_19 :
    b6rsm_02abb_odBoxOk 7
      ⟨569, 571, 64, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_20 :
    b6rsm_02abb_odBoxOk 7
      ⟨571, 573, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_21 :
    b6rsm_02abb_odBoxOk 7
      ⟨573, 575, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_22 :
    b6rsm_02abb_odBoxOk 7
      ⟨575, 577, 64, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_23 :
    b6rsm_02abb_odBoxOk 7
      ⟨577, 581, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_24 :
    b6rsm_02abb_odBoxOk 7
      ⟨581, 585, 64, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_25 :
    b6rsm_02abb_odBoxOk 7
      ⟨585, 589, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_26 :
    b6rsm_02abb_odBoxOk 7
      ⟨589, 593, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_27 :
    b6rsm_02abb_odBoxOk 7
      ⟨593, 601, 64, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_28 :
    b6rsm_02abb_odBoxOk 7
      ⟨601, 609, 64, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_29 :
    b6rsm_02abb_odBoxOk 7
      ⟨609, 617, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_30 :
    b6rsm_02abb_odBoxOk 7
      ⟨617, 625, 64, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_31 :
    b6rsm_02abb_odBoxOk 7
      ⟨625, 633, 64, 39, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_32 :
    b6rsm_02abb_odBoxOk 7
      ⟨633, 641, 64, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_33 :
    b6rsm_02abb_odBoxOk 7
      ⟨641, 657, 64, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_34 :
    b6rsm_02abb_odBoxOk 7
      ⟨657, 673, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_35 :
    b6rsm_02abb_odBoxOk 7
      ⟨673, 689, 64, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_36 :
    b6rsm_02abb_odBoxOk 7
      ⟨689, 705, 64, 38, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_37 :
    b6rsm_02abb_odBoxOk 7
      ⟨705, 721, 64, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_38 :
    b6rsm_02abb_odBoxOk 7
      ⟨721, 737, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_39 :
    b6rsm_02abb_odBoxOk 7
      ⟨737, 753, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_40 :
    b6rsm_02abb_odBoxOk 7
      ⟨753, 769, 64, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_41 :
    b6rsm_02abb_odBoxOk 7
      ⟨769, 801, 64, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_42 :
    b6rsm_02abb_odBoxOk 7
      ⟨801, 833, 64, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_43 :
    b6rsm_02abb_odBoxOk 7
      ⟨833, 865, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_44 :
    b6rsm_02abb_odBoxOk 7
      ⟨865, 897, 64, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_45 :
    b6rsm_02abb_odBoxOk 7
      ⟨897, 929, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_46 :
    b6rsm_02abb_odBoxOk 7
      ⟨929, 961, 64, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_47 :
    b6rsm_02abb_odBoxOk 7
      ⟨961, 993, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_48 :
    b6rsm_02abb_odBoxOk 7
      ⟨993, 1025, 64, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_49 :
    b6rsm_02abb_odBoxOk 7
      ⟨1025, 1057, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_50 :
    b6rsm_02abb_odBoxOk 7
      ⟨1057, 1089, 64, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_51 :
    b6rsm_02abb_odBoxOk 7
      ⟨1089, 1121, 64, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_52 :
    b6rsm_02abb_odBoxOk 7
      ⟨1121, 1153, 64, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_53 :
    b6rsm_02abb_odBoxOk 7
      ⟨1153, 1217, 64, 30, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_54 :
    b6rsm_02abb_odBoxOk 7
      ⟨1217, 1281, 64, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_55 :
    b6rsm_02abb_odBoxOk 7
      ⟨1281, 1345, 64, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_56 :
    b6rsm_02abb_odBoxOk 7
      ⟨1345, 1409, 64, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_57 :
    b6rsm_02abb_odBoxOk 7
      ⟨1409, 1473, 64, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_58 :
    b6rsm_02abb_odBoxOk 7
      ⟨1473, 1537, 64, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_59 :
    b6rsm_02abb_odBoxOk 7
      ⟨1537, 1601, 64, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_60 :
    b6rsm_02abb_odBoxOk 7
      ⟨1601, 1665, 64, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_61 :
    b6rsm_02abb_odBoxOk 7
      ⟨1665, 1729, 64, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_62 :
    b6rsm_02abb_odBoxOk 7
      ⟨1729, 1793, 64, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_63 :
    b6rsm_02abb_odBoxOk 7
      ⟨1793, 1857, 64, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_64 :
    b6rsm_02abb_odBoxOk 7
      ⟨1857, 1921, 64, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_65 :
    b6rsm_02abb_odBoxOk 7
      ⟨1921, 2049, 64, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_66 :
    b6rsm_02abb_odBoxOk 7
      ⟨2049, 2177, 64, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_67 :
    b6rsm_02abb_odBoxOk 7
      ⟨2177, 2305, 64, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_68 :
    b6rsm_02abb_odBoxOk 7
      ⟨2305, 2433, 64, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_69 :
    b6rsm_02abb_odBoxOk 7
      ⟨2433, 2561, 64, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_70 :
    b6rsm_02abb_odBoxOk 7
      ⟨2561, 2689, 64, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_71 :
    b6rsm_02abb_odBoxOk 7
      ⟨2689, 2817, 64, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_72 :
    b6rsm_02abb_odBoxOk 7
      ⟨5634, 5889, 128, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6rsm_02abb_od7_73 :
    b6rsm_02abb_odBoxOk 7
      ⟨5889, 6144, 128, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem b6rsm_02abb_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6rsm_02abb_pPos b6rsm_02abb_pNeg b6rsm_02abb_pPosCol b6rsm_02abb_pNegCol
      82805 82810 223968 223984 160000 7
      48 1 8 1 b6rsm_02abb_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6rsm_02abb_od7_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
