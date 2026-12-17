/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02baCore

/-!
# Mixed Odd Chunk 4 for `[0.517,0.5184]x[1.275,1.2765]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b3b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_02ba_od4_0 :
    b3b_02ba_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_1 :
    b3b_02ba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_2 :
    b3b_02ba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_3 :
    b3b_02ba_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_4 :
    b3b_02ba_odBoxOk 4
      ⟨85, 87, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_5 :
    b3b_02ba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_6 :
    b3b_02ba_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_7 :
    b3b_02ba_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_8 :
    b3b_02ba_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_9 :
    b3b_02ba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_10 :
    b3b_02ba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_11 :
    b3b_02ba_odBoxOk 4
      ⟨93, 94, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_12 :
    b3b_02ba_odBoxOk 4
      ⟨94, 95, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_13 :
    b3b_02ba_odBoxOk 4
      ⟨95, 96, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_14 :
    b3b_02ba_odBoxOk 4
      ⟨96, 97, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_15 :
    b3b_02ba_odBoxOk 4
      ⟨97, 98, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_16 :
    b3b_02ba_odBoxOk 4
      ⟨98, 99, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_17 :
    b3b_02ba_odBoxOk 4
      ⟨99, 100, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_18 :
    b3b_02ba_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_19 :
    b3b_02ba_odBoxOk 4
      ⟨101, 102, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_20 :
    b3b_02ba_odBoxOk 4
      ⟨102, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_21 :
    b3b_02ba_odBoxOk 4
      ⟨103, 104, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_22 :
    b3b_02ba_odBoxOk 4
      ⟨104, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_23 :
    b3b_02ba_odBoxOk 4
      ⟨105, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_24 :
    b3b_02ba_odBoxOk 4
      ⟨107, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_25 :
    b3b_02ba_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_26 :
    b3b_02ba_odBoxOk 4
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_27 :
    b3b_02ba_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_28 :
    b3b_02ba_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_29 :
    b3b_02ba_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_30 :
    b3b_02ba_odBoxOk 4
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_31 :
    b3b_02ba_odBoxOk 4
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_32 :
    b3b_02ba_odBoxOk 4
      ⟨123, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_33 :
    b3b_02ba_odBoxOk 4
      ⟨127, 131, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_34 :
    b3b_02ba_odBoxOk 4
      ⟨131, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_35 :
    b3b_02ba_odBoxOk 4
      ⟨135, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_36 :
    b3b_02ba_odBoxOk 4
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_37 :
    b3b_02ba_odBoxOk 4
      ⟨143, 147, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_38 :
    b3b_02ba_odBoxOk 4
      ⟨147, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_39 :
    b3b_02ba_odBoxOk 4
      ⟨151, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_40 :
    b3b_02ba_odBoxOk 4
      ⟨155, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_41 :
    b3b_02ba_odBoxOk 4
      ⟨159, 163, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_42 :
    b3b_02ba_odBoxOk 4
      ⟨163, 167, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_43 :
    b3b_02ba_odBoxOk 4
      ⟨167, 171, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_44 :
    b3b_02ba_odBoxOk 4
      ⟨171, 175, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_45 :
    b3b_02ba_odBoxOk 4
      ⟨175, 183, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_46 :
    b3b_02ba_odBoxOk 4
      ⟨183, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_47 :
    b3b_02ba_odBoxOk 4
      ⟨191, 199, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_48 :
    b3b_02ba_odBoxOk 4
      ⟨199, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_49 :
    b3b_02ba_odBoxOk 4
      ⟨207, 215, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_50 :
    b3b_02ba_odBoxOk 4
      ⟨215, 223, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_51 :
    b3b_02ba_odBoxOk 4
      ⟨223, 231, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_52 :
    b3b_02ba_odBoxOk 4
      ⟨231, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_53 :
    b3b_02ba_odBoxOk 4
      ⟨239, 247, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_54 :
    b3b_02ba_odBoxOk 4
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_55 :
    b3b_02ba_odBoxOk 4
      ⟨255, 271, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_56 :
    b3b_02ba_odBoxOk 4
      ⟨271, 287, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_57 :
    b3b_02ba_odBoxOk 4
      ⟨287, 303, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_58 :
    b3b_02ba_odBoxOk 4
      ⟨303, 319, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_59 :
    b3b_02ba_odBoxOk 4
      ⟨319, 335, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_60 :
    b3b_02ba_odBoxOk 4
      ⟨335, 351, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_61 :
    b3b_02ba_odBoxOk 4
      ⟨351, 367, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_62 :
    b3b_02ba_odBoxOk 4
      ⟨367, 383, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_63 :
    b3b_02ba_odBoxOk 4
      ⟨383, 415, 16, 25, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_64 :
    b3b_02ba_odBoxOk 4
      ⟨415, 447, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_65 :
    b3b_02ba_odBoxOk 4
      ⟨447, 479, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_66 :
    b3b_02ba_odBoxOk 4
      ⟨479, 511, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_67 :
    b3b_02ba_odBoxOk 4
      ⟨511, 543, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_68 :
    b3b_02ba_odBoxOk 4
      ⟨543, 575, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_69 :
    b3b_02ba_odBoxOk 4
      ⟨575, 607, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_70 :
    b3b_02ba_odBoxOk 4
      ⟨607, 639, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_71 :
    b3b_02ba_odBoxOk 4
      ⟨639, 703, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_72 :
    b3b_02ba_odBoxOk 4
      ⟨703, 767, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od4_73 :
    b3b_02ba_odBoxOk 4
      ⟨767, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3b_02ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02ba_pPos b3b_02ba_pNeg b3b_02ba_pPosCol b3b_02ba_pNegCol
      5170 5184 12750 12765 10000 4
      48 1 5 1 b3b_02ba_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od4_73 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
