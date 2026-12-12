/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3B02baCore

/-!
# Mixed Odd Chunk 0 for `[0.517,0.5184]x[1.275,1.2765]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [0..0]` for `b3b_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3b_02ba_od0_0 :
    b3b_02ba_odBoxOk 0
      ⟨48, 49, 16, 45, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_1 :
    b3b_02ba_odBoxOk 0
      ⟨49, 50, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_2 :
    b3b_02ba_odBoxOk 0
      ⟨50, 51, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_3 :
    b3b_02ba_odBoxOk 0
      ⟨51, 53, 16, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_4 :
    b3b_02ba_odBoxOk 0
      ⟨53, 55, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_5 :
    b3b_02ba_odBoxOk 0
      ⟨55, 57, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_6 :
    b3b_02ba_odBoxOk 0
      ⟨57, 59, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_7 :
    b3b_02ba_odBoxOk 0
      ⟨59, 61, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_8 :
    b3b_02ba_odBoxOk 0
      ⟨61, 63, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_9 :
    b3b_02ba_odBoxOk 0
      ⟨63, 65, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_10 :
    b3b_02ba_odBoxOk 0
      ⟨65, 67, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_11 :
    b3b_02ba_odBoxOk 0
      ⟨67, 69, 16, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_12 :
    b3b_02ba_odBoxOk 0
      ⟨69, 71, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_13 :
    b3b_02ba_odBoxOk 0
      ⟨71, 73, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_14 :
    b3b_02ba_odBoxOk 0
      ⟨73, 75, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_15 :
    b3b_02ba_odBoxOk 0
      ⟨75, 77, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_16 :
    b3b_02ba_odBoxOk 0
      ⟨77, 79, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_17 :
    b3b_02ba_odBoxOk 0
      ⟨79, 81, 16, 44, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_18 :
    b3b_02ba_odBoxOk 0
      ⟨81, 83, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_19 :
    b3b_02ba_odBoxOk 0
      ⟨83, 85, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_20 :
    b3b_02ba_odBoxOk 0
      ⟨85, 87, 16, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_21 :
    b3b_02ba_odBoxOk 0
      ⟨87, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_22 :
    b3b_02ba_odBoxOk 0
      ⟨91, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_23 :
    b3b_02ba_odBoxOk 0
      ⟨95, 99, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_24 :
    b3b_02ba_odBoxOk 0
      ⟨99, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_25 :
    b3b_02ba_odBoxOk 0
      ⟨103, 107, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_26 :
    b3b_02ba_odBoxOk 0
      ⟨107, 111, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_27 :
    b3b_02ba_odBoxOk 0
      ⟨111, 115, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_28 :
    b3b_02ba_odBoxOk 0
      ⟨115, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_29 :
    b3b_02ba_odBoxOk 0
      ⟨119, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_30 :
    b3b_02ba_odBoxOk 0
      ⟨123, 127, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_31 :
    b3b_02ba_odBoxOk 0
      ⟨127, 131, 16, 41, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_32 :
    b3b_02ba_odBoxOk 0
      ⟨131, 135, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_33 :
    b3b_02ba_odBoxOk 0
      ⟨135, 139, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_34 :
    b3b_02ba_odBoxOk 0
      ⟨139, 143, 16, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_35 :
    b3b_02ba_odBoxOk 0
      ⟨143, 147, 16, 40, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_36 :
    b3b_02ba_odBoxOk 0
      ⟨147, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_37 :
    b3b_02ba_odBoxOk 0
      ⟨155, 163, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_38 :
    b3b_02ba_odBoxOk 0
      ⟨163, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_39 :
    b3b_02ba_odBoxOk 0
      ⟨171, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_40 :
    b3b_02ba_odBoxOk 0
      ⟨179, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_41 :
    b3b_02ba_odBoxOk 0
      ⟨187, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_42 :
    b3b_02ba_odBoxOk 0
      ⟨195, 203, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_43 :
    b3b_02ba_odBoxOk 0
      ⟨203, 211, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_44 :
    b3b_02ba_odBoxOk 0
      ⟨211, 219, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_45 :
    b3b_02ba_odBoxOk 0
      ⟨219, 227, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_46 :
    b3b_02ba_odBoxOk 0
      ⟨227, 235, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_47 :
    b3b_02ba_odBoxOk 0
      ⟨235, 251, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_48 :
    b3b_02ba_odBoxOk 0
      ⟨251, 267, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_49 :
    b3b_02ba_odBoxOk 0
      ⟨267, 283, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_50 :
    b3b_02ba_odBoxOk 0
      ⟨283, 299, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_51 :
    b3b_02ba_odBoxOk 0
      ⟨299, 315, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_52 :
    b3b_02ba_odBoxOk 0
      ⟨315, 331, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_53 :
    b3b_02ba_odBoxOk 0
      ⟨331, 347, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_54 :
    b3b_02ba_odBoxOk 0
      ⟨347, 363, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_55 :
    b3b_02ba_odBoxOk 0
      ⟨363, 379, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_56 :
    b3b_02ba_odBoxOk 0
      ⟨379, 411, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_57 :
    b3b_02ba_odBoxOk 0
      ⟨411, 443, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_58 :
    b3b_02ba_odBoxOk 0
      ⟨443, 475, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_59 :
    b3b_02ba_odBoxOk 0
      ⟨475, 507, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_60 :
    b3b_02ba_odBoxOk 0
      ⟨507, 539, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_61 :
    b3b_02ba_odBoxOk 0
      ⟨539, 571, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_62 :
    b3b_02ba_odBoxOk 0
      ⟨571, 603, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_63 :
    b3b_02ba_odBoxOk 0
      ⟨603, 635, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_64 :
    b3b_02ba_odBoxOk 0
      ⟨635, 699, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_65 :
    b3b_02ba_odBoxOk 0
      ⟨699, 763, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3b_02ba_od0_66 :
    b3b_02ba_odBoxOk 0
      ⟨763, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem b3b_02ba_od0_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3b_02ba_pPos b3b_02ba_pNeg b3b_02ba_pPosCol b3b_02ba_pNegCol
      5170 5184 12750 12765 10000 0
      48 1 3 1 b3b_02ba_od0_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3b_02ba_od0_66 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
