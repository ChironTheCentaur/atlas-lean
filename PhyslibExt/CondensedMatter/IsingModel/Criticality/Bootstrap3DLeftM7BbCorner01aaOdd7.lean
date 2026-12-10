/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbCorner01aaCore

/-!
# Mixed Odd Chunk 7 for `[0.5135,0.51425]x[1.3575,1.359375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7bbco_01aa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbco_01aa_od7_0 :
    m7bbco_01aa_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_1 :
    m7bbco_01aa_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_2 :
    m7bbco_01aa_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_3 :
    m7bbco_01aa_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_4 :
    m7bbco_01aa_odBoxOk 7
      ⟨133, 134, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_5 :
    m7bbco_01aa_odBoxOk 7
      ⟨134, 135, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_6 :
    m7bbco_01aa_odBoxOk 7
      ⟨135, 136, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_7 :
    m7bbco_01aa_odBoxOk 7
      ⟨272, 273, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_8 :
    m7bbco_01aa_odBoxOk 7
      ⟨273, 274, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_9 :
    m7bbco_01aa_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_10 :
    m7bbco_01aa_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_11 :
    m7bbco_01aa_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_12 :
    m7bbco_01aa_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_13 :
    m7bbco_01aa_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_14 :
    m7bbco_01aa_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_15 :
    m7bbco_01aa_odBoxOk 7
      ⟨280, 281, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_16 :
    m7bbco_01aa_odBoxOk 7
      ⟨281, 282, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_17 :
    m7bbco_01aa_odBoxOk 7
      ⟨282, 283, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_18 :
    m7bbco_01aa_odBoxOk 7
      ⟨283, 284, 32, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_19 :
    m7bbco_01aa_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_20 :
    m7bbco_01aa_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_21 :
    m7bbco_01aa_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_22 :
    m7bbco_01aa_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_23 :
    m7bbco_01aa_odBoxOk 7
      ⟨144, 145, 16, 39, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_24 :
    m7bbco_01aa_odBoxOk 7
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_25 :
    m7bbco_01aa_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_26 :
    m7bbco_01aa_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_27 :
    m7bbco_01aa_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_28 :
    m7bbco_01aa_odBoxOk 7
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_29 :
    m7bbco_01aa_odBoxOk 7
      ⟨75, 76, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_30 :
    m7bbco_01aa_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_31 :
    m7bbco_01aa_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_32 :
    m7bbco_01aa_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_33 :
    m7bbco_01aa_odBoxOk 7
      ⟨79, 80, 8, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_34 :
    m7bbco_01aa_odBoxOk 7
      ⟨40, 41, 4, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_35 :
    m7bbco_01aa_odBoxOk 7
      ⟨41, 42, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_36 :
    m7bbco_01aa_odBoxOk 7
      ⟨42, 43, 4, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_37 :
    m7bbco_01aa_odBoxOk 7
      ⟨43, 44, 4, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_38 :
    m7bbco_01aa_odBoxOk 7
      ⟨44, 45, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_39 :
    m7bbco_01aa_odBoxOk 7
      ⟨45, 46, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_40 :
    m7bbco_01aa_odBoxOk 7
      ⟨46, 47, 4, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_41 :
    m7bbco_01aa_odBoxOk 7
      ⟨47, 49, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_42 :
    m7bbco_01aa_odBoxOk 7
      ⟨49, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_43 :
    m7bbco_01aa_odBoxOk 7
      ⟨51, 53, 4, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_44 :
    m7bbco_01aa_odBoxOk 7
      ⟨53, 55, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_45 :
    m7bbco_01aa_odBoxOk 7
      ⟨55, 57, 4, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_46 :
    m7bbco_01aa_odBoxOk 7
      ⟨57, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_47 :
    m7bbco_01aa_odBoxOk 7
      ⟨59, 61, 4, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_48 :
    m7bbco_01aa_odBoxOk 7
      ⟨61, 63, 4, 33, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_49 :
    m7bbco_01aa_odBoxOk 7
      ⟨63, 67, 4, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_50 :
    m7bbco_01aa_odBoxOk 7
      ⟨67, 71, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_51 :
    m7bbco_01aa_odBoxOk 7
      ⟨71, 75, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_52 :
    m7bbco_01aa_odBoxOk 7
      ⟨75, 79, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_53 :
    m7bbco_01aa_odBoxOk 7
      ⟨79, 83, 4, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_54 :
    m7bbco_01aa_odBoxOk 7
      ⟨83, 87, 4, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_55 :
    m7bbco_01aa_odBoxOk 7
      ⟨87, 91, 4, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_56 :
    m7bbco_01aa_odBoxOk 7
      ⟨91, 95, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_57 :
    m7bbco_01aa_odBoxOk 7
      ⟨95, 103, 4, 25, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_58 :
    m7bbco_01aa_odBoxOk 7
      ⟨103, 111, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_59 :
    m7bbco_01aa_odBoxOk 7
      ⟨111, 119, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_60 :
    m7bbco_01aa_odBoxOk 7
      ⟨119, 127, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_61 :
    m7bbco_01aa_odBoxOk 7
      ⟨127, 135, 4, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_62 :
    m7bbco_01aa_odBoxOk 7
      ⟨135, 143, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_63 :
    m7bbco_01aa_odBoxOk 7
      ⟨143, 151, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_64 :
    m7bbco_01aa_odBoxOk 7
      ⟨151, 159, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_65 :
    m7bbco_01aa_odBoxOk 7
      ⟨159, 167, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_66 :
    m7bbco_01aa_odBoxOk 7
      ⟨167, 183, 4, 7, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbco_01aa_od7_67 :
    m7bbco_01aa_odBoxOk 7
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7bbco_01aa_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbco_01aa_pPos m7bbco_01aa_pNeg m7bbco_01aa_pPosCol m7bbco_01aa_pNegCol
      4108 4114 10860 10875 8000 7
      48 1 8 1 m7bbco_01aa_od7_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbco_01aa_od7_67 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
