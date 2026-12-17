/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM5A08bbaaCore

/-!
# Mixed Odd Chunk 2 for `[0.509,0.50975]x[1.2375,1.23875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m5a_08bbaa` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m5a_08bbaa_od3_0 :
    m5a_08bbaa_odBoxOk 3
      ⟨64, 65, 16, 36, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_1 :
    m5a_08bbaa_odBoxOk 3
      ⟨65, 66, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_2 :
    m5a_08bbaa_odBoxOk 3
      ⟨66, 67, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_3 :
    m5a_08bbaa_odBoxOk 3
      ⟨67, 68, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_4 :
    m5a_08bbaa_odBoxOk 3
      ⟨68, 69, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_5 :
    m5a_08bbaa_odBoxOk 3
      ⟨69, 70, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_6 :
    m5a_08bbaa_odBoxOk 3
      ⟨70, 71, 16, 36, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_7 :
    m5a_08bbaa_odBoxOk 3
      ⟨71, 72, 16, 36, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_8 :
    m5a_08bbaa_odBoxOk 3
      ⟨144, 145, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_9 :
    m5a_08bbaa_odBoxOk 3
      ⟨145, 146, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_10 :
    m5a_08bbaa_odBoxOk 3
      ⟨146, 147, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_11 :
    m5a_08bbaa_odBoxOk 3
      ⟨147, 148, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_12 :
    m5a_08bbaa_odBoxOk 3
      ⟨148, 149, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_13 :
    m5a_08bbaa_odBoxOk 3
      ⟨149, 150, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_14 :
    m5a_08bbaa_odBoxOk 3
      ⟨150, 151, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_15 :
    m5a_08bbaa_odBoxOk 3
      ⟨151, 152, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_16 :
    m5a_08bbaa_odBoxOk 3
      ⟨152, 153, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_17 :
    m5a_08bbaa_odBoxOk 3
      ⟨153, 154, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_18 :
    m5a_08bbaa_odBoxOk 3
      ⟨77, 78, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_19 :
    m5a_08bbaa_odBoxOk 3
      ⟨78, 79, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_20 :
    m5a_08bbaa_odBoxOk 3
      ⟨79, 80, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_21 :
    m5a_08bbaa_odBoxOk 3
      ⟨80, 81, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_22 :
    m5a_08bbaa_odBoxOk 3
      ⟨81, 82, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_23 :
    m5a_08bbaa_odBoxOk 3
      ⟨41, 42, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_24 :
    m5a_08bbaa_odBoxOk 3
      ⟨42, 43, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_25 :
    m5a_08bbaa_odBoxOk 3
      ⟨43, 44, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_26 :
    m5a_08bbaa_odBoxOk 3
      ⟨44, 45, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_27 :
    m5a_08bbaa_odBoxOk 3
      ⟨45, 46, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_28 :
    m5a_08bbaa_odBoxOk 3
      ⟨46, 47, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_29 :
    m5a_08bbaa_odBoxOk 3
      ⟨47, 48, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_30 :
    m5a_08bbaa_odBoxOk 3
      ⟨48, 49, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_31 :
    m5a_08bbaa_odBoxOk 3
      ⟨49, 50, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_32 :
    m5a_08bbaa_odBoxOk 3
      ⟨50, 51, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_33 :
    m5a_08bbaa_odBoxOk 3
      ⟨51, 53, 8, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_34 :
    m5a_08bbaa_odBoxOk 3
      ⟨53, 55, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_35 :
    m5a_08bbaa_odBoxOk 3
      ⟨55, 57, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_36 :
    m5a_08bbaa_odBoxOk 3
      ⟨57, 59, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_37 :
    m5a_08bbaa_odBoxOk 3
      ⟨59, 61, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_38 :
    m5a_08bbaa_odBoxOk 3
      ⟨61, 63, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_39 :
    m5a_08bbaa_odBoxOk 3
      ⟨63, 65, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_40 :
    m5a_08bbaa_odBoxOk 3
      ⟨65, 67, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_41 :
    m5a_08bbaa_odBoxOk 3
      ⟨67, 69, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_42 :
    m5a_08bbaa_odBoxOk 3
      ⟨69, 71, 8, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_43 :
    m5a_08bbaa_odBoxOk 3
      ⟨71, 73, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_44 :
    m5a_08bbaa_odBoxOk 3
      ⟨73, 75, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_45 :
    m5a_08bbaa_odBoxOk 3
      ⟨75, 79, 8, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_46 :
    m5a_08bbaa_odBoxOk 3
      ⟨79, 83, 8, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_47 :
    m5a_08bbaa_odBoxOk 3
      ⟨83, 87, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_48 :
    m5a_08bbaa_odBoxOk 3
      ⟨87, 91, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_49 :
    m5a_08bbaa_odBoxOk 3
      ⟨91, 95, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_50 :
    m5a_08bbaa_odBoxOk 3
      ⟨95, 103, 8, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_51 :
    m5a_08bbaa_odBoxOk 3
      ⟨103, 111, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_52 :
    m5a_08bbaa_odBoxOk 3
      ⟨111, 119, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_53 :
    m5a_08bbaa_odBoxOk 3
      ⟨119, 127, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_54 :
    m5a_08bbaa_odBoxOk 3
      ⟨127, 135, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_55 :
    m5a_08bbaa_odBoxOk 3
      ⟨135, 143, 8, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_56 :
    m5a_08bbaa_odBoxOk 3
      ⟨143, 159, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_57 :
    m5a_08bbaa_odBoxOk 3
      ⟨159, 175, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_58 :
    m5a_08bbaa_odBoxOk 3
      ⟨175, 191, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_59 :
    m5a_08bbaa_odBoxOk 3
      ⟨191, 207, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_60 :
    m5a_08bbaa_odBoxOk 3
      ⟨207, 223, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_61 :
    m5a_08bbaa_odBoxOk 3
      ⟨223, 239, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_62 :
    m5a_08bbaa_odBoxOk 3
      ⟨239, 255, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_63 :
    m5a_08bbaa_odBoxOk 3
      ⟨255, 287, 8, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_64 :
    m5a_08bbaa_odBoxOk 3
      ⟨287, 319, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m5a_08bbaa_od3_65 :
    m5a_08bbaa_odBoxOk 3
      ⟨319, 320, 8, 1, 1, 0, false⟩ = true := by
  decide +kernel
theorem m5a_08bbaa_od3_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m5a_08bbaa_pPos m5a_08bbaa_pNeg m5a_08bbaa_pPosCol m5a_08bbaa_pNegCol
      2036 2039 4950 4955 4000 3
      40 1 4 1 m5a_08bbaa_od3_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m5a_08bbaa_od3_65 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
