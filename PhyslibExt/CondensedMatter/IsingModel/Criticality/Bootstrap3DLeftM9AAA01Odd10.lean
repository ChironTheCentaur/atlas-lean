/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA01Core

/-!
# Mixed Odd Chunk 10 for `[0.515,0.516]x[1.361563,1.363125]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m9aaa_01` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_01_od10_0 :
    m9aaa_01_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_1 :
    m9aaa_01_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_2 :
    m9aaa_01_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_3 :
    m9aaa_01_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_4 :
    m9aaa_01_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_5 :
    m9aaa_01_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_6 :
    m9aaa_01_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_7 :
    m9aaa_01_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_8 :
    m9aaa_01_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_9 :
    m9aaa_01_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_10 :
    m9aaa_01_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_11 :
    m9aaa_01_odBoxOk 10
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_12 :
    m9aaa_01_odBoxOk 10
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_13 :
    m9aaa_01_odBoxOk 10
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_14 :
    m9aaa_01_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_15 :
    m9aaa_01_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_16 :
    m9aaa_01_odBoxOk 10
      ⟨104, 105, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_17 :
    m9aaa_01_odBoxOk 10
      ⟨105, 106, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_18 :
    m9aaa_01_odBoxOk 10
      ⟨106, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_19 :
    m9aaa_01_odBoxOk 10
      ⟨107, 109, 8, 35, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_20 :
    m9aaa_01_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_21 :
    m9aaa_01_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_22 :
    m9aaa_01_odBoxOk 10
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_23 :
    m9aaa_01_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_24 :
    m9aaa_01_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_25 :
    m9aaa_01_odBoxOk 10
      ⟨119, 121, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_26 :
    m9aaa_01_odBoxOk 10
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_27 :
    m9aaa_01_odBoxOk 10
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_28 :
    m9aaa_01_odBoxOk 10
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_29 :
    m9aaa_01_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_30 :
    m9aaa_01_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_31 :
    m9aaa_01_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_32 :
    m9aaa_01_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_33 :
    m9aaa_01_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_34 :
    m9aaa_01_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_35 :
    m9aaa_01_odBoxOk 10
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_36 :
    m9aaa_01_odBoxOk 10
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_37 :
    m9aaa_01_odBoxOk 10
      ⟨143, 145, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_38 :
    m9aaa_01_odBoxOk 10
      ⟨145, 147, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_39 :
    m9aaa_01_odBoxOk 10
      ⟨147, 151, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_40 :
    m9aaa_01_odBoxOk 10
      ⟨151, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_41 :
    m9aaa_01_odBoxOk 10
      ⟨155, 159, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_42 :
    m9aaa_01_odBoxOk 10
      ⟨159, 163, 8, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_43 :
    m9aaa_01_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_44 :
    m9aaa_01_odBoxOk 10
      ⟨167, 171, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_45 :
    m9aaa_01_odBoxOk 10
      ⟨171, 175, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_46 :
    m9aaa_01_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_47 :
    m9aaa_01_odBoxOk 10
      ⟨179, 183, 8, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_48 :
    m9aaa_01_odBoxOk 10
      ⟨183, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_49 :
    m9aaa_01_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_50 :
    m9aaa_01_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_51 :
    m9aaa_01_odBoxOk 10
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_52 :
    m9aaa_01_odBoxOk 10
      ⟨199, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_53 :
    m9aaa_01_odBoxOk 10
      ⟨203, 207, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_54 :
    m9aaa_01_odBoxOk 10
      ⟨207, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_55 :
    m9aaa_01_odBoxOk 10
      ⟨211, 215, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_56 :
    m9aaa_01_odBoxOk 10
      ⟨215, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_57 :
    m9aaa_01_odBoxOk 10
      ⟨219, 223, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_58 :
    m9aaa_01_odBoxOk 10
      ⟨223, 231, 8, 21, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_59 :
    m9aaa_01_odBoxOk 10
      ⟨231, 239, 8, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_60 :
    m9aaa_01_odBoxOk 10
      ⟨239, 247, 8, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_61 :
    m9aaa_01_odBoxOk 10
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_62 :
    m9aaa_01_odBoxOk 10
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_63 :
    m9aaa_01_odBoxOk 10
      ⟨263, 271, 8, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_64 :
    m9aaa_01_odBoxOk 10
      ⟨271, 279, 8, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_65 :
    m9aaa_01_odBoxOk 10
      ⟨279, 287, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_66 :
    m9aaa_01_odBoxOk 10
      ⟨287, 295, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_67 :
    m9aaa_01_odBoxOk 10
      ⟨295, 303, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_68 :
    m9aaa_01_odBoxOk 10
      ⟨303, 311, 8, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_69 :
    m9aaa_01_odBoxOk 10
      ⟨311, 319, 8, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_70 :
    m9aaa_01_odBoxOk 10
      ⟨319, 327, 8, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_71 :
    m9aaa_01_odBoxOk 10
      ⟨327, 335, 8, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_72 :
    m9aaa_01_odBoxOk 10
      ⟨335, 343, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_73 :
    m9aaa_01_odBoxOk 10
      ⟨343, 359, 8, 6, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_74 :
    m9aaa_01_odBoxOk 10
      ⟨718, 743, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_01_od10_75 :
    m9aaa_01_odBoxOk 10
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m9aaa_01_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_01_pPos m9aaa_01_pNeg m9aaa_01_pPosCol m9aaa_01_pNegCol
      8240 8256 21785 21810 16000 10
      48 1 11 1 m9aaa_01_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_01_od10_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
