/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7Ba15abbCore

/-!
# Mixed Odd Chunk 10 for `[0.51425,0.515]x[1.32125,1.3225]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m7ba_15abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7ba_15abb_od10_0 :
    m7ba_15abb_odBoxOk 10
      ⟨88, 89, 8, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_1 :
    m7ba_15abb_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_2 :
    m7ba_15abb_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_3 :
    m7ba_15abb_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_4 :
    m7ba_15abb_odBoxOk 10
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_5 :
    m7ba_15abb_odBoxOk 10
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_6 :
    m7ba_15abb_odBoxOk 10
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_7 :
    m7ba_15abb_odBoxOk 10
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_8 :
    m7ba_15abb_odBoxOk 10
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_9 :
    m7ba_15abb_odBoxOk 10
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_10 :
    m7ba_15abb_odBoxOk 10
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_11 :
    m7ba_15abb_odBoxOk 10
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_12 :
    m7ba_15abb_odBoxOk 10
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_13 :
    m7ba_15abb_odBoxOk 10
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_14 :
    m7ba_15abb_odBoxOk 10
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_15 :
    m7ba_15abb_odBoxOk 10
      ⟨103, 104, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_16 :
    m7ba_15abb_odBoxOk 10
      ⟨104, 105, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_17 :
    m7ba_15abb_odBoxOk 10
      ⟨105, 107, 8, 35, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_18 :
    m7ba_15abb_odBoxOk 10
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_19 :
    m7ba_15abb_odBoxOk 10
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_20 :
    m7ba_15abb_odBoxOk 10
      ⟨111, 113, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_21 :
    m7ba_15abb_odBoxOk 10
      ⟨113, 115, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_22 :
    m7ba_15abb_odBoxOk 10
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_23 :
    m7ba_15abb_odBoxOk 10
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_24 :
    m7ba_15abb_odBoxOk 10
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_25 :
    m7ba_15abb_odBoxOk 10
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_26 :
    m7ba_15abb_odBoxOk 10
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_27 :
    m7ba_15abb_odBoxOk 10
      ⟨125, 127, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_28 :
    m7ba_15abb_odBoxOk 10
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_29 :
    m7ba_15abb_odBoxOk 10
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_30 :
    m7ba_15abb_odBoxOk 10
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_31 :
    m7ba_15abb_odBoxOk 10
      ⟨133, 135, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_32 :
    m7ba_15abb_odBoxOk 10
      ⟨135, 137, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_33 :
    m7ba_15abb_odBoxOk 10
      ⟨137, 139, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_34 :
    m7ba_15abb_odBoxOk 10
      ⟨139, 141, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_35 :
    m7ba_15abb_odBoxOk 10
      ⟨141, 143, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_36 :
    m7ba_15abb_odBoxOk 10
      ⟨143, 145, 8, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_37 :
    m7ba_15abb_odBoxOk 10
      ⟨145, 147, 8, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_38 :
    m7ba_15abb_odBoxOk 10
      ⟨147, 151, 8, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_39 :
    m7ba_15abb_odBoxOk 10
      ⟨151, 155, 8, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_40 :
    m7ba_15abb_odBoxOk 10
      ⟨155, 159, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_41 :
    m7ba_15abb_odBoxOk 10
      ⟨159, 163, 8, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_42 :
    m7ba_15abb_odBoxOk 10
      ⟨163, 167, 8, 28, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_43 :
    m7ba_15abb_odBoxOk 10
      ⟨167, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_44 :
    m7ba_15abb_odBoxOk 10
      ⟨171, 175, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_45 :
    m7ba_15abb_odBoxOk 10
      ⟨175, 179, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_46 :
    m7ba_15abb_odBoxOk 10
      ⟨179, 183, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_47 :
    m7ba_15abb_odBoxOk 10
      ⟨183, 187, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_48 :
    m7ba_15abb_odBoxOk 10
      ⟨187, 191, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_49 :
    m7ba_15abb_odBoxOk 10
      ⟨191, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_50 :
    m7ba_15abb_odBoxOk 10
      ⟨195, 199, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_51 :
    m7ba_15abb_odBoxOk 10
      ⟨199, 207, 8, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_52 :
    m7ba_15abb_odBoxOk 10
      ⟨207, 215, 8, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_53 :
    m7ba_15abb_odBoxOk 10
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_54 :
    m7ba_15abb_odBoxOk 10
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_55 :
    m7ba_15abb_odBoxOk 10
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_56 :
    m7ba_15abb_odBoxOk 10
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_57 :
    m7ba_15abb_odBoxOk 10
      ⟨247, 255, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_58 :
    m7ba_15abb_odBoxOk 10
      ⟨255, 263, 8, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_59 :
    m7ba_15abb_odBoxOk 10
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_60 :
    m7ba_15abb_odBoxOk 10
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_61 :
    m7ba_15abb_odBoxOk 10
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_62 :
    m7ba_15abb_odBoxOk 10
      ⟨287, 295, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_63 :
    m7ba_15abb_odBoxOk 10
      ⟨295, 311, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_64 :
    m7ba_15abb_odBoxOk 10
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_65 :
    m7ba_15abb_odBoxOk 10
      ⟨327, 343, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_66 :
    m7ba_15abb_odBoxOk 10
      ⟨343, 359, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_67 :
    m7ba_15abb_odBoxOk 10
      ⟨718, 743, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7ba_15abb_od10_68 :
    m7ba_15abb_odBoxOk 10
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
theorem m7ba_15abb_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7ba_15abb_pPos m7ba_15abb_pNeg m7ba_15abb_pPosCol m7ba_15abb_pNegCol
      2057 2060 5285 5290 4000 10
      48 1 11 1 m7ba_15abb_od10_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7ba_15abb_od10_68 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
