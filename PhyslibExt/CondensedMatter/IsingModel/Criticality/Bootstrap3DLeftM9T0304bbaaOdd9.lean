/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0304bbaaCore

/-!
# Mixed Odd Chunk 9 for `[0.51675,0.516875]x[1.388,1.38825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9t03_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t03_04bbaa_od9_0 :
    m9t03_04bbaa_odBoxOk 9
      ⟨160, 161, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_1 :
    m9t03_04bbaa_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_2 :
    m9t03_04bbaa_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_3 :
    m9t03_04bbaa_odBoxOk 9
      ⟨163, 164, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_4 :
    m9t03_04bbaa_odBoxOk 9
      ⟨164, 165, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_5 :
    m9t03_04bbaa_odBoxOk 9
      ⟨165, 166, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_6 :
    m9t03_04bbaa_odBoxOk 9
      ⟨166, 167, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_7 :
    m9t03_04bbaa_odBoxOk 9
      ⟨167, 168, 16, 38, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_8 :
    m9t03_04bbaa_odBoxOk 9
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_9 :
    m9t03_04bbaa_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_10 :
    m9t03_04bbaa_odBoxOk 9
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_11 :
    m9t03_04bbaa_odBoxOk 9
      ⟨339, 340, 32, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_12 :
    m9t03_04bbaa_odBoxOk 9
      ⟨340, 341, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_13 :
    m9t03_04bbaa_odBoxOk 9
      ⟨341, 342, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_14 :
    m9t03_04bbaa_odBoxOk 9
      ⟨342, 343, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_15 :
    m9t03_04bbaa_odBoxOk 9
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_16 :
    m9t03_04bbaa_odBoxOk 9
      ⟨172, 173, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_17 :
    m9t03_04bbaa_odBoxOk 9
      ⟨173, 174, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_18 :
    m9t03_04bbaa_odBoxOk 9
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_19 :
    m9t03_04bbaa_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_20 :
    m9t03_04bbaa_odBoxOk 9
      ⟨88, 89, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_21 :
    m9t03_04bbaa_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_22 :
    m9t03_04bbaa_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_23 :
    m9t03_04bbaa_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_24 :
    m9t03_04bbaa_odBoxOk 9
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_25 :
    m9t03_04bbaa_odBoxOk 9
      ⟨93, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_26 :
    m9t03_04bbaa_odBoxOk 9
      ⟨95, 97, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_27 :
    m9t03_04bbaa_odBoxOk 9
      ⟨97, 99, 8, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_28 :
    m9t03_04bbaa_odBoxOk 9
      ⟨99, 101, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_29 :
    m9t03_04bbaa_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_30 :
    m9t03_04bbaa_odBoxOk 9
      ⟨103, 105, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_31 :
    m9t03_04bbaa_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_32 :
    m9t03_04bbaa_odBoxOk 9
      ⟨107, 111, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_33 :
    m9t03_04bbaa_odBoxOk 9
      ⟨111, 115, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_34 :
    m9t03_04bbaa_odBoxOk 9
      ⟨115, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_35 :
    m9t03_04bbaa_odBoxOk 9
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_36 :
    m9t03_04bbaa_odBoxOk 9
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_37 :
    m9t03_04bbaa_odBoxOk 9
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_38 :
    m9t03_04bbaa_odBoxOk 9
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_39 :
    m9t03_04bbaa_odBoxOk 9
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_40 :
    m9t03_04bbaa_odBoxOk 9
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_41 :
    m9t03_04bbaa_odBoxOk 9
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_42 :
    m9t03_04bbaa_odBoxOk 9
      ⟨147, 151, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_43 :
    m9t03_04bbaa_odBoxOk 9
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_44 :
    m9t03_04bbaa_odBoxOk 9
      ⟨155, 163, 8, 29, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_45 :
    m9t03_04bbaa_odBoxOk 9
      ⟨163, 171, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_46 :
    m9t03_04bbaa_odBoxOk 9
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_47 :
    m9t03_04bbaa_odBoxOk 9
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_48 :
    m9t03_04bbaa_odBoxOk 9
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_49 :
    m9t03_04bbaa_odBoxOk 9
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_50 :
    m9t03_04bbaa_odBoxOk 9
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_51 :
    m9t03_04bbaa_odBoxOk 9
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_52 :
    m9t03_04bbaa_odBoxOk 9
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_53 :
    m9t03_04bbaa_odBoxOk 9
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_54 :
    m9t03_04bbaa_odBoxOk 9
      ⟨235, 243, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_55 :
    m9t03_04bbaa_odBoxOk 9
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_56 :
    m9t03_04bbaa_odBoxOk 9
      ⟨251, 259, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_57 :
    m9t03_04bbaa_odBoxOk 9
      ⟨259, 267, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_58 :
    m9t03_04bbaa_odBoxOk 9
      ⟨267, 283, 8, 15, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_59 :
    m9t03_04bbaa_odBoxOk 9
      ⟨283, 299, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_60 :
    m9t03_04bbaa_odBoxOk 9
      ⟨299, 315, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_61 :
    m9t03_04bbaa_odBoxOk 9
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_62 :
    m9t03_04bbaa_odBoxOk 9
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_63 :
    m9t03_04bbaa_odBoxOk 9
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t03_04bbaa_od9_64 :
    m9t03_04bbaa_odBoxOk 9
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9t03_04bbaa_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t03_04bbaa_pPos m9t03_04bbaa_pNeg m9t03_04bbaa_pPosCol m9t03_04bbaa_pNegCol
      4134 4135 11104 11106 8000 9
      48 1 10 1 m9t03_04bbaa_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t03_04bbaa_od9_64 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
