/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A19abbCore

/-!
# Mixed Odd Chunk 4 for `[0.51425,0.515]x[1.20625,1.2075]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7a_19abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_19abb_od4_0 :
    m7a_19abb_odBoxOk 4
      ⟨80, 81, 16, 43, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_1 :
    m7a_19abb_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_2 :
    m7a_19abb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_3 :
    m7a_19abb_odBoxOk 4
      ⟨83, 85, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_4 :
    m7a_19abb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_5 :
    m7a_19abb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_6 :
    m7a_19abb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_7 :
    m7a_19abb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_8 :
    m7a_19abb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_9 :
    m7a_19abb_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_10 :
    m7a_19abb_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_11 :
    m7a_19abb_odBoxOk 4
      ⟨92, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_12 :
    m7a_19abb_odBoxOk 4
      ⟨93, 94, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_13 :
    m7a_19abb_odBoxOk 4
      ⟨94, 95, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_14 :
    m7a_19abb_odBoxOk 4
      ⟨95, 96, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_15 :
    m7a_19abb_odBoxOk 4
      ⟨96, 97, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_16 :
    m7a_19abb_odBoxOk 4
      ⟨97, 98, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_17 :
    m7a_19abb_odBoxOk 4
      ⟨98, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_18 :
    m7a_19abb_odBoxOk 4
      ⟨99, 100, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_19 :
    m7a_19abb_odBoxOk 4
      ⟨100, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_20 :
    m7a_19abb_odBoxOk 4
      ⟨101, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_21 :
    m7a_19abb_odBoxOk 4
      ⟨103, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_22 :
    m7a_19abb_odBoxOk 4
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_23 :
    m7a_19abb_odBoxOk 4
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_24 :
    m7a_19abb_odBoxOk 4
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_25 :
    m7a_19abb_odBoxOk 4
      ⟨111, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_26 :
    m7a_19abb_odBoxOk 4
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_27 :
    m7a_19abb_odBoxOk 4
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_28 :
    m7a_19abb_odBoxOk 4
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_29 :
    m7a_19abb_odBoxOk 4
      ⟨119, 123, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_30 :
    m7a_19abb_odBoxOk 4
      ⟨123, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_31 :
    m7a_19abb_odBoxOk 4
      ⟨127, 131, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_32 :
    m7a_19abb_odBoxOk 4
      ⟨131, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_33 :
    m7a_19abb_odBoxOk 4
      ⟨135, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_34 :
    m7a_19abb_odBoxOk 4
      ⟨139, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_35 :
    m7a_19abb_odBoxOk 4
      ⟨143, 147, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_36 :
    m7a_19abb_odBoxOk 4
      ⟨147, 151, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_37 :
    m7a_19abb_odBoxOk 4
      ⟨151, 155, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_38 :
    m7a_19abb_odBoxOk 4
      ⟨155, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_39 :
    m7a_19abb_odBoxOk 4
      ⟨159, 163, 16, 39, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_40 :
    m7a_19abb_odBoxOk 4
      ⟨163, 167, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_41 :
    m7a_19abb_odBoxOk 4
      ⟨167, 171, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_42 :
    m7a_19abb_odBoxOk 4
      ⟨171, 175, 16, 38, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_43 :
    m7a_19abb_odBoxOk 4
      ⟨175, 183, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_44 :
    m7a_19abb_odBoxOk 4
      ⟨183, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_45 :
    m7a_19abb_odBoxOk 4
      ⟨191, 199, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_46 :
    m7a_19abb_odBoxOk 4
      ⟨199, 207, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_47 :
    m7a_19abb_odBoxOk 4
      ⟨207, 215, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_48 :
    m7a_19abb_odBoxOk 4
      ⟨215, 223, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_49 :
    m7a_19abb_odBoxOk 4
      ⟨223, 231, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_50 :
    m7a_19abb_odBoxOk 4
      ⟨231, 239, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_51 :
    m7a_19abb_odBoxOk 4
      ⟨239, 247, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_52 :
    m7a_19abb_odBoxOk 4
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_53 :
    m7a_19abb_odBoxOk 4
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_54 :
    m7a_19abb_odBoxOk 4
      ⟨263, 271, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_55 :
    m7a_19abb_odBoxOk 4
      ⟨271, 287, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_56 :
    m7a_19abb_odBoxOk 4
      ⟨287, 303, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_57 :
    m7a_19abb_odBoxOk 4
      ⟨303, 319, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_58 :
    m7a_19abb_odBoxOk 4
      ⟨319, 335, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_59 :
    m7a_19abb_odBoxOk 4
      ⟨335, 351, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_60 :
    m7a_19abb_odBoxOk 4
      ⟨351, 367, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_61 :
    m7a_19abb_odBoxOk 4
      ⟨367, 383, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_62 :
    m7a_19abb_odBoxOk 4
      ⟨383, 399, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_63 :
    m7a_19abb_odBoxOk 4
      ⟨399, 415, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_64 :
    m7a_19abb_odBoxOk 4
      ⟨415, 431, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_65 :
    m7a_19abb_odBoxOk 4
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_66 :
    m7a_19abb_odBoxOk 4
      ⟨447, 479, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_67 :
    m7a_19abb_odBoxOk 4
      ⟨479, 511, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_68 :
    m7a_19abb_odBoxOk 4
      ⟨511, 543, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_69 :
    m7a_19abb_odBoxOk 4
      ⟨543, 575, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_70 :
    m7a_19abb_odBoxOk 4
      ⟨575, 607, 16, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_71 :
    m7a_19abb_odBoxOk 4
      ⟨607, 639, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_72 :
    m7a_19abb_odBoxOk 4
      ⟨639, 671, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_73 :
    m7a_19abb_odBoxOk 4
      ⟨671, 703, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_74 :
    m7a_19abb_odBoxOk 4
      ⟨703, 735, 16, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_19abb_od4_75 :
    m7a_19abb_odBoxOk 4
      ⟨735, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m7a_19abb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_19abb_pPos m7a_19abb_pNeg m7a_19abb_pPosCol m7a_19abb_pNegCol
      2057 2060 4825 4830 4000 4
      48 1 5 1 m7a_19abb_od4_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_19abb_od4_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
