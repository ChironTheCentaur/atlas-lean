/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB00bCore

/-!
# Mixed Odd Chunk 9 for `[0.5155,0.516]x[1.37875,1.380313]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [9..9]` for `m9abb_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_00b_od9_0 :
    m9abb_00b_odBoxOk 9
      ⟨160, 161, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_1 :
    m9abb_00b_odBoxOk 9
      ⟨161, 162, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_2 :
    m9abb_00b_odBoxOk 9
      ⟨162, 163, 16, 38, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_3 :
    m9abb_00b_odBoxOk 9
      ⟨163, 164, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_4 :
    m9abb_00b_odBoxOk 9
      ⟨164, 165, 16, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_5 :
    m9abb_00b_odBoxOk 9
      ⟨165, 166, 16, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_6 :
    m9abb_00b_odBoxOk 9
      ⟨332, 333, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_7 :
    m9abb_00b_odBoxOk 9
      ⟨333, 334, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_8 :
    m9abb_00b_odBoxOk 9
      ⟨334, 335, 32, 38, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_9 :
    m9abb_00b_odBoxOk 9
      ⟨335, 336, 32, 38, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_10 :
    m9abb_00b_odBoxOk 9
      ⟨336, 337, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_11 :
    m9abb_00b_odBoxOk 9
      ⟨337, 338, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_12 :
    m9abb_00b_odBoxOk 9
      ⟨338, 339, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_13 :
    m9abb_00b_odBoxOk 9
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_14 :
    m9abb_00b_odBoxOk 9
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_15 :
    m9abb_00b_odBoxOk 9
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_16 :
    m9abb_00b_odBoxOk 9
      ⟨171, 172, 16, 38, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_17 :
    m9abb_00b_odBoxOk 9
      ⟨172, 173, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_18 :
    m9abb_00b_odBoxOk 9
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_19 :
    m9abb_00b_odBoxOk 9
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_20 :
    m9abb_00b_odBoxOk 9
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_21 :
    m9abb_00b_odBoxOk 9
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_22 :
    m9abb_00b_odBoxOk 9
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_23 :
    m9abb_00b_odBoxOk 9
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_24 :
    m9abb_00b_odBoxOk 9
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_25 :
    m9abb_00b_odBoxOk 9
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_26 :
    m9abb_00b_odBoxOk 9
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_27 :
    m9abb_00b_odBoxOk 9
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_28 :
    m9abb_00b_odBoxOk 9
      ⟨95, 97, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_29 :
    m9abb_00b_odBoxOk 9
      ⟨97, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_30 :
    m9abb_00b_odBoxOk 9
      ⟨99, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_31 :
    m9abb_00b_odBoxOk 9
      ⟨101, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_32 :
    m9abb_00b_odBoxOk 9
      ⟨103, 105, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_33 :
    m9abb_00b_odBoxOk 9
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_34 :
    m9abb_00b_odBoxOk 9
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_35 :
    m9abb_00b_odBoxOk 9
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_36 :
    m9abb_00b_odBoxOk 9
      ⟨111, 113, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_37 :
    m9abb_00b_odBoxOk 9
      ⟨113, 115, 8, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_38 :
    m9abb_00b_odBoxOk 9
      ⟨115, 117, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_39 :
    m9abb_00b_odBoxOk 9
      ⟨117, 121, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_40 :
    m9abb_00b_odBoxOk 9
      ⟨121, 125, 8, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_41 :
    m9abb_00b_odBoxOk 9
      ⟨125, 129, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_42 :
    m9abb_00b_odBoxOk 9
      ⟨129, 133, 8, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_43 :
    m9abb_00b_odBoxOk 9
      ⟨133, 137, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_44 :
    m9abb_00b_odBoxOk 9
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_45 :
    m9abb_00b_odBoxOk 9
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_46 :
    m9abb_00b_odBoxOk 9
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_47 :
    m9abb_00b_odBoxOk 9
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_48 :
    m9abb_00b_odBoxOk 9
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_49 :
    m9abb_00b_odBoxOk 9
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_50 :
    m9abb_00b_odBoxOk 9
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_51 :
    m9abb_00b_odBoxOk 9
      ⟨165, 169, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_52 :
    m9abb_00b_odBoxOk 9
      ⟨169, 173, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_53 :
    m9abb_00b_odBoxOk 9
      ⟨173, 177, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_54 :
    m9abb_00b_odBoxOk 9
      ⟨177, 181, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_55 :
    m9abb_00b_odBoxOk 9
      ⟨181, 185, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_56 :
    m9abb_00b_odBoxOk 9
      ⟨185, 189, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_57 :
    m9abb_00b_odBoxOk 9
      ⟨189, 197, 8, 25, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_58 :
    m9abb_00b_odBoxOk 9
      ⟨197, 205, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_59 :
    m9abb_00b_odBoxOk 9
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_60 :
    m9abb_00b_odBoxOk 9
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_61 :
    m9abb_00b_odBoxOk 9
      ⟨221, 229, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_62 :
    m9abb_00b_odBoxOk 9
      ⟨229, 237, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_63 :
    m9abb_00b_odBoxOk 9
      ⟨237, 245, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_64 :
    m9abb_00b_odBoxOk 9
      ⟨245, 253, 8, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_65 :
    m9abb_00b_odBoxOk 9
      ⟨253, 261, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_66 :
    m9abb_00b_odBoxOk 9
      ⟨261, 269, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_67 :
    m9abb_00b_odBoxOk 9
      ⟨269, 277, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_68 :
    m9abb_00b_odBoxOk 9
      ⟨277, 285, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_69 :
    m9abb_00b_odBoxOk 9
      ⟨285, 293, 8, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_70 :
    m9abb_00b_odBoxOk 9
      ⟨293, 301, 8, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_71 :
    m9abb_00b_odBoxOk 9
      ⟨301, 317, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_72 :
    m9abb_00b_odBoxOk 9
      ⟨317, 333, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_73 :
    m9abb_00b_odBoxOk 9
      ⟨333, 349, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_74 :
    m9abb_00b_odBoxOk 9
      ⟨349, 365, 8, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_00b_od9_75 :
    m9abb_00b_odBoxOk 9
      ⟨365, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
theorem m9abb_00b_od9_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_00b_pPos m9abb_00b_pNeg m9abb_00b_pPosCol m9abb_00b_pNegCol
      8248 8256 22060 22085 16000 9
      48 1 10 1 m9abb_00b_od9_boxes = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_59 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_00b_od9_75 <|
  checkOddSpinBoxesFast_nil (by decide)


end Bootstrap3D
end Criticality
end Ising
end StatMech
