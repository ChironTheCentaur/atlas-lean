/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A18baCore

/-!
# Mixed Odd Chunk 7 for `[0.5135,0.51425]x[1.2025,1.205]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m7a_18ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_18ba_od7_0 :
    m7a_18ba_odBoxOk 7
      ⟨64, 65, 8, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_1 :
    m7a_18ba_odBoxOk 7
      ⟨130, 131, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_2 :
    m7a_18ba_odBoxOk 7
      ⟨131, 132, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_3 :
    m7a_18ba_odBoxOk 7
      ⟨132, 133, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_4 :
    m7a_18ba_odBoxOk 7
      ⟨133, 134, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_5 :
    m7a_18ba_odBoxOk 7
      ⟨134, 135, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_6 :
    m7a_18ba_odBoxOk 7
      ⟨270, 271, 32, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_7 :
    m7a_18ba_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_8 :
    m7a_18ba_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_9 :
    m7a_18ba_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_10 :
    m7a_18ba_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_11 :
    m7a_18ba_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_12 :
    m7a_18ba_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_13 :
    m7a_18ba_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_14 :
    m7a_18ba_odBoxOk 7
      ⟨278, 279, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_15 :
    m7a_18ba_odBoxOk 7
      ⟨279, 280, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_16 :
    m7a_18ba_odBoxOk 7
      ⟨140, 141, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_17 :
    m7a_18ba_odBoxOk 7
      ⟨141, 142, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_18 :
    m7a_18ba_odBoxOk 7
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_19 :
    m7a_18ba_odBoxOk 7
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_20 :
    m7a_18ba_odBoxOk 7
      ⟨144, 145, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_21 :
    m7a_18ba_odBoxOk 7
      ⟨145, 146, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_22 :
    m7a_18ba_odBoxOk 7
      ⟨146, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_23 :
    m7a_18ba_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_24 :
    m7a_18ba_odBoxOk 7
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_25 :
    m7a_18ba_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_26 :
    m7a_18ba_odBoxOk 7
      ⟨75, 76, 8, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_27 :
    m7a_18ba_odBoxOk 7
      ⟨76, 77, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_28 :
    m7a_18ba_odBoxOk 7
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_29 :
    m7a_18ba_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_30 :
    m7a_18ba_odBoxOk 7
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_31 :
    m7a_18ba_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_32 :
    m7a_18ba_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_33 :
    m7a_18ba_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_34 :
    m7a_18ba_odBoxOk 7
      ⟨83, 84, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_35 :
    m7a_18ba_odBoxOk 7
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_36 :
    m7a_18ba_odBoxOk 7
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_37 :
    m7a_18ba_odBoxOk 7
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_38 :
    m7a_18ba_odBoxOk 7
      ⟨87, 89, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_39 :
    m7a_18ba_odBoxOk 7
      ⟨89, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_40 :
    m7a_18ba_odBoxOk 7
      ⟨91, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_41 :
    m7a_18ba_odBoxOk 7
      ⟨93, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_42 :
    m7a_18ba_odBoxOk 7
      ⟨95, 97, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_43 :
    m7a_18ba_odBoxOk 7
      ⟨97, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_44 :
    m7a_18ba_odBoxOk 7
      ⟨99, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_45 :
    m7a_18ba_odBoxOk 7
      ⟨101, 103, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_46 :
    m7a_18ba_odBoxOk 7
      ⟨103, 105, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_47 :
    m7a_18ba_odBoxOk 7
      ⟨105, 107, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_48 :
    m7a_18ba_odBoxOk 7
      ⟨107, 109, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_49 :
    m7a_18ba_odBoxOk 7
      ⟨109, 111, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_50 :
    m7a_18ba_odBoxOk 7
      ⟨111, 115, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_51 :
    m7a_18ba_odBoxOk 7
      ⟨115, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_52 :
    m7a_18ba_odBoxOk 7
      ⟨119, 123, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_53 :
    m7a_18ba_odBoxOk 7
      ⟨123, 127, 8, 33, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_54 :
    m7a_18ba_odBoxOk 7
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_55 :
    m7a_18ba_odBoxOk 7
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_56 :
    m7a_18ba_odBoxOk 7
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_57 :
    m7a_18ba_odBoxOk 7
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_58 :
    m7a_18ba_odBoxOk 7
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_59 :
    m7a_18ba_odBoxOk 7
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_60 :
    m7a_18ba_odBoxOk 7
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_61 :
    m7a_18ba_odBoxOk 7
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_62 :
    m7a_18ba_odBoxOk 7
      ⟨159, 167, 8, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_63 :
    m7a_18ba_odBoxOk 7
      ⟨167, 175, 8, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_64 :
    m7a_18ba_odBoxOk 7
      ⟨175, 183, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_65 :
    m7a_18ba_odBoxOk 7
      ⟨183, 191, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_66 :
    m7a_18ba_odBoxOk 7
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_67 :
    m7a_18ba_odBoxOk 7
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_68 :
    m7a_18ba_odBoxOk 7
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_69 :
    m7a_18ba_odBoxOk 7
      ⟨215, 223, 8, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_70 :
    m7a_18ba_odBoxOk 7
      ⟨223, 231, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_71 :
    m7a_18ba_odBoxOk 7
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_72 :
    m7a_18ba_odBoxOk 7
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_73 :
    m7a_18ba_odBoxOk 7
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_74 :
    m7a_18ba_odBoxOk 7
      ⟨255, 271, 8, 17, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_75 :
    m7a_18ba_odBoxOk 7
      ⟨271, 287, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_76 :
    m7a_18ba_odBoxOk 7
      ⟨287, 303, 8, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_77 :
    m7a_18ba_odBoxOk 7
      ⟨303, 319, 8, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_78 :
    m7a_18ba_odBoxOk 7
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_79 :
    m7a_18ba_odBoxOk 7
      ⟨335, 351, 8, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_80 :
    m7a_18ba_odBoxOk 7
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_81 :
    m7a_18ba_odBoxOk 7
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_18ba_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18ba_pPos m7a_18ba_pNeg m7a_18ba_pPosCol m7a_18ba_pNegCol
      2054 2057 4810 4820 4000 7
      48 1
      151 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18ba_pPos m7a_18ba_pNeg m7a_18ba_pPosCol m7a_18ba_pNegCol
      2054 2057 4810 4820 4000 7
      48 1
      8 1 (m7a_18ba_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_59 <|
  hr
private theorem m7a_18ba_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18ba_pPos m7a_18ba_pNeg m7a_18ba_pPosCol m7a_18ba_pNegCol
      2054 2057 4810 4820 4000 7
      48 1
      151 8 m7a_18ba_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_18ba_od7_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_18ba_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_18ba_pPos m7a_18ba_pNeg m7a_18ba_pPosCol m7a_18ba_pNegCol
      2054 2057 4810 4820 4000 7
      48 1
      8 1 m7a_18ba_od7_boxes = true :=
  m7a_18ba_od7_ok_s0 <|
  m7a_18ba_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
