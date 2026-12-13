/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BS00Core

/-!
# Mixed Odd Chunk 8 for `[0.517,0.5177]x[1.3915,1.392]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `b5bs_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bs_00_od8_0 :
    b5bs_00_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_1 :
    b5bs_00_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_2 :
    b5bs_00_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_3 :
    b5bs_00_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_4 :
    b5bs_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_5 :
    b5bs_00_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_6 :
    b5bs_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_7 :
    b5bs_00_odBoxOk 8
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_8 :
    b5bs_00_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_9 :
    b5bs_00_odBoxOk 8
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_10 :
    b5bs_00_odBoxOk 8
      ⟨158, 159, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_11 :
    b5bs_00_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_12 :
    b5bs_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_13 :
    b5bs_00_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_14 :
    b5bs_00_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_15 :
    b5bs_00_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_16 :
    b5bs_00_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_17 :
    b5bs_00_odBoxOk 8
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_18 :
    b5bs_00_odBoxOk 8
      ⟨325, 326, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_19 :
    b5bs_00_odBoxOk 8
      ⟨326, 327, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_20 :
    b5bs_00_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_21 :
    b5bs_00_odBoxOk 8
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_22 :
    b5bs_00_odBoxOk 8
      ⟨329, 330, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_23 :
    b5bs_00_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_24 :
    b5bs_00_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_25 :
    b5bs_00_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_26 :
    b5bs_00_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_27 :
    b5bs_00_odBoxOk 8
      ⟨167, 168, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_28 :
    b5bs_00_odBoxOk 8
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_29 :
    b5bs_00_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_30 :
    b5bs_00_odBoxOk 8
      ⟨170, 171, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_31 :
    b5bs_00_odBoxOk 8
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_32 :
    b5bs_00_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_33 :
    b5bs_00_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_34 :
    b5bs_00_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_35 :
    b5bs_00_odBoxOk 8
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_36 :
    b5bs_00_odBoxOk 8
      ⟨88, 89, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_37 :
    b5bs_00_odBoxOk 8
      ⟨89, 90, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_38 :
    b5bs_00_odBoxOk 8
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_39 :
    b5bs_00_odBoxOk 8
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_40 :
    b5bs_00_odBoxOk 8
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_41 :
    b5bs_00_odBoxOk 8
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_42 :
    b5bs_00_odBoxOk 8
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_43 :
    b5bs_00_odBoxOk 8
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_44 :
    b5bs_00_odBoxOk 8
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_45 :
    b5bs_00_odBoxOk 8
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_46 :
    b5bs_00_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_47 :
    b5bs_00_odBoxOk 8
      ⟨99, 100, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_48 :
    b5bs_00_odBoxOk 8
      ⟨100, 101, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_49 :
    b5bs_00_odBoxOk 8
      ⟨101, 102, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_50 :
    b5bs_00_odBoxOk 8
      ⟨102, 103, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_51 :
    b5bs_00_odBoxOk 8
      ⟨103, 105, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_52 :
    b5bs_00_odBoxOk 8
      ⟨105, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_53 :
    b5bs_00_odBoxOk 8
      ⟨107, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_54 :
    b5bs_00_odBoxOk 8
      ⟨109, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_55 :
    b5bs_00_odBoxOk 8
      ⟨111, 113, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_56 :
    b5bs_00_odBoxOk 8
      ⟨113, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_57 :
    b5bs_00_odBoxOk 8
      ⟨115, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_58 :
    b5bs_00_odBoxOk 8
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_59 :
    b5bs_00_odBoxOk 8
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_60 :
    b5bs_00_odBoxOk 8
      ⟨121, 123, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_61 :
    b5bs_00_odBoxOk 8
      ⟨123, 125, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_62 :
    b5bs_00_odBoxOk 8
      ⟨125, 129, 8, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_63 :
    b5bs_00_odBoxOk 8
      ⟨129, 133, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_64 :
    b5bs_00_odBoxOk 8
      ⟨133, 137, 8, 32, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_65 :
    b5bs_00_odBoxOk 8
      ⟨137, 141, 8, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_66 :
    b5bs_00_odBoxOk 8
      ⟨141, 145, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_67 :
    b5bs_00_odBoxOk 8
      ⟨145, 149, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_68 :
    b5bs_00_odBoxOk 8
      ⟨149, 153, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_69 :
    b5bs_00_odBoxOk 8
      ⟨153, 157, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_70 :
    b5bs_00_odBoxOk 8
      ⟨157, 161, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_71 :
    b5bs_00_odBoxOk 8
      ⟨161, 165, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_72 :
    b5bs_00_odBoxOk 8
      ⟨165, 173, 8, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_73 :
    b5bs_00_odBoxOk 8
      ⟨173, 181, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_74 :
    b5bs_00_odBoxOk 8
      ⟨181, 189, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_75 :
    b5bs_00_odBoxOk 8
      ⟨189, 197, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_76 :
    b5bs_00_odBoxOk 8
      ⟨197, 205, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_77 :
    b5bs_00_odBoxOk 8
      ⟨205, 213, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_78 :
    b5bs_00_odBoxOk 8
      ⟨213, 221, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_79 :
    b5bs_00_odBoxOk 8
      ⟨221, 229, 8, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_80 :
    b5bs_00_odBoxOk 8
      ⟨229, 237, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_81 :
    b5bs_00_odBoxOk 8
      ⟨237, 245, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_82 :
    b5bs_00_odBoxOk 8
      ⟨245, 261, 8, 18, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_83 :
    b5bs_00_odBoxOk 8
      ⟨261, 277, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_84 :
    b5bs_00_odBoxOk 8
      ⟨277, 293, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_85 :
    b5bs_00_odBoxOk 8
      ⟨293, 309, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_86 :
    b5bs_00_odBoxOk 8
      ⟨309, 325, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_87 :
    b5bs_00_odBoxOk 8
      ⟨325, 341, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_88 :
    b5bs_00_odBoxOk 8
      ⟨341, 357, 8, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_89 :
    b5bs_00_odBoxOk 8
      ⟨714, 741, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_90 :
    b5bs_00_odBoxOk 8
      ⟨741, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bs_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 8
      48 1
      121 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 8
      48 1
      9 1 (b5bs_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_59 <|
  hr
private theorem b5bs_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 8
      48 1
      121 8 b5bs_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bs_00_od8_90 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bs_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bs_00_pPos b5bs_00_pNeg b5bs_00_pPosCol b5bs_00_pNegCol
      5170 5177 13915 13920 10000 8
      48 1
      9 1 b5bs_00_od8_boxes = true :=
  b5bs_00_od8_ok_s0 <|
  b5bs_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
