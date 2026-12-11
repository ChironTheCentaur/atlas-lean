/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DHiR1L00Core

/-!
# Mixed Odd Chunk 8 for `[0.51425,0.5145]x[1.368,1.3695]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [8..8]` for `hr1l_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem hr1l_00_od8_0 :
    hr1l_00_odBoxOk 8
      ⟨72, 73, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_1 :
    hr1l_00_odBoxOk 8
      ⟨73, 74, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_2 :
    hr1l_00_odBoxOk 8
      ⟨74, 75, 8, 39, 8, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_3 :
    hr1l_00_odBoxOk 8
      ⟨75, 76, 8, 39, 9, 1, true⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_4 :
    hr1l_00_odBoxOk 8
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_5 :
    hr1l_00_odBoxOk 8
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_6 :
    hr1l_00_odBoxOk 8
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_7 :
    hr1l_00_odBoxOk 8
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_8 :
    hr1l_00_odBoxOk 8
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_9 :
    hr1l_00_odBoxOk 8
      ⟨157, 158, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_10 :
    hr1l_00_odBoxOk 8
      ⟨158, 159, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_11 :
    hr1l_00_odBoxOk 8
      ⟨318, 319, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_12 :
    hr1l_00_odBoxOk 8
      ⟨319, 320, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_13 :
    hr1l_00_odBoxOk 8
      ⟨320, 321, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_14 :
    hr1l_00_odBoxOk 8
      ⟨321, 322, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_15 :
    hr1l_00_odBoxOk 8
      ⟨322, 323, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_16 :
    hr1l_00_odBoxOk 8
      ⟨323, 324, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_17 :
    hr1l_00_odBoxOk 8
      ⟨324, 325, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_18 :
    hr1l_00_odBoxOk 8
      ⟨325, 326, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_19 :
    hr1l_00_odBoxOk 8
      ⟨326, 327, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_20 :
    hr1l_00_odBoxOk 8
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_21 :
    hr1l_00_odBoxOk 8
      ⟨328, 329, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_22 :
    hr1l_00_odBoxOk 8
      ⟨329, 330, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_23 :
    hr1l_00_odBoxOk 8
      ⟨330, 331, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_24 :
    hr1l_00_odBoxOk 8
      ⟨331, 332, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_25 :
    hr1l_00_odBoxOk 8
      ⟨332, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_26 :
    hr1l_00_odBoxOk 8
      ⟨333, 334, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_27 :
    hr1l_00_odBoxOk 8
      ⟨167, 168, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_28 :
    hr1l_00_odBoxOk 8
      ⟨168, 169, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_29 :
    hr1l_00_odBoxOk 8
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_30 :
    hr1l_00_odBoxOk 8
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_31 :
    hr1l_00_odBoxOk 8
      ⟨171, 172, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_32 :
    hr1l_00_odBoxOk 8
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_33 :
    hr1l_00_odBoxOk 8
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_34 :
    hr1l_00_odBoxOk 8
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_35 :
    hr1l_00_odBoxOk 8
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_36 :
    hr1l_00_odBoxOk 8
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_37 :
    hr1l_00_odBoxOk 8
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_38 :
    hr1l_00_odBoxOk 8
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_39 :
    hr1l_00_odBoxOk 8
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_40 :
    hr1l_00_odBoxOk 8
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_41 :
    hr1l_00_odBoxOk 8
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_42 :
    hr1l_00_odBoxOk 8
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_43 :
    hr1l_00_odBoxOk 8
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_44 :
    hr1l_00_odBoxOk 8
      ⟨92, 93, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_45 :
    hr1l_00_odBoxOk 8
      ⟨93, 94, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_46 :
    hr1l_00_odBoxOk 8
      ⟨94, 95, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_47 :
    hr1l_00_odBoxOk 8
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_48 :
    hr1l_00_odBoxOk 8
      ⟨96, 97, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_49 :
    hr1l_00_odBoxOk 8
      ⟨97, 98, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_50 :
    hr1l_00_odBoxOk 8
      ⟨98, 99, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_51 :
    hr1l_00_odBoxOk 8
      ⟨99, 100, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_52 :
    hr1l_00_odBoxOk 8
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_53 :
    hr1l_00_odBoxOk 8
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_54 :
    hr1l_00_odBoxOk 8
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_55 :
    hr1l_00_odBoxOk 8
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_56 :
    hr1l_00_odBoxOk 8
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_57 :
    hr1l_00_odBoxOk 8
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_58 :
    hr1l_00_odBoxOk 8
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_59 :
    hr1l_00_odBoxOk 8
      ⟨107, 108, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_60 :
    hr1l_00_odBoxOk 8
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_61 :
    hr1l_00_odBoxOk 8
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_62 :
    hr1l_00_odBoxOk 8
      ⟨55, 56, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_63 :
    hr1l_00_odBoxOk 8
      ⟨56, 57, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_64 :
    hr1l_00_odBoxOk 8
      ⟨57, 58, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_65 :
    hr1l_00_odBoxOk 8
      ⟨58, 59, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_66 :
    hr1l_00_odBoxOk 8
      ⟨59, 60, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_67 :
    hr1l_00_odBoxOk 8
      ⟨60, 61, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_68 :
    hr1l_00_odBoxOk 8
      ⟨61, 62, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_69 :
    hr1l_00_odBoxOk 8
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_70 :
    hr1l_00_odBoxOk 8
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_71 :
    hr1l_00_odBoxOk 8
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_72 :
    hr1l_00_odBoxOk 8
      ⟨65, 67, 4, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_73 :
    hr1l_00_odBoxOk 8
      ⟨67, 69, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_74 :
    hr1l_00_odBoxOk 8
      ⟨69, 71, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_75 :
    hr1l_00_odBoxOk 8
      ⟨71, 73, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_76 :
    hr1l_00_odBoxOk 8
      ⟨73, 75, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_77 :
    hr1l_00_odBoxOk 8
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_78 :
    hr1l_00_odBoxOk 8
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_79 :
    hr1l_00_odBoxOk 8
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_80 :
    hr1l_00_odBoxOk 8
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_81 :
    hr1l_00_odBoxOk 8
      ⟨83, 87, 4, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_82 :
    hr1l_00_odBoxOk 8
      ⟨87, 91, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_83 :
    hr1l_00_odBoxOk 8
      ⟨91, 95, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_84 :
    hr1l_00_odBoxOk 8
      ⟨95, 99, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_85 :
    hr1l_00_odBoxOk 8
      ⟨99, 103, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_86 :
    hr1l_00_odBoxOk 8
      ⟨103, 107, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_87 :
    hr1l_00_odBoxOk 8
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_88 :
    hr1l_00_odBoxOk 8
      ⟨111, 115, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_89 :
    hr1l_00_odBoxOk 8
      ⟨115, 119, 4, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_90 :
    hr1l_00_odBoxOk 8
      ⟨119, 127, 4, 19, 7, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_91 :
    hr1l_00_odBoxOk 8
      ⟨127, 135, 4, 17, 6, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_92 :
    hr1l_00_odBoxOk 8
      ⟨135, 143, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_93 :
    hr1l_00_odBoxOk 8
      ⟨143, 151, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_94 :
    hr1l_00_odBoxOk 8
      ⟨151, 159, 4, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_95 :
    hr1l_00_odBoxOk 8
      ⟨159, 167, 4, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_96 :
    hr1l_00_odBoxOk 8
      ⟨167, 175, 4, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_97 :
    hr1l_00_odBoxOk 8
      ⟨175, 183, 4, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_98 :
    hr1l_00_odBoxOk 8
      ⟨183, 192, 4, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem hr1l_00_od8_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 8
      48 1
      108 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 8
      48 1
      9 1 (hr1l_00_od8_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_59 <|
  hr
private theorem hr1l_00_od8_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 8
      48 1
      108 8 hr1l_00_od8_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) hr1l_00_od8_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem hr1l_00_od8_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      hr1l_00_pPos hr1l_00_pNeg hr1l_00_pPosCol hr1l_00_pNegCol
      2057 2058 5472 5478 4000 8
      48 1
      9 1 hr1l_00_od8_boxes = true :=
  hr1l_00_od8_ok_s0 <|
  hr1l_00_od8_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
