/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0600aaabCore

/-!
# Mixed Odd Chunk 10 for `[0.515125,0.51525]x[1.394,1.39425]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [10..10]` for `m9t06_00aaab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06_00aaab_od10_0 :
    m9t06_00aaab_odBoxOk 10
      ⟨88, 89, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_1 :
    m9t06_00aaab_odBoxOk 10
      ⟨89, 90, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_2 :
    m9t06_00aaab_odBoxOk 10
      ⟨90, 91, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_3 :
    m9t06_00aaab_odBoxOk 10
      ⟨91, 92, 8, 37, 7, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_4 :
    m9t06_00aaab_odBoxOk 10
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_5 :
    m9t06_00aaab_odBoxOk 10
      ⟨93, 94, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_6 :
    m9t06_00aaab_odBoxOk 10
      ⟨94, 95, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_7 :
    m9t06_00aaab_odBoxOk 10
      ⟨95, 96, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_8 :
    m9t06_00aaab_odBoxOk 10
      ⟨96, 97, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_9 :
    m9t06_00aaab_odBoxOk 10
      ⟨97, 98, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_10 :
    m9t06_00aaab_odBoxOk 10
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_11 :
    m9t06_00aaab_odBoxOk 10
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_12 :
    m9t06_00aaab_odBoxOk 10
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_13 :
    m9t06_00aaab_odBoxOk 10
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_14 :
    m9t06_00aaab_odBoxOk 10
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_15 :
    m9t06_00aaab_odBoxOk 10
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_16 :
    m9t06_00aaab_odBoxOk 10
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_17 :
    m9t06_00aaab_odBoxOk 10
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_18 :
    m9t06_00aaab_odBoxOk 10
      ⟨102, 103, 8, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_19 :
    m9t06_00aaab_odBoxOk 10
      ⟨103, 104, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_20 :
    m9t06_00aaab_odBoxOk 10
      ⟨104, 105, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_21 :
    m9t06_00aaab_odBoxOk 10
      ⟨105, 106, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_22 :
    m9t06_00aaab_odBoxOk 10
      ⟨106, 107, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_23 :
    m9t06_00aaab_odBoxOk 10
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_24 :
    m9t06_00aaab_odBoxOk 10
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_25 :
    m9t06_00aaab_odBoxOk 10
      ⟨109, 110, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_26 :
    m9t06_00aaab_odBoxOk 10
      ⟨110, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_27 :
    m9t06_00aaab_odBoxOk 10
      ⟨111, 112, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_28 :
    m9t06_00aaab_odBoxOk 10
      ⟨112, 113, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_29 :
    m9t06_00aaab_odBoxOk 10
      ⟨113, 114, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_30 :
    m9t06_00aaab_odBoxOk 10
      ⟨114, 115, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_31 :
    m9t06_00aaab_odBoxOk 10
      ⟨115, 116, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_32 :
    m9t06_00aaab_odBoxOk 10
      ⟨116, 117, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_33 :
    m9t06_00aaab_odBoxOk 10
      ⟨117, 118, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_34 :
    m9t06_00aaab_odBoxOk 10
      ⟨59, 60, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_35 :
    m9t06_00aaab_odBoxOk 10
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_36 :
    m9t06_00aaab_odBoxOk 10
      ⟨61, 62, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_37 :
    m9t06_00aaab_odBoxOk 10
      ⟨62, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_38 :
    m9t06_00aaab_odBoxOk 10
      ⟨63, 64, 4, 33, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_39 :
    m9t06_00aaab_odBoxOk 10
      ⟨64, 65, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_40 :
    m9t06_00aaab_odBoxOk 10
      ⟨65, 66, 4, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_41 :
    m9t06_00aaab_odBoxOk 10
      ⟨66, 67, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_42 :
    m9t06_00aaab_odBoxOk 10
      ⟨67, 68, 4, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_43 :
    m9t06_00aaab_odBoxOk 10
      ⟨68, 69, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_44 :
    m9t06_00aaab_odBoxOk 10
      ⟨69, 70, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_45 :
    m9t06_00aaab_odBoxOk 10
      ⟨70, 71, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_46 :
    m9t06_00aaab_odBoxOk 10
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_47 :
    m9t06_00aaab_odBoxOk 10
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_48 :
    m9t06_00aaab_odBoxOk 10
      ⟨73, 75, 4, 30, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_49 :
    m9t06_00aaab_odBoxOk 10
      ⟨75, 77, 4, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_50 :
    m9t06_00aaab_odBoxOk 10
      ⟨77, 79, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_51 :
    m9t06_00aaab_odBoxOk 10
      ⟨79, 81, 4, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_52 :
    m9t06_00aaab_odBoxOk 10
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_53 :
    m9t06_00aaab_odBoxOk 10
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_54 :
    m9t06_00aaab_odBoxOk 10
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_55 :
    m9t06_00aaab_odBoxOk 10
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_56 :
    m9t06_00aaab_odBoxOk 10
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_57 :
    m9t06_00aaab_odBoxOk 10
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_58 :
    m9t06_00aaab_odBoxOk 10
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_59 :
    m9t06_00aaab_odBoxOk 10
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_60 :
    m9t06_00aaab_odBoxOk 10
      ⟨97, 99, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_61 :
    m9t06_00aaab_odBoxOk 10
      ⟨99, 103, 4, 24, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_62 :
    m9t06_00aaab_odBoxOk 10
      ⟨103, 107, 4, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_63 :
    m9t06_00aaab_odBoxOk 10
      ⟨107, 111, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_64 :
    m9t06_00aaab_odBoxOk 10
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_65 :
    m9t06_00aaab_odBoxOk 10
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_66 :
    m9t06_00aaab_odBoxOk 10
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_67 :
    m9t06_00aaab_odBoxOk 10
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_68 :
    m9t06_00aaab_odBoxOk 10
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_69 :
    m9t06_00aaab_odBoxOk 10
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_70 :
    m9t06_00aaab_odBoxOk 10
      ⟨135, 139, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_71 :
    m9t06_00aaab_odBoxOk 10
      ⟨139, 143, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_72 :
    m9t06_00aaab_odBoxOk 10
      ⟨143, 147, 4, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_73 :
    m9t06_00aaab_odBoxOk 10
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_74 :
    m9t06_00aaab_odBoxOk 10
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_75 :
    m9t06_00aaab_odBoxOk 10
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_76 :
    m9t06_00aaab_odBoxOk 10
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_77 :
    m9t06_00aaab_odBoxOk 10
      ⟨163, 171, 4, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_78 :
    m9t06_00aaab_odBoxOk 10
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_79 :
    m9t06_00aaab_odBoxOk 10
      ⟨358, 371, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_80 :
    m9t06_00aaab_odBoxOk 10
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06_00aaab_od10_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 10
      48 1
      97 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 10
      48 1
      11 1 (m9t06_00aaab_od10_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_59 <|
  hr
private theorem m9t06_00aaab_od10_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 10
      48 1
      97 4 m9t06_00aaab_od10_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06_00aaab_od10_80 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06_00aaab_od10_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06_00aaab_pPos m9t06_00aaab_pNeg m9t06_00aaab_pPosCol m9t06_00aaab_pNegCol
      4121 4122 11152 11154 8000 10
      48 1
      11 1 m9t06_00aaab_od10_boxes = true :=
  m9t06_00aaab_od10_ok_s0 <|
  m9t06_00aaab_od10_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
