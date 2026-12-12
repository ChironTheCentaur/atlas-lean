/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM4Hi02Core

/-!
# Mixed Odd Chunk 1 for `[0.5065,0.507]x[1.255,1.2625]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [2..2]` for `m4hi_02` (`Λ = 9`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m4hi_02_od2_0 :
    m4hi_02_odBoxOk 2
      ⟨24, 25, 8, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_1 :
    m4hi_02_odBoxOk 2
      ⟨50, 51, 16, 37, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_2 :
    m4hi_02_odBoxOk 2
      ⟨51, 52, 16, 37, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_3 :
    m4hi_02_odBoxOk 2
      ⟨52, 53, 16, 37, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_4 :
    m4hi_02_odBoxOk 2
      ⟨53, 54, 16, 37, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_5 :
    m4hi_02_odBoxOk 2
      ⟨54, 55, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_6 :
    m4hi_02_odBoxOk 2
      ⟨55, 56, 16, 37, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_7 :
    m4hi_02_odBoxOk 2
      ⟨112, 113, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_8 :
    m4hi_02_odBoxOk 2
      ⟨113, 114, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_9 :
    m4hi_02_odBoxOk 2
      ⟨114, 115, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_10 :
    m4hi_02_odBoxOk 2
      ⟨115, 117, 32, 37, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_11 :
    m4hi_02_odBoxOk 2
      ⟨117, 119, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_12 :
    m4hi_02_odBoxOk 2
      ⟨119, 121, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_13 :
    m4hi_02_odBoxOk 2
      ⟨121, 123, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_14 :
    m4hi_02_odBoxOk 2
      ⟨123, 125, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_15 :
    m4hi_02_odBoxOk 2
      ⟨125, 127, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_16 :
    m4hi_02_odBoxOk 2
      ⟨127, 129, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_17 :
    m4hi_02_odBoxOk 2
      ⟨129, 131, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_18 :
    m4hi_02_odBoxOk 2
      ⟨131, 133, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_19 :
    m4hi_02_odBoxOk 2
      ⟨133, 135, 32, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_20 :
    m4hi_02_odBoxOk 2
      ⟨135, 137, 32, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_21 :
    m4hi_02_odBoxOk 2
      ⟨137, 138, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_22 :
    m4hi_02_odBoxOk 2
      ⟨138, 139, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_23 :
    m4hi_02_odBoxOk 2
      ⟨139, 140, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_24 :
    m4hi_02_odBoxOk 2
      ⟨140, 141, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_25 :
    m4hi_02_odBoxOk 2
      ⟨141, 142, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_26 :
    m4hi_02_odBoxOk 2
      ⟨142, 143, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_27 :
    m4hi_02_odBoxOk 2
      ⟨143, 144, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_28 :
    m4hi_02_odBoxOk 2
      ⟨144, 145, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_29 :
    m4hi_02_odBoxOk 2
      ⟨145, 146, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_30 :
    m4hi_02_odBoxOk 2
      ⟨146, 147, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_31 :
    m4hi_02_odBoxOk 2
      ⟨147, 148, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_32 :
    m4hi_02_odBoxOk 2
      ⟨74, 75, 16, 36, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_33 :
    m4hi_02_odBoxOk 2
      ⟨75, 76, 16, 36, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_34 :
    m4hi_02_odBoxOk 2
      ⟨76, 77, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_35 :
    m4hi_02_odBoxOk 2
      ⟨77, 78, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_36 :
    m4hi_02_odBoxOk 2
      ⟨78, 79, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_37 :
    m4hi_02_odBoxOk 2
      ⟨79, 80, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_38 :
    m4hi_02_odBoxOk 2
      ⟨80, 81, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_39 :
    m4hi_02_odBoxOk 2
      ⟨81, 83, 16, 35, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_40 :
    m4hi_02_odBoxOk 2
      ⟨83, 85, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_41 :
    m4hi_02_odBoxOk 2
      ⟨85, 87, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_42 :
    m4hi_02_odBoxOk 2
      ⟨87, 89, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_43 :
    m4hi_02_odBoxOk 2
      ⟨89, 91, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_44 :
    m4hi_02_odBoxOk 2
      ⟨91, 93, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_45 :
    m4hi_02_odBoxOk 2
      ⟨93, 95, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_46 :
    m4hi_02_odBoxOk 2
      ⟨95, 97, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_47 :
    m4hi_02_odBoxOk 2
      ⟨97, 101, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_48 :
    m4hi_02_odBoxOk 2
      ⟨101, 105, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_49 :
    m4hi_02_odBoxOk 2
      ⟨105, 109, 16, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_50 :
    m4hi_02_odBoxOk 2
      ⟨109, 113, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_51 :
    m4hi_02_odBoxOk 2
      ⟨113, 117, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_52 :
    m4hi_02_odBoxOk 2
      ⟨117, 121, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_53 :
    m4hi_02_odBoxOk 2
      ⟨121, 125, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_54 :
    m4hi_02_odBoxOk 2
      ⟨125, 129, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_55 :
    m4hi_02_odBoxOk 2
      ⟨129, 133, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_56 :
    m4hi_02_odBoxOk 2
      ⟨133, 141, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_57 :
    m4hi_02_odBoxOk 2
      ⟨141, 149, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_58 :
    m4hi_02_odBoxOk 2
      ⟨149, 157, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_59 :
    m4hi_02_odBoxOk 2
      ⟨157, 165, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_60 :
    m4hi_02_odBoxOk 2
      ⟨165, 173, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_61 :
    m4hi_02_odBoxOk 2
      ⟨173, 181, 16, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_62 :
    m4hi_02_odBoxOk 2
      ⟨181, 189, 16, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_63 :
    m4hi_02_odBoxOk 2
      ⟨189, 197, 16, 29, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_64 :
    m4hi_02_odBoxOk 2
      ⟨197, 213, 16, 28, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_65 :
    m4hi_02_odBoxOk 2
      ⟨213, 229, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_66 :
    m4hi_02_odBoxOk 2
      ⟨229, 245, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_67 :
    m4hi_02_odBoxOk 2
      ⟨245, 261, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_68 :
    m4hi_02_odBoxOk 2
      ⟨261, 277, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_69 :
    m4hi_02_odBoxOk 2
      ⟨277, 293, 16, 23, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_70 :
    m4hi_02_odBoxOk 2
      ⟨293, 309, 16, 22, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_71 :
    m4hi_02_odBoxOk 2
      ⟨309, 325, 16, 21, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_72 :
    m4hi_02_odBoxOk 2
      ⟨325, 341, 16, 20, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_73 :
    m4hi_02_odBoxOk 2
      ⟨341, 373, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_74 :
    m4hi_02_odBoxOk 2
      ⟨373, 405, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_75 :
    m4hi_02_odBoxOk 2
      ⟨405, 437, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_76 :
    m4hi_02_odBoxOk 2
      ⟨437, 469, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_77 :
    m4hi_02_odBoxOk 2
      ⟨469, 501, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_78 :
    m4hi_02_odBoxOk 2
      ⟨501, 533, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_79 :
    m4hi_02_odBoxOk 2
      ⟨533, 565, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_80 :
    m4hi_02_odBoxOk 2
      ⟨565, 597, 16, 5, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_81 :
    m4hi_02_odBoxOk 2
      ⟨597, 640, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m4hi_02_od2_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_02_pPos m4hi_02_pNeg m4hi_02_pPosCol m4hi_02_pNegCol
      1013 1014 2510 2525 2000 2
      40 1
      165 16 rest = true) :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_02_pPos m4hi_02_pNeg m4hi_02_pPosCol m4hi_02_pNegCol
      1013 1014 2510 2525 2000 2
      40 1
      3 1 (m4hi_02_od2_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_59 <|
  hr
private theorem m4hi_02_od2_ok_last :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_02_pPos m4hi_02_pNeg m4hi_02_pPosCol m4hi_02_pNegCol
      1013 1014 2510 2525 2000 2
      40 1
      165 16 m4hi_02_od2_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m4hi_02_od2_81 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m4hi_02_od2_ok :
    checkOddSpinBoxesFast s25_scale 9 s25_sqrt2I
      m4hi_02_pPos m4hi_02_pNeg m4hi_02_pPosCol m4hi_02_pNegCol
      1013 1014 2510 2525 2000 2
      40 1
      3 1 m4hi_02_od2_boxes = true :=
  m4hi_02_od2_ok_s0 <|
  m4hi_02_od2_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
