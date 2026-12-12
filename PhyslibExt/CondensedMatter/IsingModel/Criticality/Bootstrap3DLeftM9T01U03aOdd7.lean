/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T01U03aCore

/-!
# Mixed Odd Chunk 7 for `[0.516,0.5165]x[1.3855,1.386]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t01u_03a` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t01u_03a_od7_0 :
    m9t01u_03a_odBoxOk 7
      ⟨64, 65, 8, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_1 :
    m9t01u_03a_odBoxOk 7
      ⟨65, 66, 8, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_2 :
    m9t01u_03a_odBoxOk 7
      ⟨132, 133, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_3 :
    m9t01u_03a_odBoxOk 7
      ⟨133, 134, 16, 40, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_4 :
    m9t01u_03a_odBoxOk 7
      ⟨134, 135, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_5 :
    m9t01u_03a_odBoxOk 7
      ⟨135, 136, 16, 40, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_6 :
    m9t01u_03a_odBoxOk 7
      ⟨136, 137, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_7 :
    m9t01u_03a_odBoxOk 7
      ⟨137, 138, 16, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_8 :
    m9t01u_03a_odBoxOk 7
      ⟨276, 277, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_9 :
    m9t01u_03a_odBoxOk 7
      ⟨277, 278, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_10 :
    m9t01u_03a_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_11 :
    m9t01u_03a_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_12 :
    m9t01u_03a_odBoxOk 7
      ⟨280, 281, 32, 40, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_13 :
    m9t01u_03a_odBoxOk 7
      ⟨562, 563, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_14 :
    m9t01u_03a_odBoxOk 7
      ⟨563, 564, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_15 :
    m9t01u_03a_odBoxOk 7
      ⟨564, 565, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_16 :
    m9t01u_03a_odBoxOk 7
      ⟨565, 566, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_17 :
    m9t01u_03a_odBoxOk 7
      ⟨566, 567, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_18 :
    m9t01u_03a_odBoxOk 7
      ⟨567, 568, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_19 :
    m9t01u_03a_odBoxOk 7
      ⟨568, 569, 64, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_20 :
    m9t01u_03a_odBoxOk 7
      ⟨569, 570, 64, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_21 :
    m9t01u_03a_odBoxOk 7
      ⟨285, 286, 32, 40, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_22 :
    m9t01u_03a_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_23 :
    m9t01u_03a_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_24 :
    m9t01u_03a_odBoxOk 7
      ⟨288, 289, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_25 :
    m9t01u_03a_odBoxOk 7
      ⟨289, 290, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_26 :
    m9t01u_03a_odBoxOk 7
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_27 :
    m9t01u_03a_odBoxOk 7
      ⟨146, 147, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_28 :
    m9t01u_03a_odBoxOk 7
      ⟨147, 148, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_29 :
    m9t01u_03a_odBoxOk 7
      ⟨148, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_30 :
    m9t01u_03a_odBoxOk 7
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_31 :
    m9t01u_03a_odBoxOk 7
      ⟨75, 76, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_32 :
    m9t01u_03a_odBoxOk 7
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_33 :
    m9t01u_03a_odBoxOk 7
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_34 :
    m9t01u_03a_odBoxOk 7
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_35 :
    m9t01u_03a_odBoxOk 7
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_36 :
    m9t01u_03a_odBoxOk 7
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_37 :
    m9t01u_03a_odBoxOk 7
      ⟨81, 82, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_38 :
    m9t01u_03a_odBoxOk 7
      ⟨82, 83, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_39 :
    m9t01u_03a_odBoxOk 7
      ⟨83, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_40 :
    m9t01u_03a_odBoxOk 7
      ⟨85, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_41 :
    m9t01u_03a_odBoxOk 7
      ⟨87, 89, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_42 :
    m9t01u_03a_odBoxOk 7
      ⟨89, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_43 :
    m9t01u_03a_odBoxOk 7
      ⟨91, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_44 :
    m9t01u_03a_odBoxOk 7
      ⟨93, 95, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_45 :
    m9t01u_03a_odBoxOk 7
      ⟨95, 97, 8, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_46 :
    m9t01u_03a_odBoxOk 7
      ⟨97, 99, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_47 :
    m9t01u_03a_odBoxOk 7
      ⟨99, 101, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_48 :
    m9t01u_03a_odBoxOk 7
      ⟨101, 103, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_49 :
    m9t01u_03a_odBoxOk 7
      ⟨103, 105, 8, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_50 :
    m9t01u_03a_odBoxOk 7
      ⟨105, 107, 8, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_51 :
    m9t01u_03a_odBoxOk 7
      ⟨107, 111, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_52 :
    m9t01u_03a_odBoxOk 7
      ⟨111, 115, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_53 :
    m9t01u_03a_odBoxOk 7
      ⟨115, 119, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_54 :
    m9t01u_03a_odBoxOk 7
      ⟨119, 123, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_55 :
    m9t01u_03a_odBoxOk 7
      ⟨123, 127, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_56 :
    m9t01u_03a_odBoxOk 7
      ⟨127, 131, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_57 :
    m9t01u_03a_odBoxOk 7
      ⟨131, 135, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_58 :
    m9t01u_03a_odBoxOk 7
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_59 :
    m9t01u_03a_odBoxOk 7
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_60 :
    m9t01u_03a_odBoxOk 7
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_61 :
    m9t01u_03a_odBoxOk 7
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_62 :
    m9t01u_03a_odBoxOk 7
      ⟨151, 155, 8, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_63 :
    m9t01u_03a_odBoxOk 7
      ⟨155, 159, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_64 :
    m9t01u_03a_odBoxOk 7
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_65 :
    m9t01u_03a_odBoxOk 7
      ⟨163, 167, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_66 :
    m9t01u_03a_odBoxOk 7
      ⟨167, 171, 8, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_67 :
    m9t01u_03a_odBoxOk 7
      ⟨171, 175, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_68 :
    m9t01u_03a_odBoxOk 7
      ⟨175, 183, 8, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_69 :
    m9t01u_03a_odBoxOk 7
      ⟨183, 191, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_70 :
    m9t01u_03a_odBoxOk 7
      ⟨191, 199, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_71 :
    m9t01u_03a_odBoxOk 7
      ⟨199, 207, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_72 :
    m9t01u_03a_odBoxOk 7
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_73 :
    m9t01u_03a_odBoxOk 7
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_74 :
    m9t01u_03a_odBoxOk 7
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_75 :
    m9t01u_03a_odBoxOk 7
      ⟨231, 239, 8, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_76 :
    m9t01u_03a_odBoxOk 7
      ⟨239, 247, 8, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_77 :
    m9t01u_03a_odBoxOk 7
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_78 :
    m9t01u_03a_odBoxOk 7
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_79 :
    m9t01u_03a_odBoxOk 7
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_80 :
    m9t01u_03a_odBoxOk 7
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_81 :
    m9t01u_03a_odBoxOk 7
      ⟨279, 295, 8, 14, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_82 :
    m9t01u_03a_odBoxOk 7
      ⟨295, 311, 8, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_83 :
    m9t01u_03a_odBoxOk 7
      ⟨311, 327, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_84 :
    m9t01u_03a_odBoxOk 7
      ⟨327, 343, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_85 :
    m9t01u_03a_odBoxOk 7
      ⟨343, 359, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_86 :
    m9t01u_03a_odBoxOk 7
      ⟨718, 743, 16, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_87 :
    m9t01u_03a_odBoxOk 7
      ⟨743, 768, 16, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t01u_03a_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 7
      48 1
      143 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 7
      48 1
      8 1 (m9t01u_03a_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_59 <|
  hr
private theorem m9t01u_03a_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 7
      48 1
      143 8 m9t01u_03a_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t01u_03a_od7_87 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t01u_03a_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t01u_03a_pPos m9t01u_03a_pNeg m9t01u_03a_pPosCol m9t01u_03a_pNegCol
      1032 1033 2771 2772 2000 7
      48 1
      8 1 m9t01u_03a_od7_boxes = true :=
  m9t01u_03a_od7_ok_s0 <|
  m9t01u_03a_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
