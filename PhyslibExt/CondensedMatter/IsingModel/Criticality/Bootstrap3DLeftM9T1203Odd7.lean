/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1203Core

/-!
# Mixed Odd Chunk 7 for `[0.515,0.516]x[1.4075,1.408]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [7..7]` for `m9t12_03` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_03_od7_0 :
    m9t12_03_odBoxOk 7
      ⟨128, 129, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_1 :
    m9t12_03_odBoxOk 7
      ⟨129, 130, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_2 :
    m9t12_03_odBoxOk 7
      ⟨130, 131, 16, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_3 :
    m9t12_03_odBoxOk 7
      ⟨131, 132, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_4 :
    m9t12_03_odBoxOk 7
      ⟨132, 133, 16, 40, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_5 :
    m9t12_03_odBoxOk 7
      ⟨133, 134, 16, 40, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_6 :
    m9t12_03_odBoxOk 7
      ⟨134, 135, 16, 40, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_7 :
    m9t12_03_odBoxOk 7
      ⟨270, 271, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_8 :
    m9t12_03_odBoxOk 7
      ⟨271, 272, 32, 40, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_9 :
    m9t12_03_odBoxOk 7
      ⟨272, 273, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_10 :
    m9t12_03_odBoxOk 7
      ⟨273, 274, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_11 :
    m9t12_03_odBoxOk 7
      ⟨274, 275, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_12 :
    m9t12_03_odBoxOk 7
      ⟨275, 276, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_13 :
    m9t12_03_odBoxOk 7
      ⟨276, 277, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_14 :
    m9t12_03_odBoxOk 7
      ⟨277, 278, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_15 :
    m9t12_03_odBoxOk 7
      ⟨278, 279, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_16 :
    m9t12_03_odBoxOk 7
      ⟨279, 280, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_17 :
    m9t12_03_odBoxOk 7
      ⟨280, 281, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_18 :
    m9t12_03_odBoxOk 7
      ⟨281, 282, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_19 :
    m9t12_03_odBoxOk 7
      ⟨282, 283, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_20 :
    m9t12_03_odBoxOk 7
      ⟨283, 284, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_21 :
    m9t12_03_odBoxOk 7
      ⟨284, 285, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_22 :
    m9t12_03_odBoxOk 7
      ⟨285, 286, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_23 :
    m9t12_03_odBoxOk 7
      ⟨286, 287, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_24 :
    m9t12_03_odBoxOk 7
      ⟨287, 288, 32, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_25 :
    m9t12_03_odBoxOk 7
      ⟨288, 289, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_26 :
    m9t12_03_odBoxOk 7
      ⟨289, 290, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_27 :
    m9t12_03_odBoxOk 7
      ⟨290, 291, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_28 :
    m9t12_03_odBoxOk 7
      ⟨291, 292, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_29 :
    m9t12_03_odBoxOk 7
      ⟨292, 293, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_30 :
    m9t12_03_odBoxOk 7
      ⟨293, 294, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_31 :
    m9t12_03_odBoxOk 7
      ⟨147, 148, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_32 :
    m9t12_03_odBoxOk 7
      ⟨148, 149, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_33 :
    m9t12_03_odBoxOk 7
      ⟨149, 150, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_34 :
    m9t12_03_odBoxOk 7
      ⟨150, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_35 :
    m9t12_03_odBoxOk 7
      ⟨151, 152, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_36 :
    m9t12_03_odBoxOk 7
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_37 :
    m9t12_03_odBoxOk 7
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_38 :
    m9t12_03_odBoxOk 7
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_39 :
    m9t12_03_odBoxOk 7
      ⟨155, 156, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_40 :
    m9t12_03_odBoxOk 7
      ⟨78, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_41 :
    m9t12_03_odBoxOk 7
      ⟨79, 80, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_42 :
    m9t12_03_odBoxOk 7
      ⟨80, 81, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_43 :
    m9t12_03_odBoxOk 7
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_44 :
    m9t12_03_odBoxOk 7
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_45 :
    m9t12_03_odBoxOk 7
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_46 :
    m9t12_03_odBoxOk 7
      ⟨84, 85, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_47 :
    m9t12_03_odBoxOk 7
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_48 :
    m9t12_03_odBoxOk 7
      ⟨43, 44, 4, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_49 :
    m9t12_03_odBoxOk 7
      ⟨44, 45, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_50 :
    m9t12_03_odBoxOk 7
      ⟨45, 46, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_51 :
    m9t12_03_odBoxOk 7
      ⟨46, 47, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_52 :
    m9t12_03_odBoxOk 7
      ⟨47, 48, 4, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_53 :
    m9t12_03_odBoxOk 7
      ⟨48, 49, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_54 :
    m9t12_03_odBoxOk 7
      ⟨49, 50, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_55 :
    m9t12_03_odBoxOk 7
      ⟨50, 51, 4, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_56 :
    m9t12_03_odBoxOk 7
      ⟨51, 53, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_57 :
    m9t12_03_odBoxOk 7
      ⟨53, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_58 :
    m9t12_03_odBoxOk 7
      ⟨55, 57, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_59 :
    m9t12_03_odBoxOk 7
      ⟨57, 59, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_60 :
    m9t12_03_odBoxOk 7
      ⟨59, 61, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_61 :
    m9t12_03_odBoxOk 7
      ⟨61, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_62 :
    m9t12_03_odBoxOk 7
      ⟨63, 65, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_63 :
    m9t12_03_odBoxOk 7
      ⟨65, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_64 :
    m9t12_03_odBoxOk 7
      ⟨67, 69, 4, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_65 :
    m9t12_03_odBoxOk 7
      ⟨69, 73, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_66 :
    m9t12_03_odBoxOk 7
      ⟨73, 77, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_67 :
    m9t12_03_odBoxOk 7
      ⟨77, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_68 :
    m9t12_03_odBoxOk 7
      ⟨81, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_69 :
    m9t12_03_odBoxOk 7
      ⟨85, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_70 :
    m9t12_03_odBoxOk 7
      ⟨89, 93, 4, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_71 :
    m9t12_03_odBoxOk 7
      ⟨93, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_72 :
    m9t12_03_odBoxOk 7
      ⟨97, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_73 :
    m9t12_03_odBoxOk 7
      ⟨101, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_74 :
    m9t12_03_odBoxOk 7
      ⟨105, 113, 4, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_75 :
    m9t12_03_odBoxOk 7
      ⟨113, 121, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_76 :
    m9t12_03_odBoxOk 7
      ⟨121, 129, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_77 :
    m9t12_03_odBoxOk 7
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_78 :
    m9t12_03_odBoxOk 7
      ⟨137, 145, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_79 :
    m9t12_03_odBoxOk 7
      ⟨145, 153, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_80 :
    m9t12_03_odBoxOk 7
      ⟨153, 161, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_81 :
    m9t12_03_odBoxOk 7
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_82 :
    m9t12_03_odBoxOk 7
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_83 :
    m9t12_03_odBoxOk 7
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_03_od7_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_03_pPos m9t12_03_pNeg m9t12_03_pPosCol m9t12_03_pNegCol
      1030 1032 2815 2816 2000 7
      48 1
      59 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_03_pPos m9t12_03_pNeg m9t12_03_pPosCol m9t12_03_pNegCol
      1030 1032 2815 2816 2000 7
      48 1
      8 1 (m9t12_03_od7_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_59 <|
  hr
private theorem m9t12_03_od7_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_03_pPos m9t12_03_pNeg m9t12_03_pPosCol m9t12_03_pNegCol
      1030 1032 2815 2816 2000 7
      48 1
      59 4 m9t12_03_od7_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_03_od7_83 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_03_od7_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_03_pPos m9t12_03_pNeg m9t12_03_pPosCol m9t12_03_pNegCol
      1030 1032 2815 2816 2000 7
      48 1
      8 1 m9t12_03_od7_boxes = true :=
  m9t12_03_od7_ok_s0 <|
  m9t12_03_od7_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
