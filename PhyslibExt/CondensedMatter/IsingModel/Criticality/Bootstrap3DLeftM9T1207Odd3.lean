/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T1207Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.517]x[1.4075,1.408]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t12_07` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t12_07_od3_0 :
    m9t12_07_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_1 :
    m9t12_07_odBoxOk 3
      ⟨129, 131, 32, 44, 14, 4, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_2 :
    m9t12_07_odBoxOk 3
      ⟨131, 133, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_3 :
    m9t12_07_odBoxOk 3
      ⟨133, 135, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_4 :
    m9t12_07_odBoxOk 3
      ⟨135, 137, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_5 :
    m9t12_07_odBoxOk 3
      ⟨137, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_6 :
    m9t12_07_odBoxOk 3
      ⟨139, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_7 :
    m9t12_07_odBoxOk 3
      ⟨141, 142, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_8 :
    m9t12_07_odBoxOk 3
      ⟨142, 143, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_9 :
    m9t12_07_odBoxOk 3
      ⟨143, 144, 32, 44, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_10 :
    m9t12_07_odBoxOk 3
      ⟨288, 289, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_11 :
    m9t12_07_odBoxOk 3
      ⟨289, 290, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_12 :
    m9t12_07_odBoxOk 3
      ⟨290, 291, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_13 :
    m9t12_07_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_14 :
    m9t12_07_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_15 :
    m9t12_07_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_16 :
    m9t12_07_odBoxOk 3
      ⟨294, 295, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_17 :
    m9t12_07_odBoxOk 3
      ⟨295, 296, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_18 :
    m9t12_07_odBoxOk 3
      ⟨592, 593, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_19 :
    m9t12_07_odBoxOk 3
      ⟨593, 594, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_20 :
    m9t12_07_odBoxOk 3
      ⟨594, 595, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_21 :
    m9t12_07_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_22 :
    m9t12_07_odBoxOk 3
      ⟨596, 597, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_23 :
    m9t12_07_odBoxOk 3
      ⟨597, 598, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_24 :
    m9t12_07_odBoxOk 3
      ⟨598, 599, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_25 :
    m9t12_07_odBoxOk 3
      ⟨599, 600, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_26 :
    m9t12_07_odBoxOk 3
      ⟨600, 601, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_27 :
    m9t12_07_odBoxOk 3
      ⟨601, 602, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_28 :
    m9t12_07_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_29 :
    m9t12_07_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_30 :
    m9t12_07_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_31 :
    m9t12_07_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_32 :
    m9t12_07_odBoxOk 3
      ⟨305, 306, 64, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_33 :
    m9t12_07_odBoxOk 3
      ⟨153, 154, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_34 :
    m9t12_07_odBoxOk 3
      ⟨154, 155, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_35 :
    m9t12_07_odBoxOk 3
      ⟨155, 156, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_36 :
    m9t12_07_odBoxOk 3
      ⟨156, 157, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_37 :
    m9t12_07_odBoxOk 3
      ⟨157, 158, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_38 :
    m9t12_07_odBoxOk 3
      ⟨79, 80, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_39 :
    m9t12_07_odBoxOk 3
      ⟨80, 81, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_40 :
    m9t12_07_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_41 :
    m9t12_07_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_42 :
    m9t12_07_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_43 :
    m9t12_07_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_44 :
    m9t12_07_odBoxOk 3
      ⟨85, 87, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_45 :
    m9t12_07_odBoxOk 3
      ⟨87, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_46 :
    m9t12_07_odBoxOk 3
      ⟨89, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_47 :
    m9t12_07_odBoxOk 3
      ⟨91, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_48 :
    m9t12_07_odBoxOk 3
      ⟨93, 95, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_49 :
    m9t12_07_odBoxOk 3
      ⟨95, 97, 16, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_50 :
    m9t12_07_odBoxOk 3
      ⟨97, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_51 :
    m9t12_07_odBoxOk 3
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_52 :
    m9t12_07_odBoxOk 3
      ⟨101, 103, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_53 :
    m9t12_07_odBoxOk 3
      ⟨103, 105, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_54 :
    m9t12_07_odBoxOk 3
      ⟨105, 109, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_55 :
    m9t12_07_odBoxOk 3
      ⟨109, 113, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_56 :
    m9t12_07_odBoxOk 3
      ⟨113, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_57 :
    m9t12_07_odBoxOk 3
      ⟨117, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_58 :
    m9t12_07_odBoxOk 3
      ⟨121, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_59 :
    m9t12_07_odBoxOk 3
      ⟨125, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_60 :
    m9t12_07_odBoxOk 3
      ⟨129, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_61 :
    m9t12_07_odBoxOk 3
      ⟨133, 137, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_62 :
    m9t12_07_odBoxOk 3
      ⟨137, 141, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_63 :
    m9t12_07_odBoxOk 3
      ⟨141, 145, 16, 40, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_64 :
    m9t12_07_odBoxOk 3
      ⟨145, 149, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_65 :
    m9t12_07_odBoxOk 3
      ⟨149, 153, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_66 :
    m9t12_07_odBoxOk 3
      ⟨153, 157, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_67 :
    m9t12_07_odBoxOk 3
      ⟨157, 165, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_68 :
    m9t12_07_odBoxOk 3
      ⟨165, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_69 :
    m9t12_07_odBoxOk 3
      ⟨173, 181, 16, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_70 :
    m9t12_07_odBoxOk 3
      ⟨181, 189, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_71 :
    m9t12_07_odBoxOk 3
      ⟨189, 197, 16, 37, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_72 :
    m9t12_07_odBoxOk 3
      ⟨197, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_73 :
    m9t12_07_odBoxOk 3
      ⟨205, 213, 16, 36, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_74 :
    m9t12_07_odBoxOk 3
      ⟨213, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_75 :
    m9t12_07_odBoxOk 3
      ⟨221, 229, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_76 :
    m9t12_07_odBoxOk 3
      ⟨229, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_77 :
    m9t12_07_odBoxOk 3
      ⟨237, 245, 16, 34, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_78 :
    m9t12_07_odBoxOk 3
      ⟨245, 261, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_79 :
    m9t12_07_odBoxOk 3
      ⟨261, 277, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_80 :
    m9t12_07_odBoxOk 3
      ⟨277, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_81 :
    m9t12_07_odBoxOk 3
      ⟨293, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_82 :
    m9t12_07_odBoxOk 3
      ⟨309, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_83 :
    m9t12_07_odBoxOk 3
      ⟨325, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_84 :
    m9t12_07_odBoxOk 3
      ⟨341, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_85 :
    m9t12_07_odBoxOk 3
      ⟨357, 373, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_86 :
    m9t12_07_odBoxOk 3
      ⟨373, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_87 :
    m9t12_07_odBoxOk 3
      ⟨389, 405, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_88 :
    m9t12_07_odBoxOk 3
      ⟨405, 437, 16, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_89 :
    m9t12_07_odBoxOk 3
      ⟨437, 469, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_90 :
    m9t12_07_odBoxOk 3
      ⟨469, 501, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_91 :
    m9t12_07_odBoxOk 3
      ⟨501, 533, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_92 :
    m9t12_07_odBoxOk 3
      ⟨533, 565, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_93 :
    m9t12_07_odBoxOk 3
      ⟨565, 597, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_94 :
    m9t12_07_odBoxOk 3
      ⟨597, 629, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_95 :
    m9t12_07_odBoxOk 3
      ⟨629, 661, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_96 :
    m9t12_07_odBoxOk 3
      ⟨661, 693, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_97 :
    m9t12_07_odBoxOk 3
      ⟨693, 757, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_98 :
    m9t12_07_odBoxOk 3
      ⟨757, 768, 16, 1, 1, 0, false⟩ = true := by
  decide +kernel
private theorem m9t12_07_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 3
      48 1
      129 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 3
      48 1
      4 1 (m9t12_07_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_59 <|
  hr
private theorem m9t12_07_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 3
      48 1
      129 16 m9t12_07_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t12_07_od3_98 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t12_07_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t12_07_pPos m9t12_07_pNeg m9t12_07_pPosCol m9t12_07_pNegCol
      1032 1034 2815 2816 2000 3
      48 1
      4 1 m9t12_07_od3_boxes = true :=
  m9t12_07_od3_ok_s0 <|
  m9t12_07_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
