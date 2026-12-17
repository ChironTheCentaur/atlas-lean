/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07Q03bbbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.39825,1.398375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t07q_03bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07q_03bbbba_od1_0 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_1 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨33, 34, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_2 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨34, 35, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_3 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨35, 36, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_4 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨36, 37, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_5 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨37, 38, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_6 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨19, 20, 8, 46, 11, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_7 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨40, 41, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_8 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨41, 42, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_9 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨42, 43, 16, 46, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_10 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨43, 44, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_11 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨44, 45, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_12 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨45, 46, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_13 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨46, 47, 16, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_14 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨47, 49, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_15 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨49, 51, 16, 45, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_16 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨51, 53, 16, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_17 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨53, 55, 16, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_18 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨55, 57, 16, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_19 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨57, 59, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_20 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨59, 61, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_21 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨61, 63, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_22 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨63, 65, 16, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_23 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨65, 67, 16, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_24 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨67, 69, 16, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_25 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨69, 73, 16, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_26 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨73, 77, 16, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_27 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨77, 81, 16, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_28 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨81, 85, 16, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_29 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨85, 89, 16, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_30 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨89, 93, 16, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_31 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨93, 97, 16, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_32 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨97, 101, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_33 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨101, 105, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_34 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨105, 109, 16, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_35 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨109, 113, 16, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_36 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨113, 117, 16, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_37 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨117, 121, 16, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_38 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨121, 125, 16, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_39 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨125, 129, 16, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_40 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨129, 133, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_41 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨133, 137, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_42 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨137, 141, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_43 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨141, 145, 16, 40, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_44 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨145, 149, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_45 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨149, 153, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_46 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨153, 157, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_47 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨157, 161, 16, 39, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_48 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨161, 165, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_49 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨165, 169, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_50 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨169, 173, 16, 38, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_51 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨173, 177, 16, 38, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_52 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨177, 181, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_53 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨181, 185, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_54 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨185, 189, 16, 37, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_55 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨189, 193, 16, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_56 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨193, 197, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_57 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨197, 201, 16, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_58 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨201, 205, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_59 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨205, 209, 16, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_60 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨209, 213, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_61 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨213, 217, 16, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_62 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨217, 221, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_63 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨221, 225, 16, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_64 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨225, 229, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_65 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨229, 233, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_66 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨233, 237, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_67 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨237, 245, 16, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_68 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨245, 253, 16, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_69 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨253, 261, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_70 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨261, 269, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_71 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨269, 277, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_72 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨277, 285, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_73 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨285, 293, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_74 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_75 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_76 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_77 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_78 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨325, 333, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_79 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨333, 341, 16, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_80 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨341, 357, 16, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_81 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨357, 373, 16, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_82 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨373, 389, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_83 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨389, 405, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_84 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨405, 421, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_85 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_86 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_87 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_88 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_89 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_90 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_91 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_92 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_93 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨549, 565, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_94 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨565, 581, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_95 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨581, 613, 16, 12, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_96 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨613, 645, 16, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_97 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨645, 677, 16, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_98 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨677, 709, 16, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_99 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨1418, 1477, 32, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_100 :
    m9t07q_03bbbba_odBoxOk 1
      ⟨1477, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07q_03bbbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 1
      48 1
      209 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 1
      48 1
      2 1 (m9t07q_03bbbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_59 <|
  hr
private theorem m9t07q_03bbbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 1
      48 1
      209 16 m9t07q_03bbbba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07q_03bbbba_od1_100 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07q_03bbbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07q_03bbbba_pPos m9t07q_03bbbba_pNeg m9t07q_03bbbba_pPosCol m9t07q_03bbbba_pNegCol
      4135 4136 11186 11187 8000 1
      48 1
      2 1 m9t07q_03bbbba_od1_boxes = true :=
  m9t07q_03bbbba_od1_ok_s0 <|
  m9t07q_03bbbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
