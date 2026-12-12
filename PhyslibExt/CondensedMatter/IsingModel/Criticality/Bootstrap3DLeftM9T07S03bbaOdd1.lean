/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S03bbaCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.39775,1.397875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t07s_03bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_03bba_od1_0 :
    m9t07s_03bba_odBoxOk 1
      ⟨32, 33, 16, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_1 :
    m9t07s_03bba_odBoxOk 1
      ⟨33, 34, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_2 :
    m9t07s_03bba_odBoxOk 1
      ⟨34, 35, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_3 :
    m9t07s_03bba_odBoxOk 1
      ⟨35, 37, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_4 :
    m9t07s_03bba_odBoxOk 1
      ⟨37, 39, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_5 :
    m9t07s_03bba_odBoxOk 1
      ⟨39, 41, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_6 :
    m9t07s_03bba_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_7 :
    m9t07s_03bba_odBoxOk 1
      ⟨42, 43, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_8 :
    m9t07s_03bba_odBoxOk 1
      ⟨43, 44, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_9 :
    m9t07s_03bba_odBoxOk 1
      ⟨22, 23, 8, 46, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_10 :
    m9t07s_03bba_odBoxOk 1
      ⟨23, 24, 8, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_11 :
    m9t07s_03bba_odBoxOk 1
      ⟨24, 25, 8, 45, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_12 :
    m9t07s_03bba_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_13 :
    m9t07s_03bba_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_14 :
    m9t07s_03bba_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_15 :
    m9t07s_03bba_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_16 :
    m9t07s_03bba_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_17 :
    m9t07s_03bba_odBoxOk 1
      ⟨30, 31, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_18 :
    m9t07s_03bba_odBoxOk 1
      ⟨31, 32, 8, 45, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_19 :
    m9t07s_03bba_odBoxOk 1
      ⟨32, 33, 8, 44, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_20 :
    m9t07s_03bba_odBoxOk 1
      ⟨33, 35, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_21 :
    m9t07s_03bba_odBoxOk 1
      ⟨35, 37, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_22 :
    m9t07s_03bba_odBoxOk 1
      ⟨37, 39, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_23 :
    m9t07s_03bba_odBoxOk 1
      ⟨39, 41, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_24 :
    m9t07s_03bba_odBoxOk 1
      ⟨41, 43, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_25 :
    m9t07s_03bba_odBoxOk 1
      ⟨43, 45, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_26 :
    m9t07s_03bba_odBoxOk 1
      ⟨45, 47, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_27 :
    m9t07s_03bba_odBoxOk 1
      ⟨47, 49, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_28 :
    m9t07s_03bba_odBoxOk 1
      ⟨49, 51, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_29 :
    m9t07s_03bba_odBoxOk 1
      ⟨51, 53, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_30 :
    m9t07s_03bba_odBoxOk 1
      ⟨53, 55, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_31 :
    m9t07s_03bba_odBoxOk 1
      ⟨55, 57, 8, 42, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_32 :
    m9t07s_03bba_odBoxOk 1
      ⟨57, 59, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_33 :
    m9t07s_03bba_odBoxOk 1
      ⟨59, 61, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_34 :
    m9t07s_03bba_odBoxOk 1
      ⟨61, 63, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_35 :
    m9t07s_03bba_odBoxOk 1
      ⟨63, 65, 8, 41, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_36 :
    m9t07s_03bba_odBoxOk 1
      ⟨65, 67, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_37 :
    m9t07s_03bba_odBoxOk 1
      ⟨67, 69, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_38 :
    m9t07s_03bba_odBoxOk 1
      ⟨69, 71, 8, 40, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_39 :
    m9t07s_03bba_odBoxOk 1
      ⟨71, 73, 8, 40, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_40 :
    m9t07s_03bba_odBoxOk 1
      ⟨73, 75, 8, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_41 :
    m9t07s_03bba_odBoxOk 1
      ⟨75, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_42 :
    m9t07s_03bba_odBoxOk 1
      ⟨77, 79, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_43 :
    m9t07s_03bba_odBoxOk 1
      ⟨79, 80, 8, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_44 :
    m9t07s_03bba_odBoxOk 1
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_45 :
    m9t07s_03bba_odBoxOk 1
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_46 :
    m9t07s_03bba_odBoxOk 1
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_47 :
    m9t07s_03bba_odBoxOk 1
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_48 :
    m9t07s_03bba_odBoxOk 1
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_49 :
    m9t07s_03bba_odBoxOk 1
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_50 :
    m9t07s_03bba_odBoxOk 1
      ⟨86, 87, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_51 :
    m9t07s_03bba_odBoxOk 1
      ⟨87, 88, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_52 :
    m9t07s_03bba_odBoxOk 1
      ⟨88, 89, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_53 :
    m9t07s_03bba_odBoxOk 1
      ⟨89, 90, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_54 :
    m9t07s_03bba_odBoxOk 1
      ⟨90, 91, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_55 :
    m9t07s_03bba_odBoxOk 1
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_56 :
    m9t07s_03bba_odBoxOk 1
      ⟨92, 93, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_57 :
    m9t07s_03bba_odBoxOk 1
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_58 :
    m9t07s_03bba_odBoxOk 1
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_59 :
    m9t07s_03bba_odBoxOk 1
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_60 :
    m9t07s_03bba_odBoxOk 1
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_61 :
    m9t07s_03bba_odBoxOk 1
      ⟨97, 98, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_62 :
    m9t07s_03bba_odBoxOk 1
      ⟨98, 99, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_63 :
    m9t07s_03bba_odBoxOk 1
      ⟨99, 101, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_64 :
    m9t07s_03bba_odBoxOk 1
      ⟨101, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_65 :
    m9t07s_03bba_odBoxOk 1
      ⟨103, 105, 8, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_66 :
    m9t07s_03bba_odBoxOk 1
      ⟨105, 107, 8, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_67 :
    m9t07s_03bba_odBoxOk 1
      ⟨107, 109, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_68 :
    m9t07s_03bba_odBoxOk 1
      ⟨109, 111, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_69 :
    m9t07s_03bba_odBoxOk 1
      ⟨111, 113, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_70 :
    m9t07s_03bba_odBoxOk 1
      ⟨113, 115, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_71 :
    m9t07s_03bba_odBoxOk 1
      ⟨115, 117, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_72 :
    m9t07s_03bba_odBoxOk 1
      ⟨117, 119, 8, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_73 :
    m9t07s_03bba_odBoxOk 1
      ⟨119, 123, 8, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_74 :
    m9t07s_03bba_odBoxOk 1
      ⟨123, 127, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_75 :
    m9t07s_03bba_odBoxOk 1
      ⟨127, 131, 8, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_76 :
    m9t07s_03bba_odBoxOk 1
      ⟨131, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_77 :
    m9t07s_03bba_odBoxOk 1
      ⟨135, 139, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_78 :
    m9t07s_03bba_odBoxOk 1
      ⟨139, 143, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_79 :
    m9t07s_03bba_odBoxOk 1
      ⟨143, 147, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_80 :
    m9t07s_03bba_odBoxOk 1
      ⟨147, 151, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_81 :
    m9t07s_03bba_odBoxOk 1
      ⟨151, 155, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_82 :
    m9t07s_03bba_odBoxOk 1
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_83 :
    m9t07s_03bba_odBoxOk 1
      ⟨159, 163, 8, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_84 :
    m9t07s_03bba_odBoxOk 1
      ⟨163, 171, 8, 28, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_85 :
    m9t07s_03bba_odBoxOk 1
      ⟨171, 179, 8, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_86 :
    m9t07s_03bba_odBoxOk 1
      ⟨179, 187, 8, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_87 :
    m9t07s_03bba_odBoxOk 1
      ⟨187, 195, 8, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_88 :
    m9t07s_03bba_odBoxOk 1
      ⟨195, 203, 8, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_89 :
    m9t07s_03bba_odBoxOk 1
      ⟨203, 211, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_90 :
    m9t07s_03bba_odBoxOk 1
      ⟨211, 219, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_91 :
    m9t07s_03bba_odBoxOk 1
      ⟨219, 227, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_92 :
    m9t07s_03bba_odBoxOk 1
      ⟨227, 235, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_93 :
    m9t07s_03bba_odBoxOk 1
      ⟨235, 243, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_94 :
    m9t07s_03bba_odBoxOk 1
      ⟨243, 251, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_95 :
    m9t07s_03bba_odBoxOk 1
      ⟨251, 267, 8, 17, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_96 :
    m9t07s_03bba_odBoxOk 1
      ⟨267, 283, 8, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_97 :
    m9t07s_03bba_odBoxOk 1
      ⟨283, 299, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_98 :
    m9t07s_03bba_odBoxOk 1
      ⟨299, 315, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_99 :
    m9t07s_03bba_odBoxOk 1
      ⟨315, 331, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_100 :
    m9t07s_03bba_odBoxOk 1
      ⟨331, 347, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_101 :
    m9t07s_03bba_odBoxOk 1
      ⟨347, 363, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_102 :
    m9t07s_03bba_odBoxOk 1
      ⟨363, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_03bba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 1
      48 1
      96 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 1
      48 1
      2 1 (m9t07s_03bba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_59 <|
  hr
private theorem m9t07s_03bba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 1
      48 1
      96 8 m9t07s_03bba_od1_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_03bba_od1_102 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_03bba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_03bba_pPos m9t07s_03bba_pNeg m9t07s_03bba_pPosCol m9t07s_03bba_pNegCol
      4135 4136 11182 11183 8000 1
      48 1
      2 1 m9t07s_03bba_od1_boxes = true :=
  m9t07s_03bba_od1_ok_s0 <|
  m9t07s_03bba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
