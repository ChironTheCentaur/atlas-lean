/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00abCore

/-!
# Mixed Odd Chunk 6 for `[0.51275,0.5135]x[1.365,1.366875]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m7bbhab_00ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00ab_od6_0 :
    m7bbhab_00ab_odBoxOk 6
      ⟨56, 57, 8, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_1 :
    m7bbhab_00ab_odBoxOk 6
      ⟨57, 58, 8, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_2 :
    m7bbhab_00ab_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_3 :
    m7bbhab_00ab_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_4 :
    m7bbhab_00ab_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_5 :
    m7bbhab_00ab_odBoxOk 6
      ⟨119, 120, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_6 :
    m7bbhab_00ab_odBoxOk 6
      ⟨240, 241, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_7 :
    m7bbhab_00ab_odBoxOk 6
      ⟨241, 242, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_8 :
    m7bbhab_00ab_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_9 :
    m7bbhab_00ab_odBoxOk 6
      ⟨243, 244, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_10 :
    m7bbhab_00ab_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_11 :
    m7bbhab_00ab_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_12 :
    m7bbhab_00ab_odBoxOk 6
      ⟨246, 247, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_13 :
    m7bbhab_00ab_odBoxOk 6
      ⟨247, 248, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_14 :
    m7bbhab_00ab_odBoxOk 6
      ⟨248, 249, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_15 :
    m7bbhab_00ab_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_16 :
    m7bbhab_00ab_odBoxOk 6
      ⟨250, 251, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_17 :
    m7bbhab_00ab_odBoxOk 6
      ⟨251, 252, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_18 :
    m7bbhab_00ab_odBoxOk 6
      ⟨126, 127, 16, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_19 :
    m7bbhab_00ab_odBoxOk 6
      ⟨127, 128, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_20 :
    m7bbhab_00ab_odBoxOk 6
      ⟨128, 129, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_21 :
    m7bbhab_00ab_odBoxOk 6
      ⟨129, 130, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_22 :
    m7bbhab_00ab_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_23 :
    m7bbhab_00ab_odBoxOk 6
      ⟨131, 132, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_24 :
    m7bbhab_00ab_odBoxOk 6
      ⟨132, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_25 :
    m7bbhab_00ab_odBoxOk 6
      ⟨133, 135, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_26 :
    m7bbhab_00ab_odBoxOk 6
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_27 :
    m7bbhab_00ab_odBoxOk 6
      ⟨137, 139, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_28 :
    m7bbhab_00ab_odBoxOk 6
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_29 :
    m7bbhab_00ab_odBoxOk 6
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_30 :
    m7bbhab_00ab_odBoxOk 6
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_31 :
    m7bbhab_00ab_odBoxOk 6
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_32 :
    m7bbhab_00ab_odBoxOk 6
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_33 :
    m7bbhab_00ab_odBoxOk 6
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_34 :
    m7bbhab_00ab_odBoxOk 6
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_35 :
    m7bbhab_00ab_odBoxOk 6
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_36 :
    m7bbhab_00ab_odBoxOk 6
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_37 :
    m7bbhab_00ab_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_38 :
    m7bbhab_00ab_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_39 :
    m7bbhab_00ab_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_40 :
    m7bbhab_00ab_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_41 :
    m7bbhab_00ab_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_42 :
    m7bbhab_00ab_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_43 :
    m7bbhab_00ab_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_44 :
    m7bbhab_00ab_odBoxOk 6
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_45 :
    m7bbhab_00ab_odBoxOk 6
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_46 :
    m7bbhab_00ab_odBoxOk 6
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_47 :
    m7bbhab_00ab_odBoxOk 6
      ⟨177, 179, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_48 :
    m7bbhab_00ab_odBoxOk 6
      ⟨179, 181, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_49 :
    m7bbhab_00ab_odBoxOk 6
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_50 :
    m7bbhab_00ab_odBoxOk 6
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_51 :
    m7bbhab_00ab_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_52 :
    m7bbhab_00ab_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_53 :
    m7bbhab_00ab_odBoxOk 6
      ⟨185, 186, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_54 :
    m7bbhab_00ab_odBoxOk 6
      ⟨186, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_55 :
    m7bbhab_00ab_odBoxOk 6
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_56 :
    m7bbhab_00ab_odBoxOk 6
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_57 :
    m7bbhab_00ab_odBoxOk 6
      ⟨189, 190, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_58 :
    m7bbhab_00ab_odBoxOk 6
      ⟨190, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_59 :
    m7bbhab_00ab_odBoxOk 6
      ⟨191, 192, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_60 :
    m7bbhab_00ab_odBoxOk 6
      ⟨192, 193, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_61 :
    m7bbhab_00ab_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_62 :
    m7bbhab_00ab_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_63 :
    m7bbhab_00ab_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_64 :
    m7bbhab_00ab_odBoxOk 6
      ⟨98, 99, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_65 :
    m7bbhab_00ab_odBoxOk 6
      ⟨99, 100, 8, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_66 :
    m7bbhab_00ab_odBoxOk 6
      ⟨100, 101, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_67 :
    m7bbhab_00ab_odBoxOk 6
      ⟨101, 102, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_68 :
    m7bbhab_00ab_odBoxOk 6
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_69 :
    m7bbhab_00ab_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_70 :
    m7bbhab_00ab_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_71 :
    m7bbhab_00ab_odBoxOk 6
      ⟨105, 106, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_72 :
    m7bbhab_00ab_odBoxOk 6
      ⟨53, 54, 4, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_73 :
    m7bbhab_00ab_odBoxOk 6
      ⟨54, 55, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_74 :
    m7bbhab_00ab_odBoxOk 6
      ⟨55, 56, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_75 :
    m7bbhab_00ab_odBoxOk 6
      ⟨56, 57, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_76 :
    m7bbhab_00ab_odBoxOk 6
      ⟨57, 58, 4, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_77 :
    m7bbhab_00ab_odBoxOk 6
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_78 :
    m7bbhab_00ab_odBoxOk 6
      ⟨59, 60, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_79 :
    m7bbhab_00ab_odBoxOk 6
      ⟨60, 61, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_80 :
    m7bbhab_00ab_odBoxOk 6
      ⟨61, 63, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_81 :
    m7bbhab_00ab_odBoxOk 6
      ⟨63, 65, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_82 :
    m7bbhab_00ab_odBoxOk 6
      ⟨65, 67, 4, 32, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_83 :
    m7bbhab_00ab_odBoxOk 6
      ⟨67, 69, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_84 :
    m7bbhab_00ab_odBoxOk 6
      ⟨69, 71, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_85 :
    m7bbhab_00ab_odBoxOk 6
      ⟨71, 73, 4, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_86 :
    m7bbhab_00ab_odBoxOk 6
      ⟨73, 75, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_87 :
    m7bbhab_00ab_odBoxOk 6
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_88 :
    m7bbhab_00ab_odBoxOk 6
      ⟨77, 81, 4, 29, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_89 :
    m7bbhab_00ab_odBoxOk 6
      ⟨81, 85, 4, 28, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_90 :
    m7bbhab_00ab_odBoxOk 6
      ⟨85, 89, 4, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_91 :
    m7bbhab_00ab_odBoxOk 6
      ⟨89, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_92 :
    m7bbhab_00ab_odBoxOk 6
      ⟨93, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_93 :
    m7bbhab_00ab_odBoxOk 6
      ⟨97, 101, 4, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_94 :
    m7bbhab_00ab_odBoxOk 6
      ⟨101, 105, 4, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_95 :
    m7bbhab_00ab_odBoxOk 6
      ⟨105, 109, 4, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_96 :
    m7bbhab_00ab_odBoxOk 6
      ⟨109, 113, 4, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_97 :
    m7bbhab_00ab_odBoxOk 6
      ⟨113, 121, 4, 20, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_98 :
    m7bbhab_00ab_odBoxOk 6
      ⟨121, 129, 4, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_99 :
    m7bbhab_00ab_odBoxOk 6
      ⟨129, 137, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_100 :
    m7bbhab_00ab_odBoxOk 6
      ⟨137, 145, 4, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_101 :
    m7bbhab_00ab_odBoxOk 6
      ⟨145, 153, 4, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_102 :
    m7bbhab_00ab_odBoxOk 6
      ⟨153, 161, 4, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_103 :
    m7bbhab_00ab_odBoxOk 6
      ⟨161, 169, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_104 :
    m7bbhab_00ab_odBoxOk 6
      ⟨169, 177, 4, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_105 :
    m7bbhab_00ab_odBoxOk 6
      ⟨177, 192, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00ab_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_pPos m7bbhab_00ab_pNeg m7bbhab_00ab_pPosCol m7bbhab_00ab_pNegCol
      4102 4108 10920 10935 8000 6
      48 1
      192 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_pPos m7bbhab_00ab_pNeg m7bbhab_00ab_pPosCol m7bbhab_00ab_pNegCol
      4102 4108 10920 10935 8000 6
      48 1
      7 1 (m7bbhab_00ab_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_59 <|
  hr
private theorem m7bbhab_00ab_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_pPos m7bbhab_00ab_pNeg m7bbhab_00ab_pPosCol m7bbhab_00ab_pNegCol
      4102 4108 10920 10935 8000 6
      48 1
      192 16 m7bbhab_00ab_od6_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00ab_od6_105 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhab_00ab_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00ab_pPos m7bbhab_00ab_pNeg m7bbhab_00ab_pPosCol m7bbhab_00ab_pNegCol
      4102 4108 10920 10935 8000 6
      48 1
      7 1 m7bbhab_00ab_od6_boxes = true :=
  m7bbhab_00ab_od6_ok_s0 <|
  m7bbhab_00ab_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
