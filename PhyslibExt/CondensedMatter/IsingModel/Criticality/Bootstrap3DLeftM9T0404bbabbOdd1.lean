/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0404bbabbCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.390125,1.39025]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t04_04bbabb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t04_04bbabb_od1_0 :
    m9t04_04bbabb_odBoxOk 1
      ⟨32, 33, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_1 :
    m9t04_04bbabb_odBoxOk 1
      ⟨33, 34, 16, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_2 :
    m9t04_04bbabb_odBoxOk 1
      ⟨17, 18, 8, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_3 :
    m9t04_04bbabb_odBoxOk 1
      ⟨18, 19, 8, 46, 9, 3, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_4 :
    m9t04_04bbabb_odBoxOk 1
      ⟨19, 20, 8, 46, 10, 0, true⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_5 :
    m9t04_04bbabb_odBoxOk 1
      ⟨40, 41, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_6 :
    m9t04_04bbabb_odBoxOk 1
      ⟨41, 42, 16, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_7 :
    m9t04_04bbabb_odBoxOk 1
      ⟨21, 22, 8, 46, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_8 :
    m9t04_04bbabb_odBoxOk 1
      ⟨22, 23, 8, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_9 :
    m9t04_04bbabb_odBoxOk 1
      ⟨23, 24, 8, 46, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_10 :
    m9t04_04bbabb_odBoxOk 1
      ⟨24, 25, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_11 :
    m9t04_04bbabb_odBoxOk 1
      ⟨25, 26, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_12 :
    m9t04_04bbabb_odBoxOk 1
      ⟨26, 27, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_13 :
    m9t04_04bbabb_odBoxOk 1
      ⟨27, 28, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_14 :
    m9t04_04bbabb_odBoxOk 1
      ⟨28, 29, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_15 :
    m9t04_04bbabb_odBoxOk 1
      ⟨29, 30, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_16 :
    m9t04_04bbabb_odBoxOk 1
      ⟨30, 31, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_17 :
    m9t04_04bbabb_odBoxOk 1
      ⟨31, 32, 8, 45, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_18 :
    m9t04_04bbabb_odBoxOk 1
      ⟨32, 33, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_19 :
    m9t04_04bbabb_odBoxOk 1
      ⟨33, 34, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_20 :
    m9t04_04bbabb_odBoxOk 1
      ⟨34, 35, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_21 :
    m9t04_04bbabb_odBoxOk 1
      ⟨35, 36, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_22 :
    m9t04_04bbabb_odBoxOk 1
      ⟨36, 37, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_23 :
    m9t04_04bbabb_odBoxOk 1
      ⟨37, 38, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_24 :
    m9t04_04bbabb_odBoxOk 1
      ⟨38, 39, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_25 :
    m9t04_04bbabb_odBoxOk 1
      ⟨39, 40, 8, 44, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_26 :
    m9t04_04bbabb_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_27 :
    m9t04_04bbabb_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_28 :
    m9t04_04bbabb_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_29 :
    m9t04_04bbabb_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_30 :
    m9t04_04bbabb_odBoxOk 1
      ⟨44, 45, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_31 :
    m9t04_04bbabb_odBoxOk 1
      ⟨45, 46, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_32 :
    m9t04_04bbabb_odBoxOk 1
      ⟨46, 47, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_33 :
    m9t04_04bbabb_odBoxOk 1
      ⟨47, 48, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_34 :
    m9t04_04bbabb_odBoxOk 1
      ⟨48, 49, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_35 :
    m9t04_04bbabb_odBoxOk 1
      ⟨49, 50, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_36 :
    m9t04_04bbabb_odBoxOk 1
      ⟨50, 51, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_37 :
    m9t04_04bbabb_odBoxOk 1
      ⟨51, 52, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_38 :
    m9t04_04bbabb_odBoxOk 1
      ⟨52, 53, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_39 :
    m9t04_04bbabb_odBoxOk 1
      ⟨53, 54, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_40 :
    m9t04_04bbabb_odBoxOk 1
      ⟨54, 55, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_41 :
    m9t04_04bbabb_odBoxOk 1
      ⟨55, 56, 8, 42, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_42 :
    m9t04_04bbabb_odBoxOk 1
      ⟨56, 57, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_43 :
    m9t04_04bbabb_odBoxOk 1
      ⟨57, 58, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_44 :
    m9t04_04bbabb_odBoxOk 1
      ⟨58, 59, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_45 :
    m9t04_04bbabb_odBoxOk 1
      ⟨59, 60, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_46 :
    m9t04_04bbabb_odBoxOk 1
      ⟨60, 61, 8, 41, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_47 :
    m9t04_04bbabb_odBoxOk 1
      ⟨61, 62, 8, 41, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_48 :
    m9t04_04bbabb_odBoxOk 1
      ⟨62, 63, 8, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_49 :
    m9t04_04bbabb_odBoxOk 1
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_50 :
    m9t04_04bbabb_odBoxOk 1
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_51 :
    m9t04_04bbabb_odBoxOk 1
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_52 :
    m9t04_04bbabb_odBoxOk 1
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_53 :
    m9t04_04bbabb_odBoxOk 1
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_54 :
    m9t04_04bbabb_odBoxOk 1
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_55 :
    m9t04_04bbabb_odBoxOk 1
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_56 :
    m9t04_04bbabb_odBoxOk 1
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_57 :
    m9t04_04bbabb_odBoxOk 1
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_58 :
    m9t04_04bbabb_odBoxOk 1
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_59 :
    m9t04_04bbabb_odBoxOk 1
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_60 :
    m9t04_04bbabb_odBoxOk 1
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_61 :
    m9t04_04bbabb_odBoxOk 1
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_62 :
    m9t04_04bbabb_odBoxOk 1
      ⟨76, 77, 8, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_63 :
    m9t04_04bbabb_odBoxOk 1
      ⟨77, 78, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_64 :
    m9t04_04bbabb_odBoxOk 1
      ⟨156, 157, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_65 :
    m9t04_04bbabb_odBoxOk 1
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_66 :
    m9t04_04bbabb_odBoxOk 1
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_67 :
    m9t04_04bbabb_odBoxOk 1
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_68 :
    m9t04_04bbabb_odBoxOk 1
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_69 :
    m9t04_04bbabb_odBoxOk 1
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_70 :
    m9t04_04bbabb_odBoxOk 1
      ⟨162, 163, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_71 :
    m9t04_04bbabb_odBoxOk 1
      ⟨163, 164, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_72 :
    m9t04_04bbabb_odBoxOk 1
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_73 :
    m9t04_04bbabb_odBoxOk 1
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_74 :
    m9t04_04bbabb_odBoxOk 1
      ⟨166, 167, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_75 :
    m9t04_04bbabb_odBoxOk 1
      ⟨167, 168, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_76 :
    m9t04_04bbabb_odBoxOk 1
      ⟨168, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_77 :
    m9t04_04bbabb_odBoxOk 1
      ⟨169, 170, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_78 :
    m9t04_04bbabb_odBoxOk 1
      ⟨170, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_79 :
    m9t04_04bbabb_odBoxOk 1
      ⟨171, 172, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_80 :
    m9t04_04bbabb_odBoxOk 1
      ⟨172, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_81 :
    m9t04_04bbabb_odBoxOk 1
      ⟨173, 174, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_82 :
    m9t04_04bbabb_odBoxOk 1
      ⟨174, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_83 :
    m9t04_04bbabb_odBoxOk 1
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_84 :
    m9t04_04bbabb_odBoxOk 1
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_85 :
    m9t04_04bbabb_odBoxOk 1
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_86 :
    m9t04_04bbabb_odBoxOk 1
      ⟨89, 90, 8, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_87 :
    m9t04_04bbabb_odBoxOk 1
      ⟨90, 91, 8, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_88 :
    m9t04_04bbabb_odBoxOk 1
      ⟨91, 92, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_89 :
    m9t04_04bbabb_odBoxOk 1
      ⟨92, 93, 8, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_90 :
    m9t04_04bbabb_odBoxOk 1
      ⟨93, 94, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_91 :
    m9t04_04bbabb_odBoxOk 1
      ⟨94, 95, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_92 :
    m9t04_04bbabb_odBoxOk 1
      ⟨95, 96, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_93 :
    m9t04_04bbabb_odBoxOk 1
      ⟨96, 97, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_94 :
    m9t04_04bbabb_odBoxOk 1
      ⟨97, 98, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_95 :
    m9t04_04bbabb_odBoxOk 1
      ⟨98, 99, 8, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_96 :
    m9t04_04bbabb_odBoxOk 1
      ⟨99, 100, 8, 36, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_97 :
    m9t04_04bbabb_odBoxOk 1
      ⟨50, 51, 4, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_98 :
    m9t04_04bbabb_odBoxOk 1
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_99 :
    m9t04_04bbabb_odBoxOk 1
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_100 :
    m9t04_04bbabb_odBoxOk 1
      ⟨53, 54, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_101 :
    m9t04_04bbabb_odBoxOk 1
      ⟨54, 55, 4, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_102 :
    m9t04_04bbabb_odBoxOk 1
      ⟨55, 56, 4, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_103 :
    m9t04_04bbabb_odBoxOk 1
      ⟨56, 57, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_104 :
    m9t04_04bbabb_odBoxOk 1
      ⟨57, 58, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_105 :
    m9t04_04bbabb_odBoxOk 1
      ⟨58, 59, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_106 :
    m9t04_04bbabb_odBoxOk 1
      ⟨59, 60, 4, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_107 :
    m9t04_04bbabb_odBoxOk 1
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_108 :
    m9t04_04bbabb_odBoxOk 1
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_109 :
    m9t04_04bbabb_odBoxOk 1
      ⟨31, 32, 2, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_110 :
    m9t04_04bbabb_odBoxOk 1
      ⟨32, 33, 2, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_111 :
    m9t04_04bbabb_odBoxOk 1
      ⟨33, 34, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_112 :
    m9t04_04bbabb_odBoxOk 1
      ⟨34, 35, 2, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_113 :
    m9t04_04bbabb_odBoxOk 1
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_114 :
    m9t04_04bbabb_odBoxOk 1
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_115 :
    m9t04_04bbabb_odBoxOk 1
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_116 :
    m9t04_04bbabb_odBoxOk 1
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_117 :
    m9t04_04bbabb_odBoxOk 1
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_118 :
    m9t04_04bbabb_odBoxOk 1
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_119 :
    m9t04_04bbabb_odBoxOk 1
      ⟨41, 42, 2, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_120 :
    m9t04_04bbabb_odBoxOk 1
      ⟨42, 43, 2, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_121 :
    m9t04_04bbabb_odBoxOk 1
      ⟨43, 45, 2, 27, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_122 :
    m9t04_04bbabb_odBoxOk 1
      ⟨45, 47, 2, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_123 :
    m9t04_04bbabb_odBoxOk 1
      ⟨47, 49, 2, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_124 :
    m9t04_04bbabb_odBoxOk 1
      ⟨49, 51, 2, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_125 :
    m9t04_04bbabb_odBoxOk 1
      ⟨51, 53, 2, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_126 :
    m9t04_04bbabb_odBoxOk 1
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_127 :
    m9t04_04bbabb_odBoxOk 1
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_128 :
    m9t04_04bbabb_odBoxOk 1
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_129 :
    m9t04_04bbabb_odBoxOk 1
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_130 :
    m9t04_04bbabb_odBoxOk 1
      ⟨61, 63, 2, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_131 :
    m9t04_04bbabb_odBoxOk 1
      ⟨63, 65, 2, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_132 :
    m9t04_04bbabb_odBoxOk 1
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_133 :
    m9t04_04bbabb_odBoxOk 1
      ⟨67, 71, 2, 15, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_134 :
    m9t04_04bbabb_odBoxOk 1
      ⟨71, 75, 2, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_135 :
    m9t04_04bbabb_odBoxOk 1
      ⟨75, 79, 2, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_136 :
    m9t04_04bbabb_odBoxOk 1
      ⟨79, 83, 2, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_137 :
    m9t04_04bbabb_odBoxOk 1
      ⟨83, 87, 2, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_138 :
    m9t04_04bbabb_odBoxOk 1
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_139 :
    m9t04_04bbabb_odBoxOk 1
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t04_04bbabb_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      74 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      2 1 (m9t04_04bbabb_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_59 <|
  hr
private theorem m9t04_04bbabb_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      42 2 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      74 8 (m9t04_04bbabb_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_119 <|
  hr
private theorem m9t04_04bbabb_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      42 2 m9t04_04bbabb_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t04_04bbabb_od1_139 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t04_04bbabb_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t04_04bbabb_pPos m9t04_04bbabb_pNeg m9t04_04bbabb_pPosCol m9t04_04bbabb_pNegCol
      4135 4136 11121 11122 8000 1
      48 1
      2 1 m9t04_04bbabb_od1_boxes = true :=
  m9t04_04bbabb_od1_ok_s0 <|
  m9t04_04bbabb_od1_ok_s1 <|
  m9t04_04bbabb_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
