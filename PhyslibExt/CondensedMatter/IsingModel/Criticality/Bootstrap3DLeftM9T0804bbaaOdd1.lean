/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T0804bbaaCore

/-!
# Mixed Odd Chunk 1 for `[0.51675,0.516875]x[1.398,1.39825]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t08_04bbaa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t08_04bbaa_od1_0 :
    m9t08_04bbaa_odBoxOk 1
      ⟨32, 33, 16, 58, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_1 :
    m9t08_04bbaa_odBoxOk 1
      ⟨33, 34, 16, 58, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_2 :
    m9t08_04bbaa_odBoxOk 1
      ⟨34, 35, 16, 58, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_3 :
    m9t08_04bbaa_odBoxOk 1
      ⟨35, 36, 16, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_4 :
    m9t08_04bbaa_odBoxOk 1
      ⟨36, 37, 16, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_5 :
    m9t08_04bbaa_odBoxOk 1
      ⟨37, 38, 16, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_6 :
    m9t08_04bbaa_odBoxOk 1
      ⟨38, 39, 16, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_7 :
    m9t08_04bbaa_odBoxOk 1
      ⟨39, 40, 16, 58, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_8 :
    m9t08_04bbaa_odBoxOk 1
      ⟨80, 81, 32, 58, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_9 :
    m9t08_04bbaa_odBoxOk 1
      ⟨81, 82, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_10 :
    m9t08_04bbaa_odBoxOk 1
      ⟨82, 83, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_11 :
    m9t08_04bbaa_odBoxOk 1
      ⟨83, 84, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_12 :
    m9t08_04bbaa_odBoxOk 1
      ⟨84, 85, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_13 :
    m9t08_04bbaa_odBoxOk 1
      ⟨85, 86, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_14 :
    m9t08_04bbaa_odBoxOk 1
      ⟨86, 87, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_15 :
    m9t08_04bbaa_odBoxOk 1
      ⟨87, 88, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_16 :
    m9t08_04bbaa_odBoxOk 1
      ⟨88, 89, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_17 :
    m9t08_04bbaa_odBoxOk 1
      ⟨89, 90, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_18 :
    m9t08_04bbaa_odBoxOk 1
      ⟨90, 91, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_19 :
    m9t08_04bbaa_odBoxOk 1
      ⟨91, 92, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_20 :
    m9t08_04bbaa_odBoxOk 1
      ⟨92, 93, 32, 58, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_21 :
    m9t08_04bbaa_odBoxOk 1
      ⟨93, 94, 32, 58, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_22 :
    m9t08_04bbaa_odBoxOk 1
      ⟨94, 95, 32, 58, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_23 :
    m9t08_04bbaa_odBoxOk 1
      ⟨95, 96, 32, 58, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_24 :
    m9t08_04bbaa_odBoxOk 1
      ⟨48, 49, 16, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_25 :
    m9t08_04bbaa_odBoxOk 1
      ⟨49, 50, 16, 57, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_26 :
    m9t08_04bbaa_odBoxOk 1
      ⟨50, 51, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_27 :
    m9t08_04bbaa_odBoxOk 1
      ⟨51, 52, 16, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_28 :
    m9t08_04bbaa_odBoxOk 1
      ⟨52, 53, 16, 57, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_29 :
    m9t08_04bbaa_odBoxOk 1
      ⟨53, 54, 16, 57, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_30 :
    m9t08_04bbaa_odBoxOk 1
      ⟨54, 55, 16, 57, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_31 :
    m9t08_04bbaa_odBoxOk 1
      ⟨55, 56, 16, 57, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_32 :
    m9t08_04bbaa_odBoxOk 1
      ⟨56, 57, 16, 57, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_33 :
    m9t08_04bbaa_odBoxOk 1
      ⟨57, 58, 16, 57, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_34 :
    m9t08_04bbaa_odBoxOk 1
      ⟨29, 30, 8, 57, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_35 :
    m9t08_04bbaa_odBoxOk 1
      ⟨30, 31, 8, 57, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_36 :
    m9t08_04bbaa_odBoxOk 1
      ⟨31, 32, 8, 57, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_37 :
    m9t08_04bbaa_odBoxOk 1
      ⟨32, 33, 8, 56, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_38 :
    m9t08_04bbaa_odBoxOk 1
      ⟨33, 34, 8, 56, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_39 :
    m9t08_04bbaa_odBoxOk 1
      ⟨34, 35, 8, 56, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_40 :
    m9t08_04bbaa_odBoxOk 1
      ⟨35, 36, 8, 56, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_41 :
    m9t08_04bbaa_odBoxOk 1
      ⟨36, 37, 8, 56, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_42 :
    m9t08_04bbaa_odBoxOk 1
      ⟨37, 38, 8, 56, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_43 :
    m9t08_04bbaa_odBoxOk 1
      ⟨38, 39, 8, 56, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_44 :
    m9t08_04bbaa_odBoxOk 1
      ⟨39, 41, 8, 56, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_45 :
    m9t08_04bbaa_odBoxOk 1
      ⟨41, 43, 8, 55, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_46 :
    m9t08_04bbaa_odBoxOk 1
      ⟨43, 45, 8, 55, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_47 :
    m9t08_04bbaa_odBoxOk 1
      ⟨45, 47, 8, 55, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_48 :
    m9t08_04bbaa_odBoxOk 1
      ⟨47, 49, 8, 55, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_49 :
    m9t08_04bbaa_odBoxOk 1
      ⟨49, 51, 8, 54, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_50 :
    m9t08_04bbaa_odBoxOk 1
      ⟨51, 53, 8, 54, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_51 :
    m9t08_04bbaa_odBoxOk 1
      ⟨53, 55, 8, 54, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_52 :
    m9t08_04bbaa_odBoxOk 1
      ⟨55, 57, 8, 54, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_53 :
    m9t08_04bbaa_odBoxOk 1
      ⟨57, 59, 8, 53, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_54 :
    m9t08_04bbaa_odBoxOk 1
      ⟨59, 61, 8, 53, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_55 :
    m9t08_04bbaa_odBoxOk 1
      ⟨61, 63, 8, 53, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_56 :
    m9t08_04bbaa_odBoxOk 1
      ⟨63, 65, 8, 53, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_57 :
    m9t08_04bbaa_odBoxOk 1
      ⟨65, 67, 8, 52, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_58 :
    m9t08_04bbaa_odBoxOk 1
      ⟨67, 69, 8, 52, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_59 :
    m9t08_04bbaa_odBoxOk 1
      ⟨69, 71, 8, 52, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_60 :
    m9t08_04bbaa_odBoxOk 1
      ⟨71, 73, 8, 52, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_61 :
    m9t08_04bbaa_odBoxOk 1
      ⟨73, 75, 8, 51, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_62 :
    m9t08_04bbaa_odBoxOk 1
      ⟨75, 77, 8, 51, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_63 :
    m9t08_04bbaa_odBoxOk 1
      ⟨77, 79, 8, 51, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_64 :
    m9t08_04bbaa_odBoxOk 1
      ⟨79, 81, 8, 51, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_65 :
    m9t08_04bbaa_odBoxOk 1
      ⟨81, 83, 8, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_66 :
    m9t08_04bbaa_odBoxOk 1
      ⟨83, 85, 8, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_67 :
    m9t08_04bbaa_odBoxOk 1
      ⟨85, 87, 8, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_68 :
    m9t08_04bbaa_odBoxOk 1
      ⟨87, 89, 8, 50, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_69 :
    m9t08_04bbaa_odBoxOk 1
      ⟨89, 91, 8, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_70 :
    m9t08_04bbaa_odBoxOk 1
      ⟨91, 93, 8, 49, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_71 :
    m9t08_04bbaa_odBoxOk 1
      ⟨93, 95, 8, 49, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_72 :
    m9t08_04bbaa_odBoxOk 1
      ⟨95, 97, 8, 49, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_73 :
    m9t08_04bbaa_odBoxOk 1
      ⟨97, 99, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_74 :
    m9t08_04bbaa_odBoxOk 1
      ⟨99, 101, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_75 :
    m9t08_04bbaa_odBoxOk 1
      ⟨101, 103, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_76 :
    m9t08_04bbaa_odBoxOk 1
      ⟨103, 105, 8, 48, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_77 :
    m9t08_04bbaa_odBoxOk 1
      ⟨105, 107, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_78 :
    m9t08_04bbaa_odBoxOk 1
      ⟨107, 109, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_79 :
    m9t08_04bbaa_odBoxOk 1
      ⟨109, 111, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_80 :
    m9t08_04bbaa_odBoxOk 1
      ⟨111, 113, 8, 47, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_81 :
    m9t08_04bbaa_odBoxOk 1
      ⟨113, 115, 8, 46, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_82 :
    m9t08_04bbaa_odBoxOk 1
      ⟨115, 117, 8, 46, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_83 :
    m9t08_04bbaa_odBoxOk 1
      ⟨117, 119, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_84 :
    m9t08_04bbaa_odBoxOk 1
      ⟨119, 121, 8, 46, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_85 :
    m9t08_04bbaa_odBoxOk 1
      ⟨121, 123, 8, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_86 :
    m9t08_04bbaa_odBoxOk 1
      ⟨123, 125, 8, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_87 :
    m9t08_04bbaa_odBoxOk 1
      ⟨125, 127, 8, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_88 :
    m9t08_04bbaa_odBoxOk 1
      ⟨127, 129, 8, 45, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_89 :
    m9t08_04bbaa_odBoxOk 1
      ⟨129, 131, 8, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_90 :
    m9t08_04bbaa_odBoxOk 1
      ⟨131, 133, 8, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_91 :
    m9t08_04bbaa_odBoxOk 1
      ⟨133, 135, 8, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_92 :
    m9t08_04bbaa_odBoxOk 1
      ⟨135, 137, 8, 44, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_93 :
    m9t08_04bbaa_odBoxOk 1
      ⟨137, 141, 8, 43, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_94 :
    m9t08_04bbaa_odBoxOk 1
      ⟨141, 145, 8, 43, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_95 :
    m9t08_04bbaa_odBoxOk 1
      ⟨145, 149, 8, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_96 :
    m9t08_04bbaa_odBoxOk 1
      ⟨149, 153, 8, 42, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_97 :
    m9t08_04bbaa_odBoxOk 1
      ⟨153, 157, 8, 41, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_98 :
    m9t08_04bbaa_odBoxOk 1
      ⟨157, 161, 8, 41, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_99 :
    m9t08_04bbaa_odBoxOk 1
      ⟨161, 165, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_100 :
    m9t08_04bbaa_odBoxOk 1
      ⟨165, 169, 8, 40, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_101 :
    m9t08_04bbaa_odBoxOk 1
      ⟨169, 173, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_102 :
    m9t08_04bbaa_odBoxOk 1
      ⟨173, 177, 8, 39, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_103 :
    m9t08_04bbaa_odBoxOk 1
      ⟨177, 181, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_104 :
    m9t08_04bbaa_odBoxOk 1
      ⟨181, 185, 8, 38, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_105 :
    m9t08_04bbaa_odBoxOk 1
      ⟨185, 189, 8, 37, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_106 :
    m9t08_04bbaa_odBoxOk 1
      ⟨189, 197, 8, 37, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_107 :
    m9t08_04bbaa_odBoxOk 1
      ⟨197, 205, 8, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_108 :
    m9t08_04bbaa_odBoxOk 1
      ⟨205, 213, 8, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_109 :
    m9t08_04bbaa_odBoxOk 1
      ⟨213, 221, 8, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_110 :
    m9t08_04bbaa_odBoxOk 1
      ⟨221, 229, 8, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_111 :
    m9t08_04bbaa_odBoxOk 1
      ⟨229, 237, 8, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_112 :
    m9t08_04bbaa_odBoxOk 1
      ⟨237, 245, 8, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_113 :
    m9t08_04bbaa_odBoxOk 1
      ⟨245, 253, 8, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_114 :
    m9t08_04bbaa_odBoxOk 1
      ⟨253, 261, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_115 :
    m9t08_04bbaa_odBoxOk 1
      ⟨261, 269, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_116 :
    m9t08_04bbaa_odBoxOk 1
      ⟨269, 277, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_117 :
    m9t08_04bbaa_odBoxOk 1
      ⟨277, 285, 8, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_118 :
    m9t08_04bbaa_odBoxOk 1
      ⟨285, 293, 8, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_119 :
    m9t08_04bbaa_odBoxOk 1
      ⟨293, 309, 8, 24, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_120 :
    m9t08_04bbaa_odBoxOk 1
      ⟨309, 325, 8, 22, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_121 :
    m9t08_04bbaa_odBoxOk 1
      ⟨325, 341, 8, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_122 :
    m9t08_04bbaa_odBoxOk 1
      ⟨341, 357, 8, 18, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_123 :
    m9t08_04bbaa_odBoxOk 1
      ⟨357, 373, 8, 16, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_124 :
    m9t08_04bbaa_odBoxOk 1
      ⟨373, 389, 8, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_125 :
    m9t08_04bbaa_odBoxOk 1
      ⟨389, 405, 8, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_126 :
    m9t08_04bbaa_odBoxOk 1
      ⟨405, 421, 8, 10, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_127 :
    m9t08_04bbaa_odBoxOk 1
      ⟨421, 437, 8, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_128 :
    m9t08_04bbaa_odBoxOk 1
      ⟨437, 453, 8, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_129 :
    m9t08_04bbaa_odBoxOk 1
      ⟨453, 480, 8, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t08_04bbaa_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      71 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      2 1 (m9t08_04bbaa_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_59 <|
  hr
private theorem m9t08_04bbaa_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      309 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      71 8 (m9t08_04bbaa_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_119 <|
  hr
private theorem m9t08_04bbaa_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      309 8 m9t08_04bbaa_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t08_04bbaa_od1_129 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t08_04bbaa_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t08_04bbaa_pPos m9t08_04bbaa_pNeg m9t08_04bbaa_pPosCol m9t08_04bbaa_pNegCol
      4134 4135 11184 11186 8000 1
      60 1
      2 1 m9t08_04bbaa_od1_boxes = true :=
  m9t08_04bbaa_od1_ok_s0 <|
  m9t08_04bbaa_od1_ok_s1 <|
  m9t08_04bbaa_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
