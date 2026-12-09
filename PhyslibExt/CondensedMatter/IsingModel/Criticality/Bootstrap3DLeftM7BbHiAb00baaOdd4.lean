/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7BbHiAb00baaCore

/-!
# Mixed Odd Chunk 4 for `[0.512,0.51275]x[1.366875,1.367813]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m7bbhab_00baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7bbhab_00baa_od4_0 :
    m7bbhab_00baa_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_1 :
    m7bbhab_00baa_odBoxOk 4
      ⟨81, 83, 16, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_2 :
    m7bbhab_00baa_odBoxOk 4
      ⟨83, 85, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_3 :
    m7bbhab_00baa_odBoxOk 4
      ⟨85, 87, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_4 :
    m7bbhab_00baa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_5 :
    m7bbhab_00baa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_6 :
    m7bbhab_00baa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_7 :
    m7bbhab_00baa_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_8 :
    m7bbhab_00baa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_9 :
    m7bbhab_00baa_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_10 :
    m7bbhab_00baa_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_11 :
    m7bbhab_00baa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_12 :
    m7bbhab_00baa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_13 :
    m7bbhab_00baa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_14 :
    m7bbhab_00baa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_15 :
    m7bbhab_00baa_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_16 :
    m7bbhab_00baa_odBoxOk 4
      ⟨192, 193, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_17 :
    m7bbhab_00baa_odBoxOk 4
      ⟨193, 194, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_18 :
    m7bbhab_00baa_odBoxOk 4
      ⟨194, 195, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_19 :
    m7bbhab_00baa_odBoxOk 4
      ⟨195, 196, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_20 :
    m7bbhab_00baa_odBoxOk 4
      ⟨196, 197, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_21 :
    m7bbhab_00baa_odBoxOk 4
      ⟨197, 198, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_22 :
    m7bbhab_00baa_odBoxOk 4
      ⟨198, 199, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_23 :
    m7bbhab_00baa_odBoxOk 4
      ⟨199, 200, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_24 :
    m7bbhab_00baa_odBoxOk 4
      ⟨200, 201, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_25 :
    m7bbhab_00baa_odBoxOk 4
      ⟨201, 202, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_26 :
    m7bbhab_00baa_odBoxOk 4
      ⟨101, 102, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_27 :
    m7bbhab_00baa_odBoxOk 4
      ⟨102, 103, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_28 :
    m7bbhab_00baa_odBoxOk 4
      ⟨103, 104, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_29 :
    m7bbhab_00baa_odBoxOk 4
      ⟨104, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_30 :
    m7bbhab_00baa_odBoxOk 4
      ⟨105, 106, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_31 :
    m7bbhab_00baa_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_32 :
    m7bbhab_00baa_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_33 :
    m7bbhab_00baa_odBoxOk 4
      ⟨108, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_34 :
    m7bbhab_00baa_odBoxOk 4
      ⟨109, 110, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_35 :
    m7bbhab_00baa_odBoxOk 4
      ⟨55, 56, 8, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_36 :
    m7bbhab_00baa_odBoxOk 4
      ⟨56, 57, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_37 :
    m7bbhab_00baa_odBoxOk 4
      ⟨57, 58, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_38 :
    m7bbhab_00baa_odBoxOk 4
      ⟨58, 59, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_39 :
    m7bbhab_00baa_odBoxOk 4
      ⟨59, 60, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_40 :
    m7bbhab_00baa_odBoxOk 4
      ⟨60, 61, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_41 :
    m7bbhab_00baa_odBoxOk 4
      ⟨61, 62, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_42 :
    m7bbhab_00baa_odBoxOk 4
      ⟨62, 63, 8, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_43 :
    m7bbhab_00baa_odBoxOk 4
      ⟨63, 64, 8, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_44 :
    m7bbhab_00baa_odBoxOk 4
      ⟨64, 65, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_45 :
    m7bbhab_00baa_odBoxOk 4
      ⟨65, 66, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_46 :
    m7bbhab_00baa_odBoxOk 4
      ⟨66, 67, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_47 :
    m7bbhab_00baa_odBoxOk 4
      ⟨67, 68, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_48 :
    m7bbhab_00baa_odBoxOk 4
      ⟨68, 69, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_49 :
    m7bbhab_00baa_odBoxOk 4
      ⟨69, 70, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_50 :
    m7bbhab_00baa_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_51 :
    m7bbhab_00baa_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_52 :
    m7bbhab_00baa_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_53 :
    m7bbhab_00baa_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_54 :
    m7bbhab_00baa_odBoxOk 4
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_55 :
    m7bbhab_00baa_odBoxOk 4
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_56 :
    m7bbhab_00baa_odBoxOk 4
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_57 :
    m7bbhab_00baa_odBoxOk 4
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_58 :
    m7bbhab_00baa_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_59 :
    m7bbhab_00baa_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_60 :
    m7bbhab_00baa_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_61 :
    m7bbhab_00baa_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_62 :
    m7bbhab_00baa_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_63 :
    m7bbhab_00baa_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_64 :
    m7bbhab_00baa_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_65 :
    m7bbhab_00baa_odBoxOk 4
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_66 :
    m7bbhab_00baa_odBoxOk 4
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_67 :
    m7bbhab_00baa_odBoxOk 4
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_68 :
    m7bbhab_00baa_odBoxOk 4
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_69 :
    m7bbhab_00baa_odBoxOk 4
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_70 :
    m7bbhab_00baa_odBoxOk 4
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_71 :
    m7bbhab_00baa_odBoxOk 4
      ⟨91, 92, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_72 :
    m7bbhab_00baa_odBoxOk 4
      ⟨46, 47, 4, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_73 :
    m7bbhab_00baa_odBoxOk 4
      ⟨47, 48, 4, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_74 :
    m7bbhab_00baa_odBoxOk 4
      ⟨48, 49, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_75 :
    m7bbhab_00baa_odBoxOk 4
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_76 :
    m7bbhab_00baa_odBoxOk 4
      ⟨50, 51, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_77 :
    m7bbhab_00baa_odBoxOk 4
      ⟨51, 52, 4, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_78 :
    m7bbhab_00baa_odBoxOk 4
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_79 :
    m7bbhab_00baa_odBoxOk 4
      ⟨53, 54, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_80 :
    m7bbhab_00baa_odBoxOk 4
      ⟨54, 55, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_81 :
    m7bbhab_00baa_odBoxOk 4
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_82 :
    m7bbhab_00baa_odBoxOk 4
      ⟨28, 29, 2, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_83 :
    m7bbhab_00baa_odBoxOk 4
      ⟨29, 30, 2, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_84 :
    m7bbhab_00baa_odBoxOk 4
      ⟨30, 31, 2, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_85 :
    m7bbhab_00baa_odBoxOk 4
      ⟨31, 32, 2, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_86 :
    m7bbhab_00baa_odBoxOk 4
      ⟨32, 33, 2, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_87 :
    m7bbhab_00baa_odBoxOk 4
      ⟨33, 34, 2, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_88 :
    m7bbhab_00baa_odBoxOk 4
      ⟨34, 35, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_89 :
    m7bbhab_00baa_odBoxOk 4
      ⟨35, 36, 2, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_90 :
    m7bbhab_00baa_odBoxOk 4
      ⟨36, 37, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_91 :
    m7bbhab_00baa_odBoxOk 4
      ⟨37, 39, 2, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_92 :
    m7bbhab_00baa_odBoxOk 4
      ⟨39, 41, 2, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_93 :
    m7bbhab_00baa_odBoxOk 4
      ⟨41, 43, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_94 :
    m7bbhab_00baa_odBoxOk 4
      ⟨43, 45, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_95 :
    m7bbhab_00baa_odBoxOk 4
      ⟨45, 47, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_96 :
    m7bbhab_00baa_odBoxOk 4
      ⟨47, 49, 2, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_97 :
    m7bbhab_00baa_odBoxOk 4
      ⟨49, 51, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_98 :
    m7bbhab_00baa_odBoxOk 4
      ⟨51, 53, 2, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_99 :
    m7bbhab_00baa_odBoxOk 4
      ⟨53, 55, 2, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_100 :
    m7bbhab_00baa_odBoxOk 4
      ⟨55, 59, 2, 21, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_101 :
    m7bbhab_00baa_odBoxOk 4
      ⟨59, 63, 2, 19, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_102 :
    m7bbhab_00baa_odBoxOk 4
      ⟨63, 67, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_103 :
    m7bbhab_00baa_odBoxOk 4
      ⟨67, 71, 2, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_104 :
    m7bbhab_00baa_odBoxOk 4
      ⟨71, 75, 2, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_105 :
    m7bbhab_00baa_odBoxOk 4
      ⟨75, 79, 2, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_106 :
    m7bbhab_00baa_odBoxOk 4
      ⟨79, 83, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_107 :
    m7bbhab_00baa_odBoxOk 4
      ⟨83, 87, 2, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_108 :
    m7bbhab_00baa_odBoxOk 4
      ⟨87, 91, 2, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_109 :
    m7bbhab_00baa_odBoxOk 4
      ⟨91, 96, 2, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7bbhab_00baa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 4
      48 1
      80 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 4
      48 1
      5 1 (m7bbhab_00baa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_59 <|
  hr
private theorem m7bbhab_00baa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 4
      48 1
      80 8 m7bbhab_00baa_od4_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7bbhab_00baa_od4_109 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7bbhab_00baa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7bbhab_00baa_pPos m7bbhab_00baa_pNeg m7bbhab_00baa_pPosCol m7bbhab_00baa_pNegCol
      8192 8204 21870 21885 16000 4
      48 1
      5 1 m7bbhab_00baa_od4_boxes = true :=
  m7bbhab_00baa_od4_ok_s0 <|
  m7bbhab_00baa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
