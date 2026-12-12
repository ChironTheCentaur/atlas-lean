/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T06U01bbbbaCore

/-!
# Mixed Odd Chunk 1 for `[0.516875,0.517]x[1.39625,1.396375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m9t06u_01bbbba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t06u_01bbbba_od1_0 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨32, 33, 16, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_1 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨33, 34, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_2 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨34, 35, 16, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_3 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨35, 36, 16, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_4 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨36, 37, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_5 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨37, 38, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_6 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨38, 39, 16, 46, 10, 3, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_7 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨39, 41, 16, 46, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_8 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨41, 42, 16, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_9 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨42, 43, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_10 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨43, 44, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_11 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨44, 45, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_12 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨45, 46, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_13 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨46, 47, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_14 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨47, 48, 16, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_15 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨48, 49, 16, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_16 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨49, 50, 16, 45, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_17 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨25, 26, 8, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_18 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨26, 27, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_19 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨27, 28, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_20 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨28, 29, 8, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_21 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨29, 30, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_22 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨30, 31, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_23 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨31, 32, 8, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_24 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨32, 33, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_25 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨33, 34, 8, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_26 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨34, 35, 8, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_27 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨35, 36, 8, 44, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_28 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨36, 37, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_29 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨37, 38, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_30 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨38, 39, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_31 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨39, 40, 8, 44, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_32 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨40, 41, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_33 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨41, 42, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_34 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨42, 43, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_35 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨43, 44, 8, 43, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_36 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨22, 23, 4, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_37 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨23, 24, 4, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_38 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨24, 25, 4, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_39 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨25, 26, 4, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_40 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨26, 27, 4, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_41 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨27, 28, 4, 42, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_42 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨28, 29, 4, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_43 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨29, 30, 4, 41, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_44 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨30, 31, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_45 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨31, 32, 4, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_46 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨32, 33, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_47 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨33, 34, 4, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_48 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨34, 35, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_49 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨35, 36, 4, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_50 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨72, 73, 8, 39, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_51 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨73, 74, 8, 39, 10, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_52 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_53 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_54 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_55 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_56 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_57 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_58 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_59 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_60 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨82, 83, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_61 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨83, 84, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_62 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨84, 85, 8, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_63 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨85, 86, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_64 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨86, 87, 8, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_65 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_66 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨175, 176, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_67 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨176, 177, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_68 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨177, 178, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_69 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨178, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_70 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨179, 180, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_71 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨180, 181, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_72 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨181, 182, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_73 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨182, 183, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_74 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨183, 184, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_75 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨184, 185, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_76 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨185, 186, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_77 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨186, 187, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_78 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨187, 188, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_79 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_80 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨189, 190, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_81 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_82 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨191, 193, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_83 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨193, 195, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_84 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨195, 197, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_85 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨197, 199, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_86 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨199, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_87 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨201, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_88 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨203, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_89 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_90 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨207, 209, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_91 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨209, 211, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_92 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨211, 213, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_93 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨213, 217, 16, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_94 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨217, 221, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_95 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨221, 225, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_96 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨225, 229, 16, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_97 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨229, 233, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_98 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨233, 237, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_99 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨237, 241, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_100 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨241, 245, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_101 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨245, 249, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_102 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨249, 253, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_103 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨253, 257, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_104 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨257, 261, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_105 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨261, 269, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_106 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨269, 277, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_107 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨277, 285, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_108 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨285, 293, 16, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_109 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨293, 301, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_110 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨301, 309, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_111 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨309, 317, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_112 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_113 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_114 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_115 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_116 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨349, 357, 16, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_117 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨357, 365, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_118 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨365, 381, 16, 26, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_119 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨381, 397, 16, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_120 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨397, 413, 16, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_121 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨413, 429, 16, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_122 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨429, 445, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_123 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨445, 461, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_124 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨461, 477, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_125 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨477, 493, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_126 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨493, 509, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_127 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨509, 525, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_128 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨525, 541, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_129 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨541, 557, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_130 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨557, 573, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_131 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨573, 605, 16, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_132 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨605, 637, 16, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_133 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨637, 669, 16, 9, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_134 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨669, 701, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_135 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨701, 733, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_136 :
    m9t06u_01bbbba_odBoxOk 1
      ⟨733, 768, 16, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t06u_01bbbba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      82 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      2 1 (m9t06u_01bbbba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_59 <|
  hr
private theorem m9t06u_01bbbba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      397 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      82 8 (m9t06u_01bbbba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_119 <|
  hr
private theorem m9t06u_01bbbba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      397 16 m9t06u_01bbbba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t06u_01bbbba_od1_136 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t06u_01bbbba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t06u_01bbbba_pPos m9t06u_01bbbba_pNeg m9t06u_01bbbba_pPosCol m9t06u_01bbbba_pNegCol
      4135 4136 11170 11171 8000 1
      48 1
      2 1 m9t06u_01bbbba_od1_boxes = true :=
  m9t06u_01bbbba_od1_ok_s0 <|
  m9t06u_01bbbba_od1_ok_s1 <|
  m9t06u_01bbbba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
