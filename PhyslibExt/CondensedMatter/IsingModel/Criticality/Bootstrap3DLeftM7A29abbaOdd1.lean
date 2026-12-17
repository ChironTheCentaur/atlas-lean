/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM7A29abbaCore

/-!
# Mixed Odd Chunk 1 for `[0.51425,0.514625]x[1.25625,1.2575]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [1..1]` for `m7a_29abba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m7a_29abba_od1_0 :
    m7a_29abba_odBoxOk 1
      ⟨64, 65, 32, 46, 15, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_1 :
    m7a_29abba_odBoxOk 1
      ⟨65, 66, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_2 :
    m7a_29abba_odBoxOk 1
      ⟨66, 67, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_3 :
    m7a_29abba_odBoxOk 1
      ⟨67, 69, 32, 46, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_4 :
    m7a_29abba_odBoxOk 1
      ⟨69, 71, 32, 46, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_5 :
    m7a_29abba_odBoxOk 1
      ⟨71, 73, 32, 46, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_6 :
    m7a_29abba_odBoxOk 1
      ⟨73, 75, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_7 :
    m7a_29abba_odBoxOk 1
      ⟨75, 77, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_8 :
    m7a_29abba_odBoxOk 1
      ⟨77, 79, 32, 46, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_9 :
    m7a_29abba_odBoxOk 1
      ⟨79, 81, 32, 46, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_10 :
    m7a_29abba_odBoxOk 1
      ⟨81, 83, 32, 46, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_11 :
    m7a_29abba_odBoxOk 1
      ⟨83, 85, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_12 :
    m7a_29abba_odBoxOk 1
      ⟨85, 87, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_13 :
    m7a_29abba_odBoxOk 1
      ⟨87, 89, 32, 46, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_14 :
    m7a_29abba_odBoxOk 1
      ⟨89, 91, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_15 :
    m7a_29abba_odBoxOk 1
      ⟨91, 93, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_16 :
    m7a_29abba_odBoxOk 1
      ⟨93, 95, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_17 :
    m7a_29abba_odBoxOk 1
      ⟨95, 97, 32, 46, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_18 :
    m7a_29abba_odBoxOk 1
      ⟨97, 99, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_19 :
    m7a_29abba_odBoxOk 1
      ⟨99, 101, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_20 :
    m7a_29abba_odBoxOk 1
      ⟨101, 105, 32, 45, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_21 :
    m7a_29abba_odBoxOk 1
      ⟨105, 109, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_22 :
    m7a_29abba_odBoxOk 1
      ⟨109, 113, 32, 45, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_23 :
    m7a_29abba_odBoxOk 1
      ⟨113, 117, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_24 :
    m7a_29abba_odBoxOk 1
      ⟨117, 121, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_25 :
    m7a_29abba_odBoxOk 1
      ⟨121, 125, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_26 :
    m7a_29abba_odBoxOk 1
      ⟨125, 129, 32, 45, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_27 :
    m7a_29abba_odBoxOk 1
      ⟨129, 133, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_28 :
    m7a_29abba_odBoxOk 1
      ⟨133, 137, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_29 :
    m7a_29abba_odBoxOk 1
      ⟨137, 141, 32, 44, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_30 :
    m7a_29abba_odBoxOk 1
      ⟨141, 145, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_31 :
    m7a_29abba_odBoxOk 1
      ⟨145, 149, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_32 :
    m7a_29abba_odBoxOk 1
      ⟨149, 153, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_33 :
    m7a_29abba_odBoxOk 1
      ⟨153, 157, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_34 :
    m7a_29abba_odBoxOk 1
      ⟨157, 161, 32, 44, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_35 :
    m7a_29abba_odBoxOk 1
      ⟨161, 165, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_36 :
    m7a_29abba_odBoxOk 1
      ⟨165, 169, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_37 :
    m7a_29abba_odBoxOk 1
      ⟨169, 173, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_38 :
    m7a_29abba_odBoxOk 1
      ⟨173, 177, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_39 :
    m7a_29abba_odBoxOk 1
      ⟨177, 181, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_40 :
    m7a_29abba_odBoxOk 1
      ⟨181, 185, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_41 :
    m7a_29abba_odBoxOk 1
      ⟨185, 189, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_42 :
    m7a_29abba_odBoxOk 1
      ⟨189, 193, 32, 43, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_43 :
    m7a_29abba_odBoxOk 1
      ⟨193, 197, 32, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_44 :
    m7a_29abba_odBoxOk 1
      ⟨197, 201, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_45 :
    m7a_29abba_odBoxOk 1
      ⟨201, 205, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_46 :
    m7a_29abba_odBoxOk 1
      ⟨205, 209, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_47 :
    m7a_29abba_odBoxOk 1
      ⟨209, 213, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_48 :
    m7a_29abba_odBoxOk 1
      ⟨213, 217, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_49 :
    m7a_29abba_odBoxOk 1
      ⟨217, 221, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_50 :
    m7a_29abba_odBoxOk 1
      ⟨221, 225, 32, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_51 :
    m7a_29abba_odBoxOk 1
      ⟨225, 229, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_52 :
    m7a_29abba_odBoxOk 1
      ⟨229, 233, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_53 :
    m7a_29abba_odBoxOk 1
      ⟨233, 237, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_54 :
    m7a_29abba_odBoxOk 1
      ⟨237, 241, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_55 :
    m7a_29abba_odBoxOk 1
      ⟨241, 245, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_56 :
    m7a_29abba_odBoxOk 1
      ⟨245, 249, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_57 :
    m7a_29abba_odBoxOk 1
      ⟨249, 253, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_58 :
    m7a_29abba_odBoxOk 1
      ⟨253, 257, 32, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_59 :
    m7a_29abba_odBoxOk 1
      ⟨257, 261, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_60 :
    m7a_29abba_odBoxOk 1
      ⟨261, 265, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_61 :
    m7a_29abba_odBoxOk 1
      ⟨265, 269, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_62 :
    m7a_29abba_odBoxOk 1
      ⟨269, 273, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_63 :
    m7a_29abba_odBoxOk 1
      ⟨273, 277, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_64 :
    m7a_29abba_odBoxOk 1
      ⟨277, 281, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_65 :
    m7a_29abba_odBoxOk 1
      ⟨281, 285, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_66 :
    m7a_29abba_odBoxOk 1
      ⟨285, 289, 32, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_67 :
    m7a_29abba_odBoxOk 1
      ⟨289, 293, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_68 :
    m7a_29abba_odBoxOk 1
      ⟨293, 297, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_69 :
    m7a_29abba_odBoxOk 1
      ⟨297, 301, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_70 :
    m7a_29abba_odBoxOk 1
      ⟨301, 305, 32, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_71 :
    m7a_29abba_odBoxOk 1
      ⟨305, 309, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_72 :
    m7a_29abba_odBoxOk 1
      ⟨309, 313, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_73 :
    m7a_29abba_odBoxOk 1
      ⟨313, 317, 32, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_74 :
    m7a_29abba_odBoxOk 1
      ⟨317, 325, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_75 :
    m7a_29abba_odBoxOk 1
      ⟨325, 333, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_76 :
    m7a_29abba_odBoxOk 1
      ⟨333, 341, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_77 :
    m7a_29abba_odBoxOk 1
      ⟨341, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_78 :
    m7a_29abba_odBoxOk 1
      ⟨349, 357, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_79 :
    m7a_29abba_odBoxOk 1
      ⟨357, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_80 :
    m7a_29abba_odBoxOk 1
      ⟨365, 373, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_81 :
    m7a_29abba_odBoxOk 1
      ⟨373, 381, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_82 :
    m7a_29abba_odBoxOk 1
      ⟨381, 389, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_83 :
    m7a_29abba_odBoxOk 1
      ⟨389, 397, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_84 :
    m7a_29abba_odBoxOk 1
      ⟨397, 405, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_85 :
    m7a_29abba_odBoxOk 1
      ⟨405, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_86 :
    m7a_29abba_odBoxOk 1
      ⟨413, 421, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_87 :
    m7a_29abba_odBoxOk 1
      ⟨421, 429, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_88 :
    m7a_29abba_odBoxOk 1
      ⟨429, 445, 32, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_89 :
    m7a_29abba_odBoxOk 1
      ⟨445, 461, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_90 :
    m7a_29abba_odBoxOk 1
      ⟨461, 477, 32, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_91 :
    m7a_29abba_odBoxOk 1
      ⟨477, 493, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_92 :
    m7a_29abba_odBoxOk 1
      ⟨493, 509, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_93 :
    m7a_29abba_odBoxOk 1
      ⟨509, 525, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_94 :
    m7a_29abba_odBoxOk 1
      ⟨525, 541, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_95 :
    m7a_29abba_odBoxOk 1
      ⟨541, 557, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_96 :
    m7a_29abba_odBoxOk 1
      ⟨557, 573, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_97 :
    m7a_29abba_odBoxOk 1
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_98 :
    m7a_29abba_odBoxOk 1
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_99 :
    m7a_29abba_odBoxOk 1
      ⟨605, 621, 32, 30, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_100 :
    m7a_29abba_odBoxOk 1
      ⟨621, 637, 32, 29, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_101 :
    m7a_29abba_odBoxOk 1
      ⟨637, 669, 32, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_102 :
    m7a_29abba_odBoxOk 1
      ⟨669, 701, 32, 28, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_103 :
    m7a_29abba_odBoxOk 1
      ⟨701, 733, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_104 :
    m7a_29abba_odBoxOk 1
      ⟨733, 765, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_105 :
    m7a_29abba_odBoxOk 1
      ⟨765, 797, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_106 :
    m7a_29abba_odBoxOk 1
      ⟨797, 829, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_107 :
    m7a_29abba_odBoxOk 1
      ⟨829, 861, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_108 :
    m7a_29abba_odBoxOk 1
      ⟨861, 893, 32, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_109 :
    m7a_29abba_odBoxOk 1
      ⟨893, 925, 32, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_110 :
    m7a_29abba_odBoxOk 1
      ⟨925, 957, 32, 20, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_111 :
    m7a_29abba_odBoxOk 1
      ⟨957, 989, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_112 :
    m7a_29abba_odBoxOk 1
      ⟨989, 1021, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_113 :
    m7a_29abba_odBoxOk 1
      ⟨1021, 1085, 32, 17, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_114 :
    m7a_29abba_odBoxOk 1
      ⟨1085, 1149, 32, 15, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_115 :
    m7a_29abba_odBoxOk 1
      ⟨1149, 1213, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_116 :
    m7a_29abba_odBoxOk 1
      ⟨1213, 1277, 32, 11, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_117 :
    m7a_29abba_odBoxOk 1
      ⟨1277, 1341, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_118 :
    m7a_29abba_odBoxOk 1
      ⟨1341, 1405, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_119 :
    m7a_29abba_odBoxOk 1
      ⟨1405, 1469, 32, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_120 :
    m7a_29abba_odBoxOk 1
      ⟨1469, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m7a_29abba_od1_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      261 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      2 1 (m7a_29abba_od1_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_59 <|
  hr
private theorem m7a_29abba_od1_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      1469 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      261 32 (m7a_29abba_od1_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_119 <|
  hr
private theorem m7a_29abba_od1_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      1469 32 m7a_29abba_od1_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m7a_29abba_od1_120 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m7a_29abba_od1_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m7a_29abba_pPos m7a_29abba_pNeg m7a_29abba_pPosCol m7a_29abba_pNegCol
      4114 4117 10050 10060 8000 1
      48 1
      2 1 m7a_29abba_od1_boxes = true :=
  m7a_29abba_od1_ok_s0 <|
  m7a_29abba_od1_ok_s1 <|
  m7a_29abba_od1_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
