/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB3A08abCore

/-!
# Mixed Odd Chunk 3 for `[0.517,0.5184]x[1.2495,1.251]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `b3a_08ab` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b3a_08ab_od3_0 :
    b3a_08ab_odBoxOk 3
      ⟨128, 129, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_1 :
    b3a_08ab_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_2 :
    b3a_08ab_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_3 :
    b3a_08ab_odBoxOk 3
      ⟨66, 67, 16, 44, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_4 :
    b3a_08ab_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_5 :
    b3a_08ab_odBoxOk 3
      ⟨136, 137, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_6 :
    b3a_08ab_odBoxOk 3
      ⟨137, 138, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_7 :
    b3a_08ab_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_8 :
    b3a_08ab_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_9 :
    b3a_08ab_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_10 :
    b3a_08ab_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_11 :
    b3a_08ab_odBoxOk 3
      ⟨142, 143, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_12 :
    b3a_08ab_odBoxOk 3
      ⟨143, 144, 32, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_13 :
    b3a_08ab_odBoxOk 3
      ⟨288, 289, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_14 :
    b3a_08ab_odBoxOk 3
      ⟨289, 290, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_15 :
    b3a_08ab_odBoxOk 3
      ⟨290, 291, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_16 :
    b3a_08ab_odBoxOk 3
      ⟨291, 292, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_17 :
    b3a_08ab_odBoxOk 3
      ⟨292, 293, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_18 :
    b3a_08ab_odBoxOk 3
      ⟨293, 294, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_19 :
    b3a_08ab_odBoxOk 3
      ⟨294, 295, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_20 :
    b3a_08ab_odBoxOk 3
      ⟨295, 296, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_21 :
    b3a_08ab_odBoxOk 3
      ⟨296, 297, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_22 :
    b3a_08ab_odBoxOk 3
      ⟨297, 298, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_23 :
    b3a_08ab_odBoxOk 3
      ⟨149, 150, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_24 :
    b3a_08ab_odBoxOk 3
      ⟨150, 151, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_25 :
    b3a_08ab_odBoxOk 3
      ⟨151, 152, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_26 :
    b3a_08ab_odBoxOk 3
      ⟨152, 153, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_27 :
    b3a_08ab_odBoxOk 3
      ⟨153, 154, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_28 :
    b3a_08ab_odBoxOk 3
      ⟨154, 155, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_29 :
    b3a_08ab_odBoxOk 3
      ⟨155, 156, 32, 44, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_30 :
    b3a_08ab_odBoxOk 3
      ⟨78, 79, 16, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_31 :
    b3a_08ab_odBoxOk 3
      ⟨79, 80, 16, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_32 :
    b3a_08ab_odBoxOk 3
      ⟨80, 81, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_33 :
    b3a_08ab_odBoxOk 3
      ⟨81, 82, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_34 :
    b3a_08ab_odBoxOk 3
      ⟨82, 83, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_35 :
    b3a_08ab_odBoxOk 3
      ⟨83, 84, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_36 :
    b3a_08ab_odBoxOk 3
      ⟨84, 85, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_37 :
    b3a_08ab_odBoxOk 3
      ⟨85, 86, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_38 :
    b3a_08ab_odBoxOk 3
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_39 :
    b3a_08ab_odBoxOk 3
      ⟨87, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_40 :
    b3a_08ab_odBoxOk 3
      ⟨89, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_41 :
    b3a_08ab_odBoxOk 3
      ⟨91, 93, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_42 :
    b3a_08ab_odBoxOk 3
      ⟨93, 95, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_43 :
    b3a_08ab_odBoxOk 3
      ⟨95, 97, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_44 :
    b3a_08ab_odBoxOk 3
      ⟨97, 99, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_45 :
    b3a_08ab_odBoxOk 3
      ⟨99, 101, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_46 :
    b3a_08ab_odBoxOk 3
      ⟨101, 103, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_47 :
    b3a_08ab_odBoxOk 3
      ⟨103, 105, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_48 :
    b3a_08ab_odBoxOk 3
      ⟨105, 107, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_49 :
    b3a_08ab_odBoxOk 3
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_50 :
    b3a_08ab_odBoxOk 3
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_51 :
    b3a_08ab_odBoxOk 3
      ⟨111, 113, 16, 42, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_52 :
    b3a_08ab_odBoxOk 3
      ⟨113, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_53 :
    b3a_08ab_odBoxOk 3
      ⟨115, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_54 :
    b3a_08ab_odBoxOk 3
      ⟨117, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_55 :
    b3a_08ab_odBoxOk 3
      ⟨119, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_56 :
    b3a_08ab_odBoxOk 3
      ⟨121, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_57 :
    b3a_08ab_odBoxOk 3
      ⟨123, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_58 :
    b3a_08ab_odBoxOk 3
      ⟨125, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_59 :
    b3a_08ab_odBoxOk 3
      ⟨127, 129, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_60 :
    b3a_08ab_odBoxOk 3
      ⟨129, 131, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_61 :
    b3a_08ab_odBoxOk 3
      ⟨131, 133, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_62 :
    b3a_08ab_odBoxOk 3
      ⟨133, 135, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_63 :
    b3a_08ab_odBoxOk 3
      ⟨135, 137, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_64 :
    b3a_08ab_odBoxOk 3
      ⟨137, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_65 :
    b3a_08ab_odBoxOk 3
      ⟨139, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_66 :
    b3a_08ab_odBoxOk 3
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_67 :
    b3a_08ab_odBoxOk 3
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_68 :
    b3a_08ab_odBoxOk 3
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_69 :
    b3a_08ab_odBoxOk 3
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_70 :
    b3a_08ab_odBoxOk 3
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_71 :
    b3a_08ab_odBoxOk 3
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_72 :
    b3a_08ab_odBoxOk 3
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_73 :
    b3a_08ab_odBoxOk 3
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_74 :
    b3a_08ab_odBoxOk 3
      ⟨157, 159, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_75 :
    b3a_08ab_odBoxOk 3
      ⟨159, 161, 16, 39, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_76 :
    b3a_08ab_odBoxOk 3
      ⟨161, 163, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_77 :
    b3a_08ab_odBoxOk 3
      ⟨163, 167, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_78 :
    b3a_08ab_odBoxOk 3
      ⟨167, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_79 :
    b3a_08ab_odBoxOk 3
      ⟨171, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_80 :
    b3a_08ab_odBoxOk 3
      ⟨175, 179, 16, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_81 :
    b3a_08ab_odBoxOk 3
      ⟨179, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_82 :
    b3a_08ab_odBoxOk 3
      ⟨183, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_83 :
    b3a_08ab_odBoxOk 3
      ⟨187, 191, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_84 :
    b3a_08ab_odBoxOk 3
      ⟨191, 195, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_85 :
    b3a_08ab_odBoxOk 3
      ⟨195, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_86 :
    b3a_08ab_odBoxOk 3
      ⟨199, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_87 :
    b3a_08ab_odBoxOk 3
      ⟨203, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_88 :
    b3a_08ab_odBoxOk 3
      ⟨207, 215, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_89 :
    b3a_08ab_odBoxOk 3
      ⟨215, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_90 :
    b3a_08ab_odBoxOk 3
      ⟨223, 231, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_91 :
    b3a_08ab_odBoxOk 3
      ⟨231, 239, 16, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_92 :
    b3a_08ab_odBoxOk 3
      ⟨239, 247, 16, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_93 :
    b3a_08ab_odBoxOk 3
      ⟨247, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_94 :
    b3a_08ab_odBoxOk 3
      ⟨255, 263, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_95 :
    b3a_08ab_odBoxOk 3
      ⟨263, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_96 :
    b3a_08ab_odBoxOk 3
      ⟨271, 279, 16, 32, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_97 :
    b3a_08ab_odBoxOk 3
      ⟨279, 287, 16, 31, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_98 :
    b3a_08ab_odBoxOk 3
      ⟨287, 303, 16, 31, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_99 :
    b3a_08ab_odBoxOk 3
      ⟨303, 319, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_100 :
    b3a_08ab_odBoxOk 3
      ⟨319, 335, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_101 :
    b3a_08ab_odBoxOk 3
      ⟨335, 351, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_102 :
    b3a_08ab_odBoxOk 3
      ⟨351, 367, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_103 :
    b3a_08ab_odBoxOk 3
      ⟨367, 383, 16, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_104 :
    b3a_08ab_odBoxOk 3
      ⟨383, 399, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_105 :
    b3a_08ab_odBoxOk 3
      ⟨399, 415, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_106 :
    b3a_08ab_odBoxOk 3
      ⟨415, 431, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_107 :
    b3a_08ab_odBoxOk 3
      ⟨431, 447, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_108 :
    b3a_08ab_odBoxOk 3
      ⟨447, 463, 16, 21, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_109 :
    b3a_08ab_odBoxOk 3
      ⟨463, 495, 16, 20, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_110 :
    b3a_08ab_odBoxOk 3
      ⟨495, 527, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_111 :
    b3a_08ab_odBoxOk 3
      ⟨527, 559, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_112 :
    b3a_08ab_odBoxOk 3
      ⟨559, 591, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_113 :
    b3a_08ab_odBoxOk 3
      ⟨591, 623, 16, 12, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_114 :
    b3a_08ab_odBoxOk 3
      ⟨623, 655, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_115 :
    b3a_08ab_odBoxOk 3
      ⟨655, 687, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_116 :
    b3a_08ab_odBoxOk 3
      ⟨687, 719, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_117 :
    b3a_08ab_odBoxOk 3
      ⟨719, 768, 16, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b3a_08ab_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ab_pPos b3a_08ab_pNeg b3a_08ab_pPosCol b3a_08ab_pNegCol
      5170 5184 12495 12510 10000 3
      48 1
      129 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ab_pPos b3a_08ab_pNeg b3a_08ab_pPosCol b3a_08ab_pNegCol
      5170 5184 12495 12510 10000 3
      48 1
      4 1 (b3a_08ab_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_59 <|
  hr
private theorem b3a_08ab_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ab_pPos b3a_08ab_pNeg b3a_08ab_pPosCol b3a_08ab_pNegCol
      5170 5184 12495 12510 10000 3
      48 1
      129 16 b3a_08ab_od3_boxes_c1 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b3a_08ab_od3_117 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b3a_08ab_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b3a_08ab_pPos b3a_08ab_pNeg b3a_08ab_pPosCol b3a_08ab_pNegCol
      5170 5184 12495 12510 10000 3
      48 1
      4 1 b3a_08ab_od3_boxes = true :=
  b3a_08ab_od3_ok_s0 <|
  b3a_08ab_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
