/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07S00Core

/-!
# Mixed Odd Chunk 3 for `[0.516,0.5165]x[1.3975,1.39775]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [3..3]` for `m9t07s_00` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07s_00_od3_0 :
    m9t07s_00_odBoxOk 3
      ⟨128, 129, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_1 :
    m9t07s_00_odBoxOk 3
      ⟨129, 130, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_2 :
    m9t07s_00_odBoxOk 3
      ⟨65, 66, 16, 44, 13, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_3 :
    m9t07s_00_odBoxOk 3
      ⟨66, 67, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_4 :
    m9t07s_00_odBoxOk 3
      ⟨67, 68, 16, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_5 :
    m9t07s_00_odBoxOk 3
      ⟨68, 69, 16, 44, 14, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_6 :
    m9t07s_00_odBoxOk 3
      ⟨138, 139, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_7 :
    m9t07s_00_odBoxOk 3
      ⟨139, 140, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_8 :
    m9t07s_00_odBoxOk 3
      ⟨140, 141, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_9 :
    m9t07s_00_odBoxOk 3
      ⟨141, 142, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_10 :
    m9t07s_00_odBoxOk 3
      ⟨142, 143, 32, 44, 12, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_11 :
    m9t07s_00_odBoxOk 3
      ⟨143, 144, 32, 44, 13, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_12 :
    m9t07s_00_odBoxOk 3
      ⟨288, 289, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_13 :
    m9t07s_00_odBoxOk 3
      ⟨289, 290, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_14 :
    m9t07s_00_odBoxOk 3
      ⟨290, 291, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_15 :
    m9t07s_00_odBoxOk 3
      ⟨291, 292, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_16 :
    m9t07s_00_odBoxOk 3
      ⟨292, 293, 64, 44, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_17 :
    m9t07s_00_odBoxOk 3
      ⟨586, 587, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_18 :
    m9t07s_00_odBoxOk 3
      ⟨587, 588, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_19 :
    m9t07s_00_odBoxOk 3
      ⟨588, 589, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_20 :
    m9t07s_00_odBoxOk 3
      ⟨589, 590, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_21 :
    m9t07s_00_odBoxOk 3
      ⟨590, 591, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_22 :
    m9t07s_00_odBoxOk 3
      ⟨591, 592, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_23 :
    m9t07s_00_odBoxOk 3
      ⟨592, 593, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_24 :
    m9t07s_00_odBoxOk 3
      ⟨593, 594, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_25 :
    m9t07s_00_odBoxOk 3
      ⟨594, 595, 128, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_26 :
    m9t07s_00_odBoxOk 3
      ⟨595, 596, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_27 :
    m9t07s_00_odBoxOk 3
      ⟨596, 597, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_28 :
    m9t07s_00_odBoxOk 3
      ⟨597, 598, 128, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_29 :
    m9t07s_00_odBoxOk 3
      ⟨299, 300, 64, 44, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_30 :
    m9t07s_00_odBoxOk 3
      ⟨300, 301, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_31 :
    m9t07s_00_odBoxOk 3
      ⟨301, 302, 64, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_32 :
    m9t07s_00_odBoxOk 3
      ⟨302, 303, 64, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_33 :
    m9t07s_00_odBoxOk 3
      ⟨303, 304, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_34 :
    m9t07s_00_odBoxOk 3
      ⟨304, 305, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_35 :
    m9t07s_00_odBoxOk 3
      ⟨305, 306, 64, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_36 :
    m9t07s_00_odBoxOk 3
      ⟨153, 154, 32, 44, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_37 :
    m9t07s_00_odBoxOk 3
      ⟨154, 155, 32, 44, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_38 :
    m9t07s_00_odBoxOk 3
      ⟨155, 156, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_39 :
    m9t07s_00_odBoxOk 3
      ⟨156, 157, 32, 44, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_40 :
    m9t07s_00_odBoxOk 3
      ⟨157, 158, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_41 :
    m9t07s_00_odBoxOk 3
      ⟨158, 159, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_42 :
    m9t07s_00_odBoxOk 3
      ⟨159, 160, 32, 44, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_43 :
    m9t07s_00_odBoxOk 3
      ⟨80, 81, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_44 :
    m9t07s_00_odBoxOk 3
      ⟨81, 82, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_45 :
    m9t07s_00_odBoxOk 3
      ⟨82, 83, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_46 :
    m9t07s_00_odBoxOk 3
      ⟨83, 84, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_47 :
    m9t07s_00_odBoxOk 3
      ⟨84, 85, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_48 :
    m9t07s_00_odBoxOk 3
      ⟨85, 86, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_49 :
    m9t07s_00_odBoxOk 3
      ⟨86, 87, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_50 :
    m9t07s_00_odBoxOk 3
      ⟨87, 88, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_51 :
    m9t07s_00_odBoxOk 3
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_52 :
    m9t07s_00_odBoxOk 3
      ⟨89, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_53 :
    m9t07s_00_odBoxOk 3
      ⟨91, 93, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_54 :
    m9t07s_00_odBoxOk 3
      ⟨93, 95, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_55 :
    m9t07s_00_odBoxOk 3
      ⟨95, 97, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_56 :
    m9t07s_00_odBoxOk 3
      ⟨97, 99, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_57 :
    m9t07s_00_odBoxOk 3
      ⟨99, 101, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_58 :
    m9t07s_00_odBoxOk 3
      ⟨101, 103, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_59 :
    m9t07s_00_odBoxOk 3
      ⟨103, 105, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_60 :
    m9t07s_00_odBoxOk 3
      ⟨105, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_61 :
    m9t07s_00_odBoxOk 3
      ⟨107, 109, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_62 :
    m9t07s_00_odBoxOk 3
      ⟨109, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_63 :
    m9t07s_00_odBoxOk 3
      ⟨111, 113, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_64 :
    m9t07s_00_odBoxOk 3
      ⟨113, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_65 :
    m9t07s_00_odBoxOk 3
      ⟨115, 117, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_66 :
    m9t07s_00_odBoxOk 3
      ⟨117, 119, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_67 :
    m9t07s_00_odBoxOk 3
      ⟨119, 121, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_68 :
    m9t07s_00_odBoxOk 3
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_69 :
    m9t07s_00_odBoxOk 3
      ⟨123, 125, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_70 :
    m9t07s_00_odBoxOk 3
      ⟨125, 127, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_71 :
    m9t07s_00_odBoxOk 3
      ⟨127, 129, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_72 :
    m9t07s_00_odBoxOk 3
      ⟨129, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_73 :
    m9t07s_00_odBoxOk 3
      ⟨131, 133, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_74 :
    m9t07s_00_odBoxOk 3
      ⟨133, 135, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_75 :
    m9t07s_00_odBoxOk 3
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_76 :
    m9t07s_00_odBoxOk 3
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_77 :
    m9t07s_00_odBoxOk 3
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_78 :
    m9t07s_00_odBoxOk 3
      ⟨138, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_79 :
    m9t07s_00_odBoxOk 3
      ⟨139, 140, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_80 :
    m9t07s_00_odBoxOk 3
      ⟨140, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_81 :
    m9t07s_00_odBoxOk 3
      ⟨141, 142, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_82 :
    m9t07s_00_odBoxOk 3
      ⟨142, 143, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_83 :
    m9t07s_00_odBoxOk 3
      ⟨143, 144, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_84 :
    m9t07s_00_odBoxOk 3
      ⟨144, 145, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_85 :
    m9t07s_00_odBoxOk 3
      ⟨145, 146, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_86 :
    m9t07s_00_odBoxOk 3
      ⟨146, 147, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_87 :
    m9t07s_00_odBoxOk 3
      ⟨147, 148, 16, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_88 :
    m9t07s_00_odBoxOk 3
      ⟨148, 149, 16, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_89 :
    m9t07s_00_odBoxOk 3
      ⟨298, 299, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_90 :
    m9t07s_00_odBoxOk 3
      ⟨299, 300, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_91 :
    m9t07s_00_odBoxOk 3
      ⟨300, 301, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_92 :
    m9t07s_00_odBoxOk 3
      ⟨301, 302, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_93 :
    m9t07s_00_odBoxOk 3
      ⟨302, 303, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_94 :
    m9t07s_00_odBoxOk 3
      ⟨303, 305, 32, 39, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_95 :
    m9t07s_00_odBoxOk 3
      ⟨305, 307, 32, 39, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_96 :
    m9t07s_00_odBoxOk 3
      ⟨307, 309, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_97 :
    m9t07s_00_odBoxOk 3
      ⟨309, 311, 32, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_98 :
    m9t07s_00_odBoxOk 3
      ⟨311, 313, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_99 :
    m9t07s_00_odBoxOk 3
      ⟨313, 315, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_100 :
    m9t07s_00_odBoxOk 3
      ⟨315, 317, 32, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_101 :
    m9t07s_00_odBoxOk 3
      ⟨317, 319, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_102 :
    m9t07s_00_odBoxOk 3
      ⟨319, 321, 32, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_103 :
    m9t07s_00_odBoxOk 3
      ⟨321, 323, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_104 :
    m9t07s_00_odBoxOk 3
      ⟨323, 325, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_105 :
    m9t07s_00_odBoxOk 3
      ⟨325, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_106 :
    m9t07s_00_odBoxOk 3
      ⟨329, 333, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_107 :
    m9t07s_00_odBoxOk 3
      ⟨333, 337, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_108 :
    m9t07s_00_odBoxOk 3
      ⟨337, 341, 32, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_109 :
    m9t07s_00_odBoxOk 3
      ⟨341, 345, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_110 :
    m9t07s_00_odBoxOk 3
      ⟨345, 349, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_111 :
    m9t07s_00_odBoxOk 3
      ⟨349, 353, 32, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_112 :
    m9t07s_00_odBoxOk 3
      ⟨353, 357, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_113 :
    m9t07s_00_odBoxOk 3
      ⟨357, 361, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_114 :
    m9t07s_00_odBoxOk 3
      ⟨361, 365, 32, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_115 :
    m9t07s_00_odBoxOk 3
      ⟨365, 373, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_116 :
    m9t07s_00_odBoxOk 3
      ⟨373, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_117 :
    m9t07s_00_odBoxOk 3
      ⟨381, 389, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_118 :
    m9t07s_00_odBoxOk 3
      ⟨389, 397, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_119 :
    m9t07s_00_odBoxOk 3
      ⟨397, 405, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_120 :
    m9t07s_00_odBoxOk 3
      ⟨405, 413, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_121 :
    m9t07s_00_odBoxOk 3
      ⟨413, 421, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_122 :
    m9t07s_00_odBoxOk 3
      ⟨421, 429, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_123 :
    m9t07s_00_odBoxOk 3
      ⟨429, 437, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_124 :
    m9t07s_00_odBoxOk 3
      ⟨437, 445, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_125 :
    m9t07s_00_odBoxOk 3
      ⟨445, 453, 32, 35, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_126 :
    m9t07s_00_odBoxOk 3
      ⟨453, 469, 32, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_127 :
    m9t07s_00_odBoxOk 3
      ⟨469, 485, 32, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_128 :
    m9t07s_00_odBoxOk 3
      ⟨485, 501, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_129 :
    m9t07s_00_odBoxOk 3
      ⟨501, 517, 32, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_130 :
    m9t07s_00_odBoxOk 3
      ⟨517, 533, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_131 :
    m9t07s_00_odBoxOk 3
      ⟨533, 549, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_132 :
    m9t07s_00_odBoxOk 3
      ⟨549, 565, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_133 :
    m9t07s_00_odBoxOk 3
      ⟨565, 581, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_134 :
    m9t07s_00_odBoxOk 3
      ⟨581, 597, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_135 :
    m9t07s_00_odBoxOk 3
      ⟨597, 613, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_136 :
    m9t07s_00_odBoxOk 3
      ⟨613, 629, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_137 :
    m9t07s_00_odBoxOk 3
      ⟨629, 645, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_138 :
    m9t07s_00_odBoxOk 3
      ⟨645, 677, 32, 28, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_139 :
    m9t07s_00_odBoxOk 3
      ⟨677, 709, 32, 27, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_140 :
    m9t07s_00_odBoxOk 3
      ⟨709, 741, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_141 :
    m9t07s_00_odBoxOk 3
      ⟨741, 773, 32, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_142 :
    m9t07s_00_odBoxOk 3
      ⟨773, 805, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_143 :
    m9t07s_00_odBoxOk 3
      ⟨805, 837, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_144 :
    m9t07s_00_odBoxOk 3
      ⟨837, 869, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_145 :
    m9t07s_00_odBoxOk 3
      ⟨869, 901, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_146 :
    m9t07s_00_odBoxOk 3
      ⟨901, 933, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_147 :
    m9t07s_00_odBoxOk 3
      ⟨933, 965, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_148 :
    m9t07s_00_odBoxOk 3
      ⟨965, 997, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_149 :
    m9t07s_00_odBoxOk 3
      ⟨997, 1029, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_150 :
    m9t07s_00_odBoxOk 3
      ⟨1029, 1093, 32, 16, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_151 :
    m9t07s_00_odBoxOk 3
      ⟨1093, 1157, 32, 14, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_152 :
    m9t07s_00_odBoxOk 3
      ⟨1157, 1221, 32, 12, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_153 :
    m9t07s_00_odBoxOk 3
      ⟨1221, 1285, 32, 10, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_154 :
    m9t07s_00_odBoxOk 3
      ⟨1285, 1349, 32, 8, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_155 :
    m9t07s_00_odBoxOk 3
      ⟨1349, 1413, 32, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_156 :
    m9t07s_00_odBoxOk 3
      ⟨2826, 2949, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_157 :
    m9t07s_00_odBoxOk 3
      ⟨2949, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07s_00_od3_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      105 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      4 1 (m9t07s_00_od3_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_59 <|
  hr
private theorem m9t07s_00_od3_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      405 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      105 16 (m9t07s_00_od3_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_119 <|
  hr
private theorem m9t07s_00_od3_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      405 32 m9t07s_00_od3_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07s_00_od3_157 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07s_00_od3_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07s_00_pPos m9t07s_00_pNeg m9t07s_00_pPosCol m9t07s_00_pNegCol
      2064 2066 5590 5591 4000 3
      48 1
      4 1 m9t07s_00_od3_boxes = true :=
  m9t07s_00_od3_ok_s0 <|
  m9t07s_00_od3_ok_s1 <|
  m9t07s_00_od3_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
