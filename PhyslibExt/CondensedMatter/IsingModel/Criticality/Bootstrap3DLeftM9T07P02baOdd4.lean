/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9T07P02baCore

/-!
# Mixed Odd Chunk 4 for `[0.5165,0.51675]x[1.3965,1.397]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m9t07p_02ba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9t07p_02ba_od4_0 :
    m9t07p_02ba_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_1 :
    m9t07p_02ba_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_2 :
    m9t07p_02ba_odBoxOk 4
      ⟨41, 42, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_3 :
    m9t07p_02ba_odBoxOk 4
      ⟨42, 43, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_4 :
    m9t07p_02ba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_5 :
    m9t07p_02ba_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_6 :
    m9t07p_02ba_odBoxOk 4
      ⟨88, 89, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_7 :
    m9t07p_02ba_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_8 :
    m9t07p_02ba_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_9 :
    m9t07p_02ba_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_10 :
    m9t07p_02ba_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_11 :
    m9t07p_02ba_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_12 :
    m9t07p_02ba_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_13 :
    m9t07p_02ba_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_14 :
    m9t07p_02ba_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_15 :
    m9t07p_02ba_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_16 :
    m9t07p_02ba_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_17 :
    m9t07p_02ba_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_18 :
    m9t07p_02ba_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_19 :
    m9t07p_02ba_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_20 :
    m9t07p_02ba_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_21 :
    m9t07p_02ba_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_22 :
    m9t07p_02ba_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_23 :
    m9t07p_02ba_odBoxOk 4
      ⟨389, 390, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_24 :
    m9t07p_02ba_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_25 :
    m9t07p_02ba_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_26 :
    m9t07p_02ba_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_27 :
    m9t07p_02ba_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_28 :
    m9t07p_02ba_odBoxOk 4
      ⟨784, 785, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_29 :
    m9t07p_02ba_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_30 :
    m9t07p_02ba_odBoxOk 4
      ⟨393, 394, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_31 :
    m9t07p_02ba_odBoxOk 4
      ⟨394, 395, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_32 :
    m9t07p_02ba_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_33 :
    m9t07p_02ba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_34 :
    m9t07p_02ba_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_35 :
    m9t07p_02ba_odBoxOk 4
      ⟨199, 200, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_36 :
    m9t07p_02ba_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_37 :
    m9t07p_02ba_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_38 :
    m9t07p_02ba_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_39 :
    m9t07p_02ba_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_40 :
    m9t07p_02ba_odBoxOk 4
      ⟨102, 103, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_41 :
    m9t07p_02ba_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_42 :
    m9t07p_02ba_odBoxOk 4
      ⟨104, 105, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_43 :
    m9t07p_02ba_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_44 :
    m9t07p_02ba_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_45 :
    m9t07p_02ba_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_46 :
    m9t07p_02ba_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_47 :
    m9t07p_02ba_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_48 :
    m9t07p_02ba_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_49 :
    m9t07p_02ba_odBoxOk 4
      ⟨111, 113, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_50 :
    m9t07p_02ba_odBoxOk 4
      ⟨113, 115, 16, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_51 :
    m9t07p_02ba_odBoxOk 4
      ⟨115, 117, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_52 :
    m9t07p_02ba_odBoxOk 4
      ⟨117, 119, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_53 :
    m9t07p_02ba_odBoxOk 4
      ⟨119, 121, 16, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_54 :
    m9t07p_02ba_odBoxOk 4
      ⟨121, 123, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_55 :
    m9t07p_02ba_odBoxOk 4
      ⟨123, 125, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_56 :
    m9t07p_02ba_odBoxOk 4
      ⟨125, 127, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_57 :
    m9t07p_02ba_odBoxOk 4
      ⟨127, 129, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_58 :
    m9t07p_02ba_odBoxOk 4
      ⟨129, 131, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_59 :
    m9t07p_02ba_odBoxOk 4
      ⟨131, 133, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_60 :
    m9t07p_02ba_odBoxOk 4
      ⟨133, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_61 :
    m9t07p_02ba_odBoxOk 4
      ⟨135, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_62 :
    m9t07p_02ba_odBoxOk 4
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_63 :
    m9t07p_02ba_odBoxOk 4
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_64 :
    m9t07p_02ba_odBoxOk 4
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_65 :
    m9t07p_02ba_odBoxOk 4
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_66 :
    m9t07p_02ba_odBoxOk 4
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_67 :
    m9t07p_02ba_odBoxOk 4
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_68 :
    m9t07p_02ba_odBoxOk 4
      ⟨149, 151, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_69 :
    m9t07p_02ba_odBoxOk 4
      ⟨151, 153, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_70 :
    m9t07p_02ba_odBoxOk 4
      ⟨153, 155, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_71 :
    m9t07p_02ba_odBoxOk 4
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_72 :
    m9t07p_02ba_odBoxOk 4
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_73 :
    m9t07p_02ba_odBoxOk 4
      ⟨157, 158, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_74 :
    m9t07p_02ba_odBoxOk 4
      ⟨158, 159, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_75 :
    m9t07p_02ba_odBoxOk 4
      ⟨159, 160, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_76 :
    m9t07p_02ba_odBoxOk 4
      ⟨160, 161, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_77 :
    m9t07p_02ba_odBoxOk 4
      ⟨161, 162, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_78 :
    m9t07p_02ba_odBoxOk 4
      ⟨162, 163, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_79 :
    m9t07p_02ba_odBoxOk 4
      ⟨163, 164, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_80 :
    m9t07p_02ba_odBoxOk 4
      ⟨164, 165, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_81 :
    m9t07p_02ba_odBoxOk 4
      ⟨165, 166, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_82 :
    m9t07p_02ba_odBoxOk 4
      ⟨166, 167, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_83 :
    m9t07p_02ba_odBoxOk 4
      ⟨334, 335, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_84 :
    m9t07p_02ba_odBoxOk 4
      ⟨335, 336, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_85 :
    m9t07p_02ba_odBoxOk 4
      ⟨336, 337, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_86 :
    m9t07p_02ba_odBoxOk 4
      ⟨337, 338, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_87 :
    m9t07p_02ba_odBoxOk 4
      ⟨338, 339, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_88 :
    m9t07p_02ba_odBoxOk 4
      ⟨339, 340, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_89 :
    m9t07p_02ba_odBoxOk 4
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_90 :
    m9t07p_02ba_odBoxOk 4
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_91 :
    m9t07p_02ba_odBoxOk 4
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_92 :
    m9t07p_02ba_odBoxOk 4
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_93 :
    m9t07p_02ba_odBoxOk 4
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_94 :
    m9t07p_02ba_odBoxOk 4
      ⟨345, 346, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_95 :
    m9t07p_02ba_odBoxOk 4
      ⟨346, 347, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_96 :
    m9t07p_02ba_odBoxOk 4
      ⟨347, 348, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_97 :
    m9t07p_02ba_odBoxOk 4
      ⟨348, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_98 :
    m9t07p_02ba_odBoxOk 4
      ⟨349, 351, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_99 :
    m9t07p_02ba_odBoxOk 4
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_100 :
    m9t07p_02ba_odBoxOk 4
      ⟨353, 355, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_101 :
    m9t07p_02ba_odBoxOk 4
      ⟨355, 357, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_102 :
    m9t07p_02ba_odBoxOk 4
      ⟨357, 359, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_103 :
    m9t07p_02ba_odBoxOk 4
      ⟨359, 361, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_104 :
    m9t07p_02ba_odBoxOk 4
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_105 :
    m9t07p_02ba_odBoxOk 4
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_106 :
    m9t07p_02ba_odBoxOk 4
      ⟨365, 367, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_107 :
    m9t07p_02ba_odBoxOk 4
      ⟨367, 371, 32, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_108 :
    m9t07p_02ba_odBoxOk 4
      ⟨371, 375, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_109 :
    m9t07p_02ba_odBoxOk 4
      ⟨375, 379, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_110 :
    m9t07p_02ba_odBoxOk 4
      ⟨379, 383, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_111 :
    m9t07p_02ba_odBoxOk 4
      ⟨383, 387, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_112 :
    m9t07p_02ba_odBoxOk 4
      ⟨387, 391, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_113 :
    m9t07p_02ba_odBoxOk 4
      ⟨391, 395, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_114 :
    m9t07p_02ba_odBoxOk 4
      ⟨395, 399, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_115 :
    m9t07p_02ba_odBoxOk 4
      ⟨399, 403, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_116 :
    m9t07p_02ba_odBoxOk 4
      ⟨403, 407, 32, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_117 :
    m9t07p_02ba_odBoxOk 4
      ⟨407, 415, 32, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_118 :
    m9t07p_02ba_odBoxOk 4
      ⟨415, 423, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_119 :
    m9t07p_02ba_odBoxOk 4
      ⟨423, 431, 32, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_120 :
    m9t07p_02ba_odBoxOk 4
      ⟨431, 439, 32, 35, 8, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_121 :
    m9t07p_02ba_odBoxOk 4
      ⟨439, 447, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_122 :
    m9t07p_02ba_odBoxOk 4
      ⟨447, 455, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_123 :
    m9t07p_02ba_odBoxOk 4
      ⟨455, 463, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_124 :
    m9t07p_02ba_odBoxOk 4
      ⟨463, 471, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_125 :
    m9t07p_02ba_odBoxOk 4
      ⟨471, 479, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_126 :
    m9t07p_02ba_odBoxOk 4
      ⟨479, 487, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_127 :
    m9t07p_02ba_odBoxOk 4
      ⟨487, 495, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_128 :
    m9t07p_02ba_odBoxOk 4
      ⟨495, 511, 32, 33, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_129 :
    m9t07p_02ba_odBoxOk 4
      ⟨511, 527, 32, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_130 :
    m9t07p_02ba_odBoxOk 4
      ⟨527, 543, 32, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_131 :
    m9t07p_02ba_odBoxOk 4
      ⟨543, 559, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_132 :
    m9t07p_02ba_odBoxOk 4
      ⟨559, 575, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_133 :
    m9t07p_02ba_odBoxOk 4
      ⟨575, 591, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_134 :
    m9t07p_02ba_odBoxOk 4
      ⟨591, 607, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_135 :
    m9t07p_02ba_odBoxOk 4
      ⟨607, 623, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_136 :
    m9t07p_02ba_odBoxOk 4
      ⟨623, 639, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_137 :
    m9t07p_02ba_odBoxOk 4
      ⟨639, 655, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_138 :
    m9t07p_02ba_odBoxOk 4
      ⟨655, 671, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_139 :
    m9t07p_02ba_odBoxOk 4
      ⟨671, 687, 32, 28, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_140 :
    m9t07p_02ba_odBoxOk 4
      ⟨687, 703, 32, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_141 :
    m9t07p_02ba_odBoxOk 4
      ⟨703, 735, 32, 27, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_142 :
    m9t07p_02ba_odBoxOk 4
      ⟨735, 767, 32, 26, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_143 :
    m9t07p_02ba_odBoxOk 4
      ⟨767, 799, 32, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_144 :
    m9t07p_02ba_odBoxOk 4
      ⟨799, 831, 32, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_145 :
    m9t07p_02ba_odBoxOk 4
      ⟨831, 863, 32, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_146 :
    m9t07p_02ba_odBoxOk 4
      ⟨863, 895, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_147 :
    m9t07p_02ba_odBoxOk 4
      ⟨895, 927, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_148 :
    m9t07p_02ba_odBoxOk 4
      ⟨927, 959, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_149 :
    m9t07p_02ba_odBoxOk 4
      ⟨959, 991, 32, 19, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_150 :
    m9t07p_02ba_odBoxOk 4
      ⟨991, 1023, 32, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_151 :
    m9t07p_02ba_odBoxOk 4
      ⟨1023, 1055, 32, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_152 :
    m9t07p_02ba_odBoxOk 4
      ⟨1055, 1087, 32, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_153 :
    m9t07p_02ba_odBoxOk 4
      ⟨1087, 1119, 32, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_154 :
    m9t07p_02ba_odBoxOk 4
      ⟨1119, 1151, 32, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_155 :
    m9t07p_02ba_odBoxOk 4
      ⟨1151, 1215, 32, 13, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_156 :
    m9t07p_02ba_odBoxOk 4
      ⟨1215, 1279, 32, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_157 :
    m9t07p_02ba_odBoxOk 4
      ⟨1279, 1343, 32, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_158 :
    m9t07p_02ba_odBoxOk 4
      ⟨1343, 1407, 32, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_159 :
    m9t07p_02ba_odBoxOk 4
      ⟨1407, 1471, 32, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_160 :
    m9t07p_02ba_odBoxOk 4
      ⟨1471, 1536, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9t07p_02ba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      133 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      5 1 (m9t07p_02ba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_59 <|
  hr
private theorem m9t07p_02ba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      431 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      133 16 (m9t07p_02ba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_119 <|
  hr
private theorem m9t07p_02ba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      431 32 m9t07p_02ba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9t07p_02ba_od4_160 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9t07p_02ba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9t07p_02ba_pPos m9t07p_02ba_pNeg m9t07p_02ba_pPosCol m9t07p_02ba_pNegCol
      2066 2067 5586 5588 4000 4
      48 1
      5 1 m9t07p_02ba_od4_boxes = true :=
  m9t07p_02ba_od4_ok_s0 <|
  m9t07p_02ba_od4_ok_s1 <|
  m9t07p_02ba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
