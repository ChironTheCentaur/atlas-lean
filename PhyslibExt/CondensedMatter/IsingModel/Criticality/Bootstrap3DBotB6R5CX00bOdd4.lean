/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB6R5CX00bCore

/-!
# Mixed Odd Chunk 4 for `[0.517175,0.51735]x[1.3992,1.3993]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b6r5cx_00b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b6r5cx_00b_od4_0 :
    b6r5cx_00b_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_1 :
    b6r5cx_00b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_2 :
    b6r5cx_00b_odBoxOk 4
      ⟨82, 83, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_3 :
    b6r5cx_00b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_4 :
    b6r5cx_00b_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_5 :
    b6r5cx_00b_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_6 :
    b6r5cx_00b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_7 :
    b6r5cx_00b_odBoxOk 4
      ⟨87, 88, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_8 :
    b6r5cx_00b_odBoxOk 4
      ⟨88, 89, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_9 :
    b6r5cx_00b_odBoxOk 4
      ⟨89, 90, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_10 :
    b6r5cx_00b_odBoxOk 4
      ⟨90, 91, 16, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_11 :
    b6r5cx_00b_odBoxOk 4
      ⟨91, 92, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_12 :
    b6r5cx_00b_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_13 :
    b6r5cx_00b_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_14 :
    b6r5cx_00b_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_15 :
    b6r5cx_00b_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_16 :
    b6r5cx_00b_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_17 :
    b6r5cx_00b_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_18 :
    b6r5cx_00b_odBoxOk 4
      ⟨190, 191, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_19 :
    b6r5cx_00b_odBoxOk 4
      ⟨191, 192, 32, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_20 :
    b6r5cx_00b_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_21 :
    b6r5cx_00b_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_22 :
    b6r5cx_00b_odBoxOk 4
      ⟨386, 387, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_23 :
    b6r5cx_00b_odBoxOk 4
      ⟨387, 388, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_24 :
    b6r5cx_00b_odBoxOk 4
      ⟨388, 389, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_25 :
    b6r5cx_00b_odBoxOk 4
      ⟨389, 390, 64, 42, 16, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_26 :
    b6r5cx_00b_odBoxOk 4
      ⟨780, 781, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_27 :
    b6r5cx_00b_odBoxOk 4
      ⟨781, 782, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_28 :
    b6r5cx_00b_odBoxOk 4
      ⟨782, 783, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_29 :
    b6r5cx_00b_odBoxOk 4
      ⟨783, 784, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_30 :
    b6r5cx_00b_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_31 :
    b6r5cx_00b_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_32 :
    b6r5cx_00b_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_33 :
    b6r5cx_00b_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_34 :
    b6r5cx_00b_odBoxOk 4
      ⟨394, 395, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_35 :
    b6r5cx_00b_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_36 :
    b6r5cx_00b_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_37 :
    b6r5cx_00b_odBoxOk 4
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_38 :
    b6r5cx_00b_odBoxOk 4
      ⟨199, 200, 32, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_39 :
    b6r5cx_00b_odBoxOk 4
      ⟨200, 201, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_40 :
    b6r5cx_00b_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_41 :
    b6r5cx_00b_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_42 :
    b6r5cx_00b_odBoxOk 4
      ⟨203, 204, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_43 :
    b6r5cx_00b_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_44 :
    b6r5cx_00b_odBoxOk 4
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_45 :
    b6r5cx_00b_odBoxOk 4
      ⟨103, 104, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_46 :
    b6r5cx_00b_odBoxOk 4
      ⟨104, 105, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_47 :
    b6r5cx_00b_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_48 :
    b6r5cx_00b_odBoxOk 4
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_49 :
    b6r5cx_00b_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_50 :
    b6r5cx_00b_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_51 :
    b6r5cx_00b_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_52 :
    b6r5cx_00b_odBoxOk 4
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_53 :
    b6r5cx_00b_odBoxOk 4
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_54 :
    b6r5cx_00b_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_55 :
    b6r5cx_00b_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_56 :
    b6r5cx_00b_odBoxOk 4
      ⟨57, 58, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_57 :
    b6r5cx_00b_odBoxOk 4
      ⟨58, 59, 8, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_58 :
    b6r5cx_00b_odBoxOk 4
      ⟨59, 60, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_59 :
    b6r5cx_00b_odBoxOk 4
      ⟨60, 61, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_60 :
    b6r5cx_00b_odBoxOk 4
      ⟨61, 62, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_61 :
    b6r5cx_00b_odBoxOk 4
      ⟨62, 63, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_62 :
    b6r5cx_00b_odBoxOk 4
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_63 :
    b6r5cx_00b_odBoxOk 4
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_64 :
    b6r5cx_00b_odBoxOk 4
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_65 :
    b6r5cx_00b_odBoxOk 4
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_66 :
    b6r5cx_00b_odBoxOk 4
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_67 :
    b6r5cx_00b_odBoxOk 4
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_68 :
    b6r5cx_00b_odBoxOk 4
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_69 :
    b6r5cx_00b_odBoxOk 4
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_70 :
    b6r5cx_00b_odBoxOk 4
      ⟨71, 72, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_71 :
    b6r5cx_00b_odBoxOk 4
      ⟨72, 73, 8, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_72 :
    b6r5cx_00b_odBoxOk 4
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_73 :
    b6r5cx_00b_odBoxOk 4
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_74 :
    b6r5cx_00b_odBoxOk 4
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_75 :
    b6r5cx_00b_odBoxOk 4
      ⟨149, 150, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_76 :
    b6r5cx_00b_odBoxOk 4
      ⟨150, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_77 :
    b6r5cx_00b_odBoxOk 4
      ⟨151, 152, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_78 :
    b6r5cx_00b_odBoxOk 4
      ⟨152, 153, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_79 :
    b6r5cx_00b_odBoxOk 4
      ⟨153, 154, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_80 :
    b6r5cx_00b_odBoxOk 4
      ⟨154, 155, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_81 :
    b6r5cx_00b_odBoxOk 4
      ⟨155, 156, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_82 :
    b6r5cx_00b_odBoxOk 4
      ⟨156, 157, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_83 :
    b6r5cx_00b_odBoxOk 4
      ⟨157, 158, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_84 :
    b6r5cx_00b_odBoxOk 4
      ⟨158, 159, 16, 39, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_85 :
    b6r5cx_00b_odBoxOk 4
      ⟨159, 160, 16, 39, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_86 :
    b6r5cx_00b_odBoxOk 4
      ⟨160, 161, 16, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_87 :
    b6r5cx_00b_odBoxOk 4
      ⟨322, 323, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_88 :
    b6r5cx_00b_odBoxOk 4
      ⟨323, 324, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_89 :
    b6r5cx_00b_odBoxOk 4
      ⟨324, 325, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_90 :
    b6r5cx_00b_odBoxOk 4
      ⟨325, 326, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_91 :
    b6r5cx_00b_odBoxOk 4
      ⟨326, 327, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_92 :
    b6r5cx_00b_odBoxOk 4
      ⟨327, 328, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_93 :
    b6r5cx_00b_odBoxOk 4
      ⟨328, 329, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_94 :
    b6r5cx_00b_odBoxOk 4
      ⟨329, 330, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_95 :
    b6r5cx_00b_odBoxOk 4
      ⟨330, 331, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_96 :
    b6r5cx_00b_odBoxOk 4
      ⟨662, 663, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_97 :
    b6r5cx_00b_odBoxOk 4
      ⟨663, 664, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_98 :
    b6r5cx_00b_odBoxOk 4
      ⟨664, 665, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_99 :
    b6r5cx_00b_odBoxOk 4
      ⟨665, 666, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_100 :
    b6r5cx_00b_odBoxOk 4
      ⟨666, 667, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_101 :
    b6r5cx_00b_odBoxOk 4
      ⟨667, 668, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_102 :
    b6r5cx_00b_odBoxOk 4
      ⟨668, 669, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_103 :
    b6r5cx_00b_odBoxOk 4
      ⟨669, 670, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_104 :
    b6r5cx_00b_odBoxOk 4
      ⟨670, 671, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_105 :
    b6r5cx_00b_odBoxOk 4
      ⟨671, 672, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_106 :
    b6r5cx_00b_odBoxOk 4
      ⟨672, 673, 64, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_107 :
    b6r5cx_00b_odBoxOk 4
      ⟨673, 674, 64, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_108 :
    b6r5cx_00b_odBoxOk 4
      ⟨337, 338, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_109 :
    b6r5cx_00b_odBoxOk 4
      ⟨338, 339, 32, 38, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_110 :
    b6r5cx_00b_odBoxOk 4
      ⟨339, 340, 32, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_111 :
    b6r5cx_00b_odBoxOk 4
      ⟨340, 341, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_112 :
    b6r5cx_00b_odBoxOk 4
      ⟨341, 342, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_113 :
    b6r5cx_00b_odBoxOk 4
      ⟨342, 343, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_114 :
    b6r5cx_00b_odBoxOk 4
      ⟨343, 344, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_115 :
    b6r5cx_00b_odBoxOk 4
      ⟨344, 345, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_116 :
    b6r5cx_00b_odBoxOk 4
      ⟨345, 347, 32, 38, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_117 :
    b6r5cx_00b_odBoxOk 4
      ⟨347, 349, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_118 :
    b6r5cx_00b_odBoxOk 4
      ⟨349, 351, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_119 :
    b6r5cx_00b_odBoxOk 4
      ⟨351, 353, 32, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_120 :
    b6r5cx_00b_odBoxOk 4
      ⟨353, 355, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_121 :
    b6r5cx_00b_odBoxOk 4
      ⟨355, 357, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_122 :
    b6r5cx_00b_odBoxOk 4
      ⟨357, 359, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_123 :
    b6r5cx_00b_odBoxOk 4
      ⟨359, 361, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_124 :
    b6r5cx_00b_odBoxOk 4
      ⟨361, 363, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_125 :
    b6r5cx_00b_odBoxOk 4
      ⟨363, 365, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_126 :
    b6r5cx_00b_odBoxOk 4
      ⟨365, 369, 32, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_127 :
    b6r5cx_00b_odBoxOk 4
      ⟨369, 373, 32, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_128 :
    b6r5cx_00b_odBoxOk 4
      ⟨373, 377, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_129 :
    b6r5cx_00b_odBoxOk 4
      ⟨377, 381, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_130 :
    b6r5cx_00b_odBoxOk 4
      ⟨381, 385, 32, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_131 :
    b6r5cx_00b_odBoxOk 4
      ⟨385, 389, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_132 :
    b6r5cx_00b_odBoxOk 4
      ⟨389, 393, 32, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_133 :
    b6r5cx_00b_odBoxOk 4
      ⟨393, 397, 32, 36, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_134 :
    b6r5cx_00b_odBoxOk 4
      ⟨397, 401, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_135 :
    b6r5cx_00b_odBoxOk 4
      ⟨401, 405, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_136 :
    b6r5cx_00b_odBoxOk 4
      ⟨405, 409, 32, 36, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_137 :
    b6r5cx_00b_odBoxOk 4
      ⟨409, 413, 32, 36, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_138 :
    b6r5cx_00b_odBoxOk 4
      ⟨413, 421, 32, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_139 :
    b6r5cx_00b_odBoxOk 4
      ⟨421, 429, 32, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_140 :
    b6r5cx_00b_odBoxOk 4
      ⟨429, 437, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_141 :
    b6r5cx_00b_odBoxOk 4
      ⟨437, 445, 32, 35, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_142 :
    b6r5cx_00b_odBoxOk 4
      ⟨445, 453, 32, 35, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_143 :
    b6r5cx_00b_odBoxOk 4
      ⟨453, 461, 32, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_144 :
    b6r5cx_00b_odBoxOk 4
      ⟨461, 469, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_145 :
    b6r5cx_00b_odBoxOk 4
      ⟨469, 477, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_146 :
    b6r5cx_00b_odBoxOk 4
      ⟨477, 485, 32, 34, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_147 :
    b6r5cx_00b_odBoxOk 4
      ⟨485, 493, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_148 :
    b6r5cx_00b_odBoxOk 4
      ⟨493, 501, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_149 :
    b6r5cx_00b_odBoxOk 4
      ⟨501, 509, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_150 :
    b6r5cx_00b_odBoxOk 4
      ⟨509, 517, 32, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_151 :
    b6r5cx_00b_odBoxOk 4
      ⟨517, 525, 32, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_152 :
    b6r5cx_00b_odBoxOk 4
      ⟨525, 541, 32, 32, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_153 :
    b6r5cx_00b_odBoxOk 4
      ⟨541, 557, 32, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_154 :
    b6r5cx_00b_odBoxOk 4
      ⟨557, 573, 32, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_155 :
    b6r5cx_00b_odBoxOk 4
      ⟨573, 589, 32, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_156 :
    b6r5cx_00b_odBoxOk 4
      ⟨589, 605, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_157 :
    b6r5cx_00b_odBoxOk 4
      ⟨605, 621, 32, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_158 :
    b6r5cx_00b_odBoxOk 4
      ⟨621, 637, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_159 :
    b6r5cx_00b_odBoxOk 4
      ⟨637, 653, 32, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_160 :
    b6r5cx_00b_odBoxOk 4
      ⟨653, 669, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_161 :
    b6r5cx_00b_odBoxOk 4
      ⟨669, 685, 32, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_162 :
    b6r5cx_00b_odBoxOk 4
      ⟨685, 701, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_163 :
    b6r5cx_00b_odBoxOk 4
      ⟨701, 717, 32, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_164 :
    b6r5cx_00b_odBoxOk 4
      ⟨717, 733, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_165 :
    b6r5cx_00b_odBoxOk 4
      ⟨733, 749, 32, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_166 :
    b6r5cx_00b_odBoxOk 4
      ⟨749, 765, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_167 :
    b6r5cx_00b_odBoxOk 4
      ⟨765, 781, 32, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_168 :
    b6r5cx_00b_odBoxOk 4
      ⟨781, 813, 32, 24, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_169 :
    b6r5cx_00b_odBoxOk 4
      ⟨813, 845, 32, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_170 :
    b6r5cx_00b_odBoxOk 4
      ⟨845, 877, 32, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_171 :
    b6r5cx_00b_odBoxOk 4
      ⟨877, 909, 32, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_172 :
    b6r5cx_00b_odBoxOk 4
      ⟨909, 941, 32, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_173 :
    b6r5cx_00b_odBoxOk 4
      ⟨941, 973, 32, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_174 :
    b6r5cx_00b_odBoxOk 4
      ⟨973, 1005, 32, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_175 :
    b6r5cx_00b_odBoxOk 4
      ⟨1005, 1037, 32, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_176 :
    b6r5cx_00b_odBoxOk 4
      ⟨1037, 1069, 32, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_177 :
    b6r5cx_00b_odBoxOk 4
      ⟨1069, 1101, 32, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_178 :
    b6r5cx_00b_odBoxOk 4
      ⟨1101, 1133, 32, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_179 :
    b6r5cx_00b_odBoxOk 4
      ⟨1133, 1165, 32, 13, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_180 :
    b6r5cx_00b_odBoxOk 4
      ⟨1165, 1197, 32, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_181 :
    b6r5cx_00b_odBoxOk 4
      ⟨1197, 1229, 32, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_182 :
    b6r5cx_00b_odBoxOk 4
      ⟨1229, 1261, 32, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_183 :
    b6r5cx_00b_odBoxOk 4
      ⟨1261, 1293, 32, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_184 :
    b6r5cx_00b_odBoxOk 4
      ⟨1293, 1325, 32, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_185 :
    b6r5cx_00b_odBoxOk 4
      ⟨1325, 1357, 32, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_186 :
    b6r5cx_00b_odBoxOk 4
      ⟨1357, 1421, 32, 6, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_187 :
    b6r5cx_00b_odBoxOk 4
      ⟨2842, 2957, 64, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_188 :
    b6r5cx_00b_odBoxOk 4
      ⟨2957, 3072, 64, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b6r5cx_00b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      61 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      5 1 (b6r5cx_00b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_59 <|
  hr
private theorem b6r5cx_00b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      353 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      61 8 (b6r5cx_00b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_119 <|
  hr
private theorem b6r5cx_00b_od4_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      1165 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      353 32 (b6r5cx_00b_od4_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_179 <|
  hr
private theorem b6r5cx_00b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      1165 32 b6r5cx_00b_od4_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_180 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_181 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_182 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_183 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_184 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_185 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_186 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_187 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b6r5cx_00b_od4_188 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b6r5cx_00b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b6r5cx_00b_pPos b6r5cx_00b_pNeg b6r5cx_00b_pPosCol b6r5cx_00b_pNegCol
      20687 20694 55968 55972 40000 4
      48 1
      5 1 b6r5cx_00b_od4_boxes = true :=
  b6r5cx_00b_od4_ok_s0 <|
  b6r5cx_00b_od4_ok_s1 <|
  b6r5cx_00b_od4_ok_s2 <|
  b6r5cx_00b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
