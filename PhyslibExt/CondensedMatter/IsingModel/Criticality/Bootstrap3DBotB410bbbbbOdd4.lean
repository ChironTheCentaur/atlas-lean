/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB410bbbbbCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.374375,1.375]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b4_10bbbbb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b4_10bbbbb_od4_0 :
    b4_10bbbbb_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_1 :
    b4_10bbbbb_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_2 :
    b4_10bbbbb_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_3 :
    b4_10bbbbb_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_4 :
    b4_10bbbbb_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_5 :
    b4_10bbbbb_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_6 :
    b4_10bbbbb_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_7 :
    b4_10bbbbb_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_8 :
    b4_10bbbbb_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_9 :
    b4_10bbbbb_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_10 :
    b4_10bbbbb_odBoxOk 4
      ⟨90, 91, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_11 :
    b4_10bbbbb_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_12 :
    b4_10bbbbb_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_13 :
    b4_10bbbbb_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_14 :
    b4_10bbbbb_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_15 :
    b4_10bbbbb_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_16 :
    b4_10bbbbb_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_17 :
    b4_10bbbbb_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_18 :
    b4_10bbbbb_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_19 :
    b4_10bbbbb_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_20 :
    b4_10bbbbb_odBoxOk 4
      ⟨384, 385, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_21 :
    b4_10bbbbb_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_22 :
    b4_10bbbbb_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_23 :
    b4_10bbbbb_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_24 :
    b4_10bbbbb_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_25 :
    b4_10bbbbb_odBoxOk 4
      ⟨389, 390, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_26 :
    b4_10bbbbb_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_27 :
    b4_10bbbbb_odBoxOk 4
      ⟨781, 782, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_28 :
    b4_10bbbbb_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_29 :
    b4_10bbbbb_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_30 :
    b4_10bbbbb_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_31 :
    b4_10bbbbb_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_32 :
    b4_10bbbbb_odBoxOk 4
      ⟨786, 787, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_33 :
    b4_10bbbbb_odBoxOk 4
      ⟨787, 788, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_34 :
    b4_10bbbbb_odBoxOk 4
      ⟨788, 789, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_35 :
    b4_10bbbbb_odBoxOk 4
      ⟨789, 790, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_36 :
    b4_10bbbbb_odBoxOk 4
      ⟨790, 791, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_37 :
    b4_10bbbbb_odBoxOk 4
      ⟨791, 792, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_38 :
    b4_10bbbbb_odBoxOk 4
      ⟨396, 397, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_39 :
    b4_10bbbbb_odBoxOk 4
      ⟨397, 398, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_40 :
    b4_10bbbbb_odBoxOk 4
      ⟨398, 399, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_41 :
    b4_10bbbbb_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_42 :
    b4_10bbbbb_odBoxOk 4
      ⟨400, 401, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_43 :
    b4_10bbbbb_odBoxOk 4
      ⟨401, 402, 64, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_44 :
    b4_10bbbbb_odBoxOk 4
      ⟨201, 202, 32, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_45 :
    b4_10bbbbb_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_46 :
    b4_10bbbbb_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_47 :
    b4_10bbbbb_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_48 :
    b4_10bbbbb_odBoxOk 4
      ⟨205, 206, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_49 :
    b4_10bbbbb_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_50 :
    b4_10bbbbb_odBoxOk 4
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_51 :
    b4_10bbbbb_odBoxOk 4
      ⟨208, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_52 :
    b4_10bbbbb_odBoxOk 4
      ⟨209, 210, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_53 :
    b4_10bbbbb_odBoxOk 4
      ⟨105, 106, 16, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_54 :
    b4_10bbbbb_odBoxOk 4
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_55 :
    b4_10bbbbb_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_56 :
    b4_10bbbbb_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_57 :
    b4_10bbbbb_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_58 :
    b4_10bbbbb_odBoxOk 4
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_59 :
    b4_10bbbbb_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_60 :
    b4_10bbbbb_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_61 :
    b4_10bbbbb_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_62 :
    b4_10bbbbb_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_63 :
    b4_10bbbbb_odBoxOk 4
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_64 :
    b4_10bbbbb_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_65 :
    b4_10bbbbb_odBoxOk 4
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_66 :
    b4_10bbbbb_odBoxOk 4
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_67 :
    b4_10bbbbb_odBoxOk 4
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_68 :
    b4_10bbbbb_odBoxOk 4
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_69 :
    b4_10bbbbb_odBoxOk 4
      ⟨121, 122, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_70 :
    b4_10bbbbb_odBoxOk 4
      ⟨122, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_71 :
    b4_10bbbbb_odBoxOk 4
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_72 :
    b4_10bbbbb_odBoxOk 4
      ⟨62, 63, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_73 :
    b4_10bbbbb_odBoxOk 4
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_74 :
    b4_10bbbbb_odBoxOk 4
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_75 :
    b4_10bbbbb_odBoxOk 4
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_76 :
    b4_10bbbbb_odBoxOk 4
      ⟨66, 67, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_77 :
    b4_10bbbbb_odBoxOk 4
      ⟨67, 68, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_78 :
    b4_10bbbbb_odBoxOk 4
      ⟨68, 69, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_79 :
    b4_10bbbbb_odBoxOk 4
      ⟨69, 70, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_80 :
    b4_10bbbbb_odBoxOk 4
      ⟨70, 71, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_81 :
    b4_10bbbbb_odBoxOk 4
      ⟨71, 72, 8, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_82 :
    b4_10bbbbb_odBoxOk 4
      ⟨72, 73, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_83 :
    b4_10bbbbb_odBoxOk 4
      ⟨73, 74, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_84 :
    b4_10bbbbb_odBoxOk 4
      ⟨74, 75, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_85 :
    b4_10bbbbb_odBoxOk 4
      ⟨75, 76, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_86 :
    b4_10bbbbb_odBoxOk 4
      ⟨76, 77, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_87 :
    b4_10bbbbb_odBoxOk 4
      ⟨77, 78, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_88 :
    b4_10bbbbb_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_89 :
    b4_10bbbbb_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_90 :
    b4_10bbbbb_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_91 :
    b4_10bbbbb_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_92 :
    b4_10bbbbb_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_93 :
    b4_10bbbbb_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_94 :
    b4_10bbbbb_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_95 :
    b4_10bbbbb_odBoxOk 4
      ⟨85, 86, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_96 :
    b4_10bbbbb_odBoxOk 4
      ⟨86, 87, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_97 :
    b4_10bbbbb_odBoxOk 4
      ⟨87, 88, 8, 38, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_98 :
    b4_10bbbbb_odBoxOk 4
      ⟨88, 89, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_99 :
    b4_10bbbbb_odBoxOk 4
      ⟨89, 90, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_100 :
    b4_10bbbbb_odBoxOk 4
      ⟨90, 91, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_101 :
    b4_10bbbbb_odBoxOk 4
      ⟨91, 92, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_102 :
    b4_10bbbbb_odBoxOk 4
      ⟨92, 93, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_103 :
    b4_10bbbbb_odBoxOk 4
      ⟨93, 94, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_104 :
    b4_10bbbbb_odBoxOk 4
      ⟨94, 95, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_105 :
    b4_10bbbbb_odBoxOk 4
      ⟨95, 96, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_106 :
    b4_10bbbbb_odBoxOk 4
      ⟨48, 49, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_107 :
    b4_10bbbbb_odBoxOk 4
      ⟨49, 50, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_108 :
    b4_10bbbbb_odBoxOk 4
      ⟨50, 51, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_109 :
    b4_10bbbbb_odBoxOk 4
      ⟨51, 52, 4, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_110 :
    b4_10bbbbb_odBoxOk 4
      ⟨52, 53, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_111 :
    b4_10bbbbb_odBoxOk 4
      ⟨53, 54, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_112 :
    b4_10bbbbb_odBoxOk 4
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_113 :
    b4_10bbbbb_odBoxOk 4
      ⟨55, 56, 4, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_114 :
    b4_10bbbbb_odBoxOk 4
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_115 :
    b4_10bbbbb_odBoxOk 4
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_116 :
    b4_10bbbbb_odBoxOk 4
      ⟨58, 59, 4, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_117 :
    b4_10bbbbb_odBoxOk 4
      ⟨59, 60, 4, 34, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_118 :
    b4_10bbbbb_odBoxOk 4
      ⟨60, 61, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_119 :
    b4_10bbbbb_odBoxOk 4
      ⟨61, 62, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_120 :
    b4_10bbbbb_odBoxOk 4
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_121 :
    b4_10bbbbb_odBoxOk 4
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_122 :
    b4_10bbbbb_odBoxOk 4
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_123 :
    b4_10bbbbb_odBoxOk 4
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_124 :
    b4_10bbbbb_odBoxOk 4
      ⟨33, 34, 2, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_125 :
    b4_10bbbbb_odBoxOk 4
      ⟨34, 35, 2, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_126 :
    b4_10bbbbb_odBoxOk 4
      ⟨35, 36, 2, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_127 :
    b4_10bbbbb_odBoxOk 4
      ⟨36, 37, 2, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_128 :
    b4_10bbbbb_odBoxOk 4
      ⟨37, 38, 2, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_129 :
    b4_10bbbbb_odBoxOk 4
      ⟨38, 39, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_130 :
    b4_10bbbbb_odBoxOk 4
      ⟨39, 40, 2, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_131 :
    b4_10bbbbb_odBoxOk 4
      ⟨40, 41, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_132 :
    b4_10bbbbb_odBoxOk 4
      ⟨41, 42, 2, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_133 :
    b4_10bbbbb_odBoxOk 4
      ⟨42, 43, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_134 :
    b4_10bbbbb_odBoxOk 4
      ⟨43, 44, 2, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_135 :
    b4_10bbbbb_odBoxOk 4
      ⟨44, 45, 2, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_136 :
    b4_10bbbbb_odBoxOk 4
      ⟨45, 46, 2, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_137 :
    b4_10bbbbb_odBoxOk 4
      ⟨46, 47, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_138 :
    b4_10bbbbb_odBoxOk 4
      ⟨47, 48, 2, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_139 :
    b4_10bbbbb_odBoxOk 4
      ⟨48, 49, 2, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_140 :
    b4_10bbbbb_odBoxOk 4
      ⟨49, 51, 2, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_141 :
    b4_10bbbbb_odBoxOk 4
      ⟨51, 53, 2, 23, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_142 :
    b4_10bbbbb_odBoxOk 4
      ⟨53, 55, 2, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_143 :
    b4_10bbbbb_odBoxOk 4
      ⟨55, 57, 2, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_144 :
    b4_10bbbbb_odBoxOk 4
      ⟨57, 59, 2, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_145 :
    b4_10bbbbb_odBoxOk 4
      ⟨59, 61, 2, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_146 :
    b4_10bbbbb_odBoxOk 4
      ⟨61, 63, 2, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_147 :
    b4_10bbbbb_odBoxOk 4
      ⟨63, 65, 2, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_148 :
    b4_10bbbbb_odBoxOk 4
      ⟨65, 67, 2, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_149 :
    b4_10bbbbb_odBoxOk 4
      ⟨67, 69, 2, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_150 :
    b4_10bbbbb_odBoxOk 4
      ⟨69, 71, 2, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_151 :
    b4_10bbbbb_odBoxOk 4
      ⟨71, 73, 2, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_152 :
    b4_10bbbbb_odBoxOk 4
      ⟨73, 75, 2, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_153 :
    b4_10bbbbb_odBoxOk 4
      ⟨75, 77, 2, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_154 :
    b4_10bbbbb_odBoxOk 4
      ⟨77, 79, 2, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_155 :
    b4_10bbbbb_odBoxOk 4
      ⟨79, 81, 2, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_156 :
    b4_10bbbbb_odBoxOk 4
      ⟨81, 85, 2, 8, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_157 :
    b4_10bbbbb_odBoxOk 4
      ⟨85, 89, 2, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_158 :
    b4_10bbbbb_odBoxOk 4
      ⟨178, 185, 4, 4, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_159 :
    b4_10bbbbb_odBoxOk 4
      ⟨185, 192, 4, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b4_10bbbbb_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      112 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      5 1 (b4_10bbbbb_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_59 <|
  hr
private theorem b4_10bbbbb_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      62 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      112 16 (b4_10bbbbb_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_119 <|
  hr
private theorem b4_10bbbbb_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      62 4 b4_10bbbbb_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b4_10bbbbb_od4_159 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b4_10bbbbb_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b4_10bbbbb_pPos b4_10bbbbb_pNeg b4_10bbbbb_pPosCol b4_10bbbbb_pNegCol
      20722 20736 54975 55000 40000 4
      48 1
      5 1 b4_10bbbbb_od4_boxes = true :=
  b4_10bbbbb_od4_ok_s0 <|
  b4_10bbbbb_od4_ok_s1 <|
  b4_10bbbbb_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
