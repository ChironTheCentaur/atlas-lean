/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5ART0500bbaCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.5184]x[1.382792,1.383146]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5art5_00bba` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5art5_00bba_od4_0 :
    b5art5_00bba_odBoxOk 4
      ⟨40, 41, 8, 43, 12, 4, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_1 :
    b5art5_00bba_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_2 :
    b5art5_00bba_odBoxOk 4
      ⟨83, 84, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_3 :
    b5art5_00bba_odBoxOk 4
      ⟨84, 85, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_4 :
    b5art5_00bba_odBoxOk 4
      ⟨85, 86, 16, 43, 8, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_5 :
    b5art5_00bba_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_6 :
    b5art5_00bba_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_7 :
    b5art5_00bba_odBoxOk 4
      ⟨88, 89, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_8 :
    b5art5_00bba_odBoxOk 4
      ⟨89, 90, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_9 :
    b5art5_00bba_odBoxOk 4
      ⟨90, 91, 16, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_10 :
    b5art5_00bba_odBoxOk 4
      ⟨91, 92, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_11 :
    b5art5_00bba_odBoxOk 4
      ⟨92, 93, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_12 :
    b5art5_00bba_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_13 :
    b5art5_00bba_odBoxOk 4
      ⟨187, 188, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_14 :
    b5art5_00bba_odBoxOk 4
      ⟨188, 189, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_15 :
    b5art5_00bba_odBoxOk 4
      ⟨189, 190, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_16 :
    b5art5_00bba_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_17 :
    b5art5_00bba_odBoxOk 4
      ⟨191, 192, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_18 :
    b5art5_00bba_odBoxOk 4
      ⟨192, 193, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_19 :
    b5art5_00bba_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_20 :
    b5art5_00bba_odBoxOk 4
      ⟨387, 388, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_21 :
    b5art5_00bba_odBoxOk 4
      ⟨388, 389, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_22 :
    b5art5_00bba_odBoxOk 4
      ⟨389, 390, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_23 :
    b5art5_00bba_odBoxOk 4
      ⟨390, 391, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_24 :
    b5art5_00bba_odBoxOk 4
      ⟨782, 783, 128, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_25 :
    b5art5_00bba_odBoxOk 4
      ⟨783, 784, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_26 :
    b5art5_00bba_odBoxOk 4
      ⟨784, 785, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_27 :
    b5art5_00bba_odBoxOk 4
      ⟨785, 786, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_28 :
    b5art5_00bba_odBoxOk 4
      ⟨786, 787, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_29 :
    b5art5_00bba_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_30 :
    b5art5_00bba_odBoxOk 4
      ⟨394, 395, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_31 :
    b5art5_00bba_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_32 :
    b5art5_00bba_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_33 :
    b5art5_00bba_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_34 :
    b5art5_00bba_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_35 :
    b5art5_00bba_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_36 :
    b5art5_00bba_odBoxOk 4
      ⟨200, 201, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_37 :
    b5art5_00bba_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_38 :
    b5art5_00bba_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_39 :
    b5art5_00bba_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_40 :
    b5art5_00bba_odBoxOk 4
      ⟨204, 205, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_41 :
    b5art5_00bba_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_42 :
    b5art5_00bba_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_43 :
    b5art5_00bba_odBoxOk 4
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_44 :
    b5art5_00bba_odBoxOk 4
      ⟨104, 105, 16, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_45 :
    b5art5_00bba_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_46 :
    b5art5_00bba_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_47 :
    b5art5_00bba_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_48 :
    b5art5_00bba_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_49 :
    b5art5_00bba_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_50 :
    b5art5_00bba_odBoxOk 4
      ⟨110, 111, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_51 :
    b5art5_00bba_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_52 :
    b5art5_00bba_odBoxOk 4
      ⟨112, 113, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_53 :
    b5art5_00bba_odBoxOk 4
      ⟨113, 114, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_54 :
    b5art5_00bba_odBoxOk 4
      ⟨114, 115, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_55 :
    b5art5_00bba_odBoxOk 4
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_56 :
    b5art5_00bba_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_57 :
    b5art5_00bba_odBoxOk 4
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_58 :
    b5art5_00bba_odBoxOk 4
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_59 :
    b5art5_00bba_odBoxOk 4
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_60 :
    b5art5_00bba_odBoxOk 4
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_61 :
    b5art5_00bba_odBoxOk 4
      ⟨121, 122, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_62 :
    b5art5_00bba_odBoxOk 4
      ⟨122, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_63 :
    b5art5_00bba_odBoxOk 4
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_64 :
    b5art5_00bba_odBoxOk 4
      ⟨62, 63, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_65 :
    b5art5_00bba_odBoxOk 4
      ⟨63, 64, 8, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_66 :
    b5art5_00bba_odBoxOk 4
      ⟨64, 65, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_67 :
    b5art5_00bba_odBoxOk 4
      ⟨65, 66, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_68 :
    b5art5_00bba_odBoxOk 4
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_69 :
    b5art5_00bba_odBoxOk 4
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_70 :
    b5art5_00bba_odBoxOk 4
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_71 :
    b5art5_00bba_odBoxOk 4
      ⟨69, 70, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_72 :
    b5art5_00bba_odBoxOk 4
      ⟨70, 71, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_73 :
    b5art5_00bba_odBoxOk 4
      ⟨71, 72, 8, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_74 :
    b5art5_00bba_odBoxOk 4
      ⟨72, 73, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_75 :
    b5art5_00bba_odBoxOk 4
      ⟨73, 74, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_76 :
    b5art5_00bba_odBoxOk 4
      ⟨74, 75, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_77 :
    b5art5_00bba_odBoxOk 4
      ⟨75, 76, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_78 :
    b5art5_00bba_odBoxOk 4
      ⟨76, 77, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_79 :
    b5art5_00bba_odBoxOk 4
      ⟨77, 78, 8, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_80 :
    b5art5_00bba_odBoxOk 4
      ⟨78, 79, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_81 :
    b5art5_00bba_odBoxOk 4
      ⟨79, 80, 8, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_82 :
    b5art5_00bba_odBoxOk 4
      ⟨80, 81, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_83 :
    b5art5_00bba_odBoxOk 4
      ⟨81, 82, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_84 :
    b5art5_00bba_odBoxOk 4
      ⟨82, 83, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_85 :
    b5art5_00bba_odBoxOk 4
      ⟨83, 84, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_86 :
    b5art5_00bba_odBoxOk 4
      ⟨84, 85, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_87 :
    b5art5_00bba_odBoxOk 4
      ⟨85, 86, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_88 :
    b5art5_00bba_odBoxOk 4
      ⟨86, 87, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_89 :
    b5art5_00bba_odBoxOk 4
      ⟨87, 88, 8, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_90 :
    b5art5_00bba_odBoxOk 4
      ⟨88, 89, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_91 :
    b5art5_00bba_odBoxOk 4
      ⟨89, 90, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_92 :
    b5art5_00bba_odBoxOk 4
      ⟨90, 91, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_93 :
    b5art5_00bba_odBoxOk 4
      ⟨91, 92, 8, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_94 :
    b5art5_00bba_odBoxOk 4
      ⟨92, 93, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_95 :
    b5art5_00bba_odBoxOk 4
      ⟨93, 94, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_96 :
    b5art5_00bba_odBoxOk 4
      ⟨94, 95, 8, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_97 :
    b5art5_00bba_odBoxOk 4
      ⟨95, 96, 8, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_98 :
    b5art5_00bba_odBoxOk 4
      ⟨96, 97, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_99 :
    b5art5_00bba_odBoxOk 4
      ⟨97, 98, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_100 :
    b5art5_00bba_odBoxOk 4
      ⟨98, 99, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_101 :
    b5art5_00bba_odBoxOk 4
      ⟨99, 100, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_102 :
    b5art5_00bba_odBoxOk 4
      ⟨100, 101, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_103 :
    b5art5_00bba_odBoxOk 4
      ⟨101, 102, 8, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_104 :
    b5art5_00bba_odBoxOk 4
      ⟨51, 52, 4, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_105 :
    b5art5_00bba_odBoxOk 4
      ⟨52, 53, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_106 :
    b5art5_00bba_odBoxOk 4
      ⟨53, 54, 4, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_107 :
    b5art5_00bba_odBoxOk 4
      ⟨54, 55, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_108 :
    b5art5_00bba_odBoxOk 4
      ⟨55, 56, 4, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_109 :
    b5art5_00bba_odBoxOk 4
      ⟨56, 57, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_110 :
    b5art5_00bba_odBoxOk 4
      ⟨57, 58, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_111 :
    b5art5_00bba_odBoxOk 4
      ⟨58, 59, 4, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_112 :
    b5art5_00bba_odBoxOk 4
      ⟨59, 60, 4, 34, 8, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_113 :
    b5art5_00bba_odBoxOk 4
      ⟨60, 61, 4, 33, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_114 :
    b5art5_00bba_odBoxOk 4
      ⟨61, 62, 4, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_115 :
    b5art5_00bba_odBoxOk 4
      ⟨62, 63, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_116 :
    b5art5_00bba_odBoxOk 4
      ⟨63, 64, 4, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_117 :
    b5art5_00bba_odBoxOk 4
      ⟨64, 65, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_118 :
    b5art5_00bba_odBoxOk 4
      ⟨65, 66, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_119 :
    b5art5_00bba_odBoxOk 4
      ⟨66, 67, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_120 :
    b5art5_00bba_odBoxOk 4
      ⟨67, 68, 4, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_121 :
    b5art5_00bba_odBoxOk 4
      ⟨68, 69, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_122 :
    b5art5_00bba_odBoxOk 4
      ⟨69, 71, 4, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_123 :
    b5art5_00bba_odBoxOk 4
      ⟨71, 73, 4, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_124 :
    b5art5_00bba_odBoxOk 4
      ⟨73, 75, 4, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_125 :
    b5art5_00bba_odBoxOk 4
      ⟨75, 77, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_126 :
    b5art5_00bba_odBoxOk 4
      ⟨77, 79, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_127 :
    b5art5_00bba_odBoxOk 4
      ⟨79, 81, 4, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_128 :
    b5art5_00bba_odBoxOk 4
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_129 :
    b5art5_00bba_odBoxOk 4
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_130 :
    b5art5_00bba_odBoxOk 4
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_131 :
    b5art5_00bba_odBoxOk 4
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_132 :
    b5art5_00bba_odBoxOk 4
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_133 :
    b5art5_00bba_odBoxOk 4
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_134 :
    b5art5_00bba_odBoxOk 4
      ⟨93, 95, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_135 :
    b5art5_00bba_odBoxOk 4
      ⟨95, 97, 4, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_136 :
    b5art5_00bba_odBoxOk 4
      ⟨97, 99, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_137 :
    b5art5_00bba_odBoxOk 4
      ⟨99, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_138 :
    b5art5_00bba_odBoxOk 4
      ⟨101, 103, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_139 :
    b5art5_00bba_odBoxOk 4
      ⟨103, 107, 4, 23, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_140 :
    b5art5_00bba_odBoxOk 4
      ⟨107, 111, 4, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_141 :
    b5art5_00bba_odBoxOk 4
      ⟨111, 115, 4, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_142 :
    b5art5_00bba_odBoxOk 4
      ⟨115, 119, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_143 :
    b5art5_00bba_odBoxOk 4
      ⟨119, 123, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_144 :
    b5art5_00bba_odBoxOk 4
      ⟨123, 127, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_145 :
    b5art5_00bba_odBoxOk 4
      ⟨127, 131, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_146 :
    b5art5_00bba_odBoxOk 4
      ⟨131, 135, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_147 :
    b5art5_00bba_odBoxOk 4
      ⟨135, 139, 4, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_148 :
    b5art5_00bba_odBoxOk 4
      ⟨139, 143, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_149 :
    b5art5_00bba_odBoxOk 4
      ⟨143, 147, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_150 :
    b5art5_00bba_odBoxOk 4
      ⟨147, 151, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_151 :
    b5art5_00bba_odBoxOk 4
      ⟨151, 155, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_152 :
    b5art5_00bba_odBoxOk 4
      ⟨155, 159, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_153 :
    b5art5_00bba_odBoxOk 4
      ⟨159, 163, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_154 :
    b5art5_00bba_odBoxOk 4
      ⟨163, 167, 4, 8, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_155 :
    b5art5_00bba_odBoxOk 4
      ⟨167, 171, 4, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_156 :
    b5art5_00bba_odBoxOk 4
      ⟨171, 179, 4, 6, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_157 :
    b5art5_00bba_odBoxOk 4
      ⟨358, 371, 8, 4, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_158 :
    b5art5_00bba_odBoxOk 4
      ⟨371, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5art5_00bba_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      120 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      5 1 (b5art5_00bba_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_59 <|
  hr
private theorem b5art5_00bba_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      67 4 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      120 16 (b5art5_00bba_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_119 <|
  hr
private theorem b5art5_00bba_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      67 4 b5art5_00bba_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5art5_00bba_od4_158 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5art5_00bba_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5art5_00bba_pPos b5art5_00bba_pNeg b5art5_00bba_pPosCol b5art5_00bba_pNegCol
      124332 124416 331870 331955 240000 4
      48 1
      5 1 b5art5_00bba_od4_boxes = true :=
  b5art5_00bba_od4_ok_s0 <|
  b5art5_00bba_od4_ok_s1 <|
  b5art5_00bba_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
