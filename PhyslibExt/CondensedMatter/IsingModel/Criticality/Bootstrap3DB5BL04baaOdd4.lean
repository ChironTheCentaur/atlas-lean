/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DB5BL04baaCore

/-!
# Mixed Odd Chunk 4 for `[0.51805,0.518225]x[1.3835,1.383969]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `b5bl_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5bl_04baa_od4_0 :
    b5bl_04baa_odBoxOk 4
      ⟨80, 81, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_1 :
    b5bl_04baa_odBoxOk 4
      ⟨81, 82, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_2 :
    b5bl_04baa_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_3 :
    b5bl_04baa_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_4 :
    b5bl_04baa_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_5 :
    b5bl_04baa_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_6 :
    b5bl_04baa_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_7 :
    b5bl_04baa_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_8 :
    b5bl_04baa_odBoxOk 4
      ⟨88, 89, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_9 :
    b5bl_04baa_odBoxOk 4
      ⟨89, 90, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_10 :
    b5bl_04baa_odBoxOk 4
      ⟨90, 91, 16, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_11 :
    b5bl_04baa_odBoxOk 4
      ⟨91, 92, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_12 :
    b5bl_04baa_odBoxOk 4
      ⟨184, 185, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_13 :
    b5bl_04baa_odBoxOk 4
      ⟨185, 186, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_14 :
    b5bl_04baa_odBoxOk 4
      ⟨186, 187, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_15 :
    b5bl_04baa_odBoxOk 4
      ⟨187, 188, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_16 :
    b5bl_04baa_odBoxOk 4
      ⟨188, 189, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_17 :
    b5bl_04baa_odBoxOk 4
      ⟨189, 190, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_18 :
    b5bl_04baa_odBoxOk 4
      ⟨190, 191, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_19 :
    b5bl_04baa_odBoxOk 4
      ⟨191, 192, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_20 :
    b5bl_04baa_odBoxOk 4
      ⟨384, 385, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_21 :
    b5bl_04baa_odBoxOk 4
      ⟨385, 386, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_22 :
    b5bl_04baa_odBoxOk 4
      ⟨386, 387, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_23 :
    b5bl_04baa_odBoxOk 4
      ⟨387, 388, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_24 :
    b5bl_04baa_odBoxOk 4
      ⟨388, 389, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_25 :
    b5bl_04baa_odBoxOk 4
      ⟨389, 390, 64, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_26 :
    b5bl_04baa_odBoxOk 4
      ⟨780, 781, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_27 :
    b5bl_04baa_odBoxOk 4
      ⟨781, 782, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_28 :
    b5bl_04baa_odBoxOk 4
      ⟨782, 783, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_29 :
    b5bl_04baa_odBoxOk 4
      ⟨783, 784, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_30 :
    b5bl_04baa_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_31 :
    b5bl_04baa_odBoxOk 4
      ⟨785, 786, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_32 :
    b5bl_04baa_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_33 :
    b5bl_04baa_odBoxOk 4
      ⟨787, 788, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_34 :
    b5bl_04baa_odBoxOk 4
      ⟨788, 789, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_35 :
    b5bl_04baa_odBoxOk 4
      ⟨789, 790, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_36 :
    b5bl_04baa_odBoxOk 4
      ⟨395, 396, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_37 :
    b5bl_04baa_odBoxOk 4
      ⟨396, 397, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_38 :
    b5bl_04baa_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_39 :
    b5bl_04baa_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_40 :
    b5bl_04baa_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_41 :
    b5bl_04baa_odBoxOk 4
      ⟨200, 201, 32, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_42 :
    b5bl_04baa_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_43 :
    b5bl_04baa_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_44 :
    b5bl_04baa_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_45 :
    b5bl_04baa_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_46 :
    b5bl_04baa_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_47 :
    b5bl_04baa_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_48 :
    b5bl_04baa_odBoxOk 4
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_49 :
    b5bl_04baa_odBoxOk 4
      ⟨104, 105, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_50 :
    b5bl_04baa_odBoxOk 4
      ⟨105, 106, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_51 :
    b5bl_04baa_odBoxOk 4
      ⟨106, 107, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_52 :
    b5bl_04baa_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_53 :
    b5bl_04baa_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_54 :
    b5bl_04baa_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_55 :
    b5bl_04baa_odBoxOk 4
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_56 :
    b5bl_04baa_odBoxOk 4
      ⟨111, 112, 16, 42, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_57 :
    b5bl_04baa_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_58 :
    b5bl_04baa_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_59 :
    b5bl_04baa_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_60 :
    b5bl_04baa_odBoxOk 4
      ⟨115, 116, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_61 :
    b5bl_04baa_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_62 :
    b5bl_04baa_odBoxOk 4
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_63 :
    b5bl_04baa_odBoxOk 4
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_64 :
    b5bl_04baa_odBoxOk 4
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_65 :
    b5bl_04baa_odBoxOk 4
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_66 :
    b5bl_04baa_odBoxOk 4
      ⟨121, 122, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_67 :
    b5bl_04baa_odBoxOk 4
      ⟨122, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_68 :
    b5bl_04baa_odBoxOk 4
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_69 :
    b5bl_04baa_odBoxOk 4
      ⟨124, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_70 :
    b5bl_04baa_odBoxOk 4
      ⟨125, 126, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_71 :
    b5bl_04baa_odBoxOk 4
      ⟨63, 64, 8, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_72 :
    b5bl_04baa_odBoxOk 4
      ⟨64, 65, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_73 :
    b5bl_04baa_odBoxOk 4
      ⟨65, 66, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_74 :
    b5bl_04baa_odBoxOk 4
      ⟨66, 67, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_75 :
    b5bl_04baa_odBoxOk 4
      ⟨67, 68, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_76 :
    b5bl_04baa_odBoxOk 4
      ⟨68, 69, 8, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_77 :
    b5bl_04baa_odBoxOk 4
      ⟨69, 70, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_78 :
    b5bl_04baa_odBoxOk 4
      ⟨70, 71, 8, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_79 :
    b5bl_04baa_odBoxOk 4
      ⟨71, 72, 8, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_80 :
    b5bl_04baa_odBoxOk 4
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_81 :
    b5bl_04baa_odBoxOk 4
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_82 :
    b5bl_04baa_odBoxOk 4
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_83 :
    b5bl_04baa_odBoxOk 4
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_84 :
    b5bl_04baa_odBoxOk 4
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_85 :
    b5bl_04baa_odBoxOk 4
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_86 :
    b5bl_04baa_odBoxOk 4
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_87 :
    b5bl_04baa_odBoxOk 4
      ⟨151, 152, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_88 :
    b5bl_04baa_odBoxOk 4
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_89 :
    b5bl_04baa_odBoxOk 4
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_90 :
    b5bl_04baa_odBoxOk 4
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_91 :
    b5bl_04baa_odBoxOk 4
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_92 :
    b5bl_04baa_odBoxOk 4
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_93 :
    b5bl_04baa_odBoxOk 4
      ⟨157, 158, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_94 :
    b5bl_04baa_odBoxOk 4
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_95 :
    b5bl_04baa_odBoxOk 4
      ⟨159, 160, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_96 :
    b5bl_04baa_odBoxOk 4
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_97 :
    b5bl_04baa_odBoxOk 4
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_98 :
    b5bl_04baa_odBoxOk 4
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_99 :
    b5bl_04baa_odBoxOk 4
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_100 :
    b5bl_04baa_odBoxOk 4
      ⟨164, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_101 :
    b5bl_04baa_odBoxOk 4
      ⟨165, 167, 16, 38, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_102 :
    b5bl_04baa_odBoxOk 4
      ⟨167, 169, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_103 :
    b5bl_04baa_odBoxOk 4
      ⟨169, 171, 16, 38, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_104 :
    b5bl_04baa_odBoxOk 4
      ⟨171, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_105 :
    b5bl_04baa_odBoxOk 4
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_106 :
    b5bl_04baa_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_107 :
    b5bl_04baa_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_108 :
    b5bl_04baa_odBoxOk 4
      ⟨179, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_109 :
    b5bl_04baa_odBoxOk 4
      ⟨181, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_110 :
    b5bl_04baa_odBoxOk 4
      ⟨183, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_111 :
    b5bl_04baa_odBoxOk 4
      ⟨185, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_112 :
    b5bl_04baa_odBoxOk 4
      ⟨187, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_113 :
    b5bl_04baa_odBoxOk 4
      ⟨189, 191, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_114 :
    b5bl_04baa_odBoxOk 4
      ⟨191, 193, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_115 :
    b5bl_04baa_odBoxOk 4
      ⟨193, 195, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_116 :
    b5bl_04baa_odBoxOk 4
      ⟨195, 197, 16, 36, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_117 :
    b5bl_04baa_odBoxOk 4
      ⟨197, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_118 :
    b5bl_04baa_odBoxOk 4
      ⟨199, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_119 :
    b5bl_04baa_odBoxOk 4
      ⟨201, 203, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_120 :
    b5bl_04baa_odBoxOk 4
      ⟨203, 205, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_121 :
    b5bl_04baa_odBoxOk 4
      ⟨205, 207, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_122 :
    b5bl_04baa_odBoxOk 4
      ⟨207, 211, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_123 :
    b5bl_04baa_odBoxOk 4
      ⟨211, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_124 :
    b5bl_04baa_odBoxOk 4
      ⟨215, 219, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_125 :
    b5bl_04baa_odBoxOk 4
      ⟨219, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_126 :
    b5bl_04baa_odBoxOk 4
      ⟨223, 227, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_127 :
    b5bl_04baa_odBoxOk 4
      ⟨227, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_128 :
    b5bl_04baa_odBoxOk 4
      ⟨231, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_129 :
    b5bl_04baa_odBoxOk 4
      ⟨235, 239, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_130 :
    b5bl_04baa_odBoxOk 4
      ⟨239, 243, 16, 34, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_131 :
    b5bl_04baa_odBoxOk 4
      ⟨243, 247, 16, 33, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_132 :
    b5bl_04baa_odBoxOk 4
      ⟨247, 251, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_133 :
    b5bl_04baa_odBoxOk 4
      ⟨251, 255, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_134 :
    b5bl_04baa_odBoxOk 4
      ⟨255, 259, 16, 33, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_135 :
    b5bl_04baa_odBoxOk 4
      ⟨259, 263, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_136 :
    b5bl_04baa_odBoxOk 4
      ⟨263, 267, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_137 :
    b5bl_04baa_odBoxOk 4
      ⟨267, 271, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_138 :
    b5bl_04baa_odBoxOk 4
      ⟨271, 275, 16, 32, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_139 :
    b5bl_04baa_odBoxOk 4
      ⟨275, 283, 16, 31, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_140 :
    b5bl_04baa_odBoxOk 4
      ⟨283, 291, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_141 :
    b5bl_04baa_odBoxOk 4
      ⟨291, 299, 16, 30, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_142 :
    b5bl_04baa_odBoxOk 4
      ⟨299, 307, 16, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_143 :
    b5bl_04baa_odBoxOk 4
      ⟨307, 315, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_144 :
    b5bl_04baa_odBoxOk 4
      ⟨315, 323, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_145 :
    b5bl_04baa_odBoxOk 4
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_146 :
    b5bl_04baa_odBoxOk 4
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_147 :
    b5bl_04baa_odBoxOk 4
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_148 :
    b5bl_04baa_odBoxOk 4
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_149 :
    b5bl_04baa_odBoxOk 4
      ⟨355, 363, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_150 :
    b5bl_04baa_odBoxOk 4
      ⟨363, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_151 :
    b5bl_04baa_odBoxOk 4
      ⟨371, 379, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_152 :
    b5bl_04baa_odBoxOk 4
      ⟨379, 387, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_153 :
    b5bl_04baa_odBoxOk 4
      ⟨387, 395, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_154 :
    b5bl_04baa_odBoxOk 4
      ⟨395, 403, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_155 :
    b5bl_04baa_odBoxOk 4
      ⟨403, 411, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_156 :
    b5bl_04baa_odBoxOk 4
      ⟨411, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_157 :
    b5bl_04baa_odBoxOk 4
      ⟨419, 435, 16, 22, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_158 :
    b5bl_04baa_odBoxOk 4
      ⟨435, 451, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_159 :
    b5bl_04baa_odBoxOk 4
      ⟨451, 467, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_160 :
    b5bl_04baa_odBoxOk 4
      ⟨467, 483, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_161 :
    b5bl_04baa_odBoxOk 4
      ⟨483, 499, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_162 :
    b5bl_04baa_odBoxOk 4
      ⟨499, 515, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_163 :
    b5bl_04baa_odBoxOk 4
      ⟨515, 531, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_164 :
    b5bl_04baa_odBoxOk 4
      ⟨531, 547, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_165 :
    b5bl_04baa_odBoxOk 4
      ⟨547, 563, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_166 :
    b5bl_04baa_odBoxOk 4
      ⟨563, 579, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_167 :
    b5bl_04baa_odBoxOk 4
      ⟨579, 595, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_168 :
    b5bl_04baa_odBoxOk 4
      ⟨595, 611, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_169 :
    b5bl_04baa_odBoxOk 4
      ⟨611, 627, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_170 :
    b5bl_04baa_odBoxOk 4
      ⟨627, 643, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_171 :
    b5bl_04baa_odBoxOk 4
      ⟨643, 659, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_172 :
    b5bl_04baa_odBoxOk 4
      ⟨659, 675, 16, 7, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_173 :
    b5bl_04baa_odBoxOk 4
      ⟨675, 691, 16, 6, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_174 :
    b5bl_04baa_odBoxOk 4
      ⟨691, 723, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_175 :
    b5bl_04baa_odBoxOk 4
      ⟨1446, 1491, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_176 :
    b5bl_04baa_odBoxOk 4
      ⟨1491, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5bl_04baa_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      115 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      5 1 (b5bl_04baa_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_59 <|
  hr
private theorem b5bl_04baa_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      203 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      115 16 (b5bl_04baa_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_119 <|
  hr
private theorem b5bl_04baa_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      203 16 b5bl_04baa_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5bl_04baa_od4_176 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5bl_04baa_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5bl_04baa_pPos b5bl_04baa_pNeg b5bl_04baa_pPosCol b5bl_04baa_pNegCol
      82888 82916 221360 221435 160000 4
      48 1
      5 1 b5bl_04baa_od4_boxes = true :=
  b5bl_04baa_od4_ok_s0 <|
  b5bl_04baa_od4_ok_s1 <|
  b5bl_04baa_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
