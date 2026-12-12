/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM8B28bCore

/-!
# Mixed Odd Chunk 4 for `[0.516,0.517]x[1.3425,1.345]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [4..4]` for `m8b_28b` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m8b_28b_od4_0 :
    m8b_28b_odBoxOk 4
      ⟨80, 81, 16, 43, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_1 :
    m8b_28b_odBoxOk 4
      ⟨81, 82, 16, 43, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_2 :
    m8b_28b_odBoxOk 4
      ⟨82, 83, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_3 :
    m8b_28b_odBoxOk 4
      ⟨83, 84, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_4 :
    m8b_28b_odBoxOk 4
      ⟨84, 85, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_5 :
    m8b_28b_odBoxOk 4
      ⟨85, 86, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_6 :
    m8b_28b_odBoxOk 4
      ⟨86, 87, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_7 :
    m8b_28b_odBoxOk 4
      ⟨87, 88, 16, 43, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_8 :
    m8b_28b_odBoxOk 4
      ⟨88, 89, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_9 :
    m8b_28b_odBoxOk 4
      ⟨89, 90, 16, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_10 :
    m8b_28b_odBoxOk 4
      ⟨90, 91, 16, 43, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_11 :
    m8b_28b_odBoxOk 4
      ⟨182, 183, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_12 :
    m8b_28b_odBoxOk 4
      ⟨183, 184, 32, 43, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_13 :
    m8b_28b_odBoxOk 4
      ⟨184, 185, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_14 :
    m8b_28b_odBoxOk 4
      ⟨185, 186, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_15 :
    m8b_28b_odBoxOk 4
      ⟨186, 187, 32, 43, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_16 :
    m8b_28b_odBoxOk 4
      ⟨187, 188, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_17 :
    m8b_28b_odBoxOk 4
      ⟨188, 189, 32, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_18 :
    m8b_28b_odBoxOk 4
      ⟨189, 190, 32, 43, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_19 :
    m8b_28b_odBoxOk 4
      ⟨380, 381, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_20 :
    m8b_28b_odBoxOk 4
      ⟨381, 382, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_21 :
    m8b_28b_odBoxOk 4
      ⟨382, 383, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_22 :
    m8b_28b_odBoxOk 4
      ⟨383, 384, 64, 43, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_23 :
    m8b_28b_odBoxOk 4
      ⟨384, 385, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_24 :
    m8b_28b_odBoxOk 4
      ⟨385, 386, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_25 :
    m8b_28b_odBoxOk 4
      ⟨386, 387, 64, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_26 :
    m8b_28b_odBoxOk 4
      ⟨774, 775, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_27 :
    m8b_28b_odBoxOk 4
      ⟨775, 776, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_28 :
    m8b_28b_odBoxOk 4
      ⟨776, 777, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_29 :
    m8b_28b_odBoxOk 4
      ⟨777, 778, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_30 :
    m8b_28b_odBoxOk 4
      ⟨778, 779, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_31 :
    m8b_28b_odBoxOk 4
      ⟨1558, 1559, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_32 :
    m8b_28b_odBoxOk 4
      ⟨1559, 1560, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_33 :
    m8b_28b_odBoxOk 4
      ⟨1560, 1561, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_34 :
    m8b_28b_odBoxOk 4
      ⟨1561, 1562, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_35 :
    m8b_28b_odBoxOk 4
      ⟨1562, 1563, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_36 :
    m8b_28b_odBoxOk 4
      ⟨1563, 1564, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_37 :
    m8b_28b_odBoxOk 4
      ⟨1564, 1565, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_38 :
    m8b_28b_odBoxOk 4
      ⟨1565, 1566, 256, 48, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_39 :
    m8b_28b_odBoxOk 4
      ⟨783, 784, 128, 42, 15, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_40 :
    m8b_28b_odBoxOk 4
      ⟨784, 785, 128, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_41 :
    m8b_28b_odBoxOk 4
      ⟨785, 786, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_42 :
    m8b_28b_odBoxOk 4
      ⟨786, 787, 128, 42, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_43 :
    m8b_28b_odBoxOk 4
      ⟨787, 788, 128, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_44 :
    m8b_28b_odBoxOk 4
      ⟨394, 395, 64, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_45 :
    m8b_28b_odBoxOk 4
      ⟨395, 396, 64, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_46 :
    m8b_28b_odBoxOk 4
      ⟨396, 397, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_47 :
    m8b_28b_odBoxOk 4
      ⟨397, 398, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_48 :
    m8b_28b_odBoxOk 4
      ⟨398, 399, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_49 :
    m8b_28b_odBoxOk 4
      ⟨399, 400, 64, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_50 :
    m8b_28b_odBoxOk 4
      ⟨200, 201, 32, 42, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_51 :
    m8b_28b_odBoxOk 4
      ⟨201, 202, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_52 :
    m8b_28b_odBoxOk 4
      ⟨202, 203, 32, 42, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_53 :
    m8b_28b_odBoxOk 4
      ⟨203, 204, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_54 :
    m8b_28b_odBoxOk 4
      ⟨204, 205, 32, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_55 :
    m8b_28b_odBoxOk 4
      ⟨205, 206, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_56 :
    m8b_28b_odBoxOk 4
      ⟨206, 207, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_57 :
    m8b_28b_odBoxOk 4
      ⟨207, 208, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_58 :
    m8b_28b_odBoxOk 4
      ⟨208, 209, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_59 :
    m8b_28b_odBoxOk 4
      ⟨209, 210, 32, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_60 :
    m8b_28b_odBoxOk 4
      ⟨105, 106, 16, 42, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_61 :
    m8b_28b_odBoxOk 4
      ⟨106, 107, 16, 42, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_62 :
    m8b_28b_odBoxOk 4
      ⟨107, 108, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_63 :
    m8b_28b_odBoxOk 4
      ⟨108, 109, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_64 :
    m8b_28b_odBoxOk 4
      ⟨109, 110, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_65 :
    m8b_28b_odBoxOk 4
      ⟨110, 111, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_66 :
    m8b_28b_odBoxOk 4
      ⟨111, 112, 16, 42, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_67 :
    m8b_28b_odBoxOk 4
      ⟨112, 113, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_68 :
    m8b_28b_odBoxOk 4
      ⟨113, 114, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_69 :
    m8b_28b_odBoxOk 4
      ⟨114, 115, 16, 41, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_70 :
    m8b_28b_odBoxOk 4
      ⟨115, 116, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_71 :
    m8b_28b_odBoxOk 4
      ⟨116, 117, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_72 :
    m8b_28b_odBoxOk 4
      ⟨117, 118, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_73 :
    m8b_28b_odBoxOk 4
      ⟨118, 119, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_74 :
    m8b_28b_odBoxOk 4
      ⟨119, 120, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_75 :
    m8b_28b_odBoxOk 4
      ⟨120, 121, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_76 :
    m8b_28b_odBoxOk 4
      ⟨121, 122, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_77 :
    m8b_28b_odBoxOk 4
      ⟨122, 123, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_78 :
    m8b_28b_odBoxOk 4
      ⟨123, 124, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_79 :
    m8b_28b_odBoxOk 4
      ⟨124, 125, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_80 :
    m8b_28b_odBoxOk 4
      ⟨125, 126, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_81 :
    m8b_28b_odBoxOk 4
      ⟨126, 127, 16, 41, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_82 :
    m8b_28b_odBoxOk 4
      ⟨127, 129, 16, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_83 :
    m8b_28b_odBoxOk 4
      ⟨129, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_84 :
    m8b_28b_odBoxOk 4
      ⟨131, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_85 :
    m8b_28b_odBoxOk 4
      ⟨133, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_86 :
    m8b_28b_odBoxOk 4
      ⟨135, 137, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_87 :
    m8b_28b_odBoxOk 4
      ⟨137, 139, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_88 :
    m8b_28b_odBoxOk 4
      ⟨139, 141, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_89 :
    m8b_28b_odBoxOk 4
      ⟨141, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_90 :
    m8b_28b_odBoxOk 4
      ⟨143, 145, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_91 :
    m8b_28b_odBoxOk 4
      ⟨145, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_92 :
    m8b_28b_odBoxOk 4
      ⟨147, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_93 :
    m8b_28b_odBoxOk 4
      ⟨149, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_94 :
    m8b_28b_odBoxOk 4
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_95 :
    m8b_28b_odBoxOk 4
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_96 :
    m8b_28b_odBoxOk 4
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_97 :
    m8b_28b_odBoxOk 4
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_98 :
    m8b_28b_odBoxOk 4
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_99 :
    m8b_28b_odBoxOk 4
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_100 :
    m8b_28b_odBoxOk 4
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_101 :
    m8b_28b_odBoxOk 4
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_102 :
    m8b_28b_odBoxOk 4
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_103 :
    m8b_28b_odBoxOk 4
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_104 :
    m8b_28b_odBoxOk 4
      ⟨171, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_105 :
    m8b_28b_odBoxOk 4
      ⟨173, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_106 :
    m8b_28b_odBoxOk 4
      ⟨175, 177, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_107 :
    m8b_28b_odBoxOk 4
      ⟨177, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_108 :
    m8b_28b_odBoxOk 4
      ⟨179, 181, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_109 :
    m8b_28b_odBoxOk 4
      ⟨181, 183, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_110 :
    m8b_28b_odBoxOk 4
      ⟨183, 185, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_111 :
    m8b_28b_odBoxOk 4
      ⟨185, 187, 16, 37, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_112 :
    m8b_28b_odBoxOk 4
      ⟨187, 189, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_113 :
    m8b_28b_odBoxOk 4
      ⟨189, 191, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_114 :
    m8b_28b_odBoxOk 4
      ⟨191, 193, 16, 37, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_115 :
    m8b_28b_odBoxOk 4
      ⟨193, 195, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_116 :
    m8b_28b_odBoxOk 4
      ⟨195, 197, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_117 :
    m8b_28b_odBoxOk 4
      ⟨197, 199, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_118 :
    m8b_28b_odBoxOk 4
      ⟨199, 201, 16, 36, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_119 :
    m8b_28b_odBoxOk 4
      ⟨201, 205, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_120 :
    m8b_28b_odBoxOk 4
      ⟨205, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_121 :
    m8b_28b_odBoxOk 4
      ⟨209, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_122 :
    m8b_28b_odBoxOk 4
      ⟨213, 217, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_123 :
    m8b_28b_odBoxOk 4
      ⟨217, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_124 :
    m8b_28b_odBoxOk 4
      ⟨221, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_125 :
    m8b_28b_odBoxOk 4
      ⟨225, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_126 :
    m8b_28b_odBoxOk 4
      ⟨229, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_127 :
    m8b_28b_odBoxOk 4
      ⟨233, 237, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_128 :
    m8b_28b_odBoxOk 4
      ⟨237, 241, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_129 :
    m8b_28b_odBoxOk 4
      ⟨241, 245, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_130 :
    m8b_28b_odBoxOk 4
      ⟨245, 249, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_131 :
    m8b_28b_odBoxOk 4
      ⟨249, 253, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_132 :
    m8b_28b_odBoxOk 4
      ⟨253, 257, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_133 :
    m8b_28b_odBoxOk 4
      ⟨257, 261, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_134 :
    m8b_28b_odBoxOk 4
      ⟨261, 265, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_135 :
    m8b_28b_odBoxOk 4
      ⟨265, 269, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_136 :
    m8b_28b_odBoxOk 4
      ⟨269, 277, 16, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_137 :
    m8b_28b_odBoxOk 4
      ⟨277, 285, 16, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_138 :
    m8b_28b_odBoxOk 4
      ⟨285, 293, 16, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_139 :
    m8b_28b_odBoxOk 4
      ⟨293, 301, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_140 :
    m8b_28b_odBoxOk 4
      ⟨301, 309, 16, 30, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_141 :
    m8b_28b_odBoxOk 4
      ⟨309, 317, 16, 29, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_142 :
    m8b_28b_odBoxOk 4
      ⟨317, 325, 16, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_143 :
    m8b_28b_odBoxOk 4
      ⟨325, 333, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_144 :
    m8b_28b_odBoxOk 4
      ⟨333, 341, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_145 :
    m8b_28b_odBoxOk 4
      ⟨341, 349, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_146 :
    m8b_28b_odBoxOk 4
      ⟨349, 357, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_147 :
    m8b_28b_odBoxOk 4
      ⟨357, 365, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_148 :
    m8b_28b_odBoxOk 4
      ⟨365, 373, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_149 :
    m8b_28b_odBoxOk 4
      ⟨373, 381, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_150 :
    m8b_28b_odBoxOk 4
      ⟨381, 389, 16, 25, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_151 :
    m8b_28b_odBoxOk 4
      ⟨389, 405, 16, 24, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_152 :
    m8b_28b_odBoxOk 4
      ⟨405, 421, 16, 23, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_153 :
    m8b_28b_odBoxOk 4
      ⟨421, 437, 16, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_154 :
    m8b_28b_odBoxOk 4
      ⟨437, 453, 16, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_155 :
    m8b_28b_odBoxOk 4
      ⟨453, 469, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_156 :
    m8b_28b_odBoxOk 4
      ⟨469, 485, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_157 :
    m8b_28b_odBoxOk 4
      ⟨485, 501, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_158 :
    m8b_28b_odBoxOk 4
      ⟨501, 517, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_159 :
    m8b_28b_odBoxOk 4
      ⟨517, 533, 16, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_160 :
    m8b_28b_odBoxOk 4
      ⟨533, 549, 16, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_161 :
    m8b_28b_odBoxOk 4
      ⟨549, 565, 16, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_162 :
    m8b_28b_odBoxOk 4
      ⟨565, 581, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_163 :
    m8b_28b_odBoxOk 4
      ⟨581, 597, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_164 :
    m8b_28b_odBoxOk 4
      ⟨597, 613, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_165 :
    m8b_28b_odBoxOk 4
      ⟨613, 629, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_166 :
    m8b_28b_odBoxOk 4
      ⟨629, 661, 16, 9, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_167 :
    m8b_28b_odBoxOk 4
      ⟨661, 693, 16, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_168 :
    m8b_28b_odBoxOk 4
      ⟨693, 725, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_169 :
    m8b_28b_odBoxOk 4
      ⟨1450, 1493, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_170 :
    m8b_28b_odBoxOk 4
      ⟨1493, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m8b_28b_od4_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      210 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      5 1 (m8b_28b_od4_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_59 <|
  hr
private theorem m8b_28b_od4_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      205 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      210 32 (m8b_28b_od4_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_119 <|
  hr
private theorem m8b_28b_od4_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      205 16 m8b_28b_od4_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m8b_28b_od4_170 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m8b_28b_od4_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m8b_28b_pPos m8b_28b_pNeg m8b_28b_pPosCol m8b_28b_pNegCol
      1032 1034 2685 2690 2000 4
      48 1
      5 1 m8b_28b_od4_boxes = true :=
  m8b_28b_od4_ok_s0 <|
  m8b_28b_od4_ok_s1 <|
  m8b_28b_od4_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
