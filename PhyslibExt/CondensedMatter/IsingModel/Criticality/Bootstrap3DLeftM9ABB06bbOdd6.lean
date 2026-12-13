/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9ABB06bbCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.517]x[1.382656,1.383438]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9abb_06bb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9abb_06bb_od6_0 :
    m9abb_06bb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_1 :
    m9abb_06bb_odBoxOk 6
      ⟨113, 114, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_2 :
    m9abb_06bb_odBoxOk 6
      ⟨114, 115, 16, 41, 8, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_3 :
    m9abb_06bb_odBoxOk 6
      ⟨115, 116, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_4 :
    m9abb_06bb_odBoxOk 6
      ⟨116, 117, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_5 :
    m9abb_06bb_odBoxOk 6
      ⟨117, 118, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_6 :
    m9abb_06bb_odBoxOk 6
      ⟨118, 119, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_7 :
    m9abb_06bb_odBoxOk 6
      ⟨119, 120, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_8 :
    m9abb_06bb_odBoxOk 6
      ⟨240, 241, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_9 :
    m9abb_06bb_odBoxOk 6
      ⟨241, 242, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_10 :
    m9abb_06bb_odBoxOk 6
      ⟨242, 243, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_11 :
    m9abb_06bb_odBoxOk 6
      ⟨243, 244, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_12 :
    m9abb_06bb_odBoxOk 6
      ⟨244, 245, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_13 :
    m9abb_06bb_odBoxOk 6
      ⟨245, 246, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_14 :
    m9abb_06bb_odBoxOk 6
      ⟨492, 493, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_15 :
    m9abb_06bb_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_16 :
    m9abb_06bb_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_17 :
    m9abb_06bb_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_18 :
    m9abb_06bb_odBoxOk 6
      ⟨496, 497, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_19 :
    m9abb_06bb_odBoxOk 6
      ⟨497, 498, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_20 :
    m9abb_06bb_odBoxOk 6
      ⟨498, 499, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_21 :
    m9abb_06bb_odBoxOk 6
      ⟨499, 500, 64, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_22 :
    m9abb_06bb_odBoxOk 6
      ⟨500, 501, 64, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_23 :
    m9abb_06bb_odBoxOk 6
      ⟨501, 502, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_24 :
    m9abb_06bb_odBoxOk 6
      ⟨502, 503, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_25 :
    m9abb_06bb_odBoxOk 6
      ⟨503, 504, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_26 :
    m9abb_06bb_odBoxOk 6
      ⟨252, 253, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_27 :
    m9abb_06bb_odBoxOk 6
      ⟨253, 254, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_28 :
    m9abb_06bb_odBoxOk 6
      ⟨254, 255, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_29 :
    m9abb_06bb_odBoxOk 6
      ⟨255, 256, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_30 :
    m9abb_06bb_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_31 :
    m9abb_06bb_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_32 :
    m9abb_06bb_odBoxOk 6
      ⟨129, 130, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_33 :
    m9abb_06bb_odBoxOk 6
      ⟨130, 131, 16, 40, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_34 :
    m9abb_06bb_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_35 :
    m9abb_06bb_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_36 :
    m9abb_06bb_odBoxOk 6
      ⟨133, 134, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_37 :
    m9abb_06bb_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_38 :
    m9abb_06bb_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_39 :
    m9abb_06bb_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_40 :
    m9abb_06bb_odBoxOk 6
      ⟨137, 139, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_41 :
    m9abb_06bb_odBoxOk 6
      ⟨139, 141, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_42 :
    m9abb_06bb_odBoxOk 6
      ⟨141, 143, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_43 :
    m9abb_06bb_odBoxOk 6
      ⟨143, 145, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_44 :
    m9abb_06bb_odBoxOk 6
      ⟨145, 147, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_45 :
    m9abb_06bb_odBoxOk 6
      ⟨147, 149, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_46 :
    m9abb_06bb_odBoxOk 6
      ⟨149, 151, 16, 39, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_47 :
    m9abb_06bb_odBoxOk 6
      ⟨151, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_48 :
    m9abb_06bb_odBoxOk 6
      ⟨153, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_49 :
    m9abb_06bb_odBoxOk 6
      ⟨155, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_50 :
    m9abb_06bb_odBoxOk 6
      ⟨157, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_51 :
    m9abb_06bb_odBoxOk 6
      ⟨159, 161, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_52 :
    m9abb_06bb_odBoxOk 6
      ⟨161, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_53 :
    m9abb_06bb_odBoxOk 6
      ⟨163, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_54 :
    m9abb_06bb_odBoxOk 6
      ⟨165, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_55 :
    m9abb_06bb_odBoxOk 6
      ⟨167, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_56 :
    m9abb_06bb_odBoxOk 6
      ⟨169, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_57 :
    m9abb_06bb_odBoxOk 6
      ⟨171, 173, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_58 :
    m9abb_06bb_odBoxOk 6
      ⟨173, 175, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_59 :
    m9abb_06bb_odBoxOk 6
      ⟨175, 177, 16, 38, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_60 :
    m9abb_06bb_odBoxOk 6
      ⟨177, 179, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_61 :
    m9abb_06bb_odBoxOk 6
      ⟨179, 181, 16, 37, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_62 :
    m9abb_06bb_odBoxOk 6
      ⟨181, 183, 16, 37, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_63 :
    m9abb_06bb_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_64 :
    m9abb_06bb_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_65 :
    m9abb_06bb_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_66 :
    m9abb_06bb_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_67 :
    m9abb_06bb_odBoxOk 6
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_68 :
    m9abb_06bb_odBoxOk 6
      ⟨188, 189, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_69 :
    m9abb_06bb_odBoxOk 6
      ⟨189, 190, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_70 :
    m9abb_06bb_odBoxOk 6
      ⟨190, 191, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_71 :
    m9abb_06bb_odBoxOk 6
      ⟨191, 192, 16, 37, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_72 :
    m9abb_06bb_odBoxOk 6
      ⟨192, 193, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_73 :
    m9abb_06bb_odBoxOk 6
      ⟨193, 194, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_74 :
    m9abb_06bb_odBoxOk 6
      ⟨194, 195, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_75 :
    m9abb_06bb_odBoxOk 6
      ⟨195, 196, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_76 :
    m9abb_06bb_odBoxOk 6
      ⟨196, 197, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_77 :
    m9abb_06bb_odBoxOk 6
      ⟨197, 198, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_78 :
    m9abb_06bb_odBoxOk 6
      ⟨198, 199, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_79 :
    m9abb_06bb_odBoxOk 6
      ⟨199, 200, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_80 :
    m9abb_06bb_odBoxOk 6
      ⟨200, 201, 16, 36, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_81 :
    m9abb_06bb_odBoxOk 6
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_82 :
    m9abb_06bb_odBoxOk 6
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_83 :
    m9abb_06bb_odBoxOk 6
      ⟨203, 204, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_84 :
    m9abb_06bb_odBoxOk 6
      ⟨204, 205, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_85 :
    m9abb_06bb_odBoxOk 6
      ⟨205, 206, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_86 :
    m9abb_06bb_odBoxOk 6
      ⟨103, 104, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_87 :
    m9abb_06bb_odBoxOk 6
      ⟨104, 105, 8, 35, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_88 :
    m9abb_06bb_odBoxOk 6
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_89 :
    m9abb_06bb_odBoxOk 6
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_90 :
    m9abb_06bb_odBoxOk 6
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_91 :
    m9abb_06bb_odBoxOk 6
      ⟨108, 109, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_92 :
    m9abb_06bb_odBoxOk 6
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_93 :
    m9abb_06bb_odBoxOk 6
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_94 :
    m9abb_06bb_odBoxOk 6
      ⟨111, 112, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_95 :
    m9abb_06bb_odBoxOk 6
      ⟨112, 113, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_96 :
    m9abb_06bb_odBoxOk 6
      ⟨113, 115, 8, 34, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_97 :
    m9abb_06bb_odBoxOk 6
      ⟨115, 117, 8, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_98 :
    m9abb_06bb_odBoxOk 6
      ⟨117, 119, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_99 :
    m9abb_06bb_odBoxOk 6
      ⟨119, 121, 8, 34, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_100 :
    m9abb_06bb_odBoxOk 6
      ⟨121, 123, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_101 :
    m9abb_06bb_odBoxOk 6
      ⟨123, 125, 8, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_102 :
    m9abb_06bb_odBoxOk 6
      ⟨125, 127, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_103 :
    m9abb_06bb_odBoxOk 6
      ⟨127, 129, 8, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_104 :
    m9abb_06bb_odBoxOk 6
      ⟨129, 131, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_105 :
    m9abb_06bb_odBoxOk 6
      ⟨131, 133, 8, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_106 :
    m9abb_06bb_odBoxOk 6
      ⟨133, 135, 8, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_107 :
    m9abb_06bb_odBoxOk 6
      ⟨135, 139, 8, 32, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_108 :
    m9abb_06bb_odBoxOk 6
      ⟨139, 143, 8, 31, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_109 :
    m9abb_06bb_odBoxOk 6
      ⟨143, 147, 8, 31, 9, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_110 :
    m9abb_06bb_odBoxOk 6
      ⟨147, 151, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_111 :
    m9abb_06bb_odBoxOk 6
      ⟨151, 155, 8, 30, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_112 :
    m9abb_06bb_odBoxOk 6
      ⟨155, 159, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_113 :
    m9abb_06bb_odBoxOk 6
      ⟨159, 163, 8, 29, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_114 :
    m9abb_06bb_odBoxOk 6
      ⟨163, 167, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_115 :
    m9abb_06bb_odBoxOk 6
      ⟨167, 171, 8, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_116 :
    m9abb_06bb_odBoxOk 6
      ⟨171, 175, 8, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_117 :
    m9abb_06bb_odBoxOk 6
      ⟨175, 179, 8, 27, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_118 :
    m9abb_06bb_odBoxOk 6
      ⟨179, 183, 8, 26, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_119 :
    m9abb_06bb_odBoxOk 6
      ⟨183, 191, 8, 26, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_120 :
    m9abb_06bb_odBoxOk 6
      ⟨191, 199, 8, 25, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_121 :
    m9abb_06bb_odBoxOk 6
      ⟨199, 207, 8, 24, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_122 :
    m9abb_06bb_odBoxOk 6
      ⟨207, 215, 8, 23, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_123 :
    m9abb_06bb_odBoxOk 6
      ⟨215, 223, 8, 22, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_124 :
    m9abb_06bb_odBoxOk 6
      ⟨223, 231, 8, 21, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_125 :
    m9abb_06bb_odBoxOk 6
      ⟨231, 239, 8, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_126 :
    m9abb_06bb_odBoxOk 6
      ⟨239, 247, 8, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_127 :
    m9abb_06bb_odBoxOk 6
      ⟨247, 255, 8, 18, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_128 :
    m9abb_06bb_odBoxOk 6
      ⟨255, 263, 8, 17, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_129 :
    m9abb_06bb_odBoxOk 6
      ⟨263, 271, 8, 16, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_130 :
    m9abb_06bb_odBoxOk 6
      ⟨271, 279, 8, 15, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_131 :
    m9abb_06bb_odBoxOk 6
      ⟨279, 287, 8, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_132 :
    m9abb_06bb_odBoxOk 6
      ⟨287, 303, 8, 13, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_133 :
    m9abb_06bb_odBoxOk 6
      ⟨303, 319, 8, 11, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_134 :
    m9abb_06bb_odBoxOk 6
      ⟨319, 335, 8, 9, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_135 :
    m9abb_06bb_odBoxOk 6
      ⟨335, 351, 8, 7, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_136 :
    m9abb_06bb_odBoxOk 6
      ⟨351, 367, 8, 5, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_137 :
    m9abb_06bb_odBoxOk 6
      ⟨367, 384, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9abb_06bb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      177 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      7 1 (m9abb_06bb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_59 <|
  hr
private theorem m9abb_06bb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      191 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      177 16 (m9abb_06bb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_119 <|
  hr
private theorem m9abb_06bb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      191 8 m9abb_06bb_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9abb_06bb_od6_137 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9abb_06bb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9abb_06bb_pPos m9abb_06bb_pNeg m9abb_06bb_pPosCol m9abb_06bb_pNegCol
      16528 16544 44245 44270 32000 6
      48 1
      7 1 m9abb_06bb_od6_boxes = true :=
  m9abb_06bb_od6_ok_s0 <|
  m9abb_06bb_od6_ok_s1 <|
  m9abb_06bb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
