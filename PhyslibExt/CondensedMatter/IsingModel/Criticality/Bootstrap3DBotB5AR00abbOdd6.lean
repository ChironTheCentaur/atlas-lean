/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DBotB5AR00abbCore

/-!
# Mixed Odd Chunk 6 for `[0.51805,0.5184]x[1.375354,1.375708]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `b5ar_00abb` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem b5ar_00abb_od6_0 :
    b5ar_00abb_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_1 :
    b5ar_00abb_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_2 :
    b5ar_00abb_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_3 :
    b5ar_00abb_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_4 :
    b5ar_00abb_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_5 :
    b5ar_00abb_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_6 :
    b5ar_00abb_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_7 :
    b5ar_00abb_odBoxOk 6
      ⟨236, 237, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_8 :
    b5ar_00abb_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_9 :
    b5ar_00abb_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_10 :
    b5ar_00abb_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_11 :
    b5ar_00abb_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_12 :
    b5ar_00abb_odBoxOk 6
      ⟨481, 482, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_13 :
    b5ar_00abb_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_14 :
    b5ar_00abb_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_15 :
    b5ar_00abb_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_16 :
    b5ar_00abb_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_17 :
    b5ar_00abb_odBoxOk 6
      ⟨486, 487, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_18 :
    b5ar_00abb_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_19 :
    b5ar_00abb_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_20 :
    b5ar_00abb_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_21 :
    b5ar_00abb_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_22 :
    b5ar_00abb_odBoxOk 6
      ⟨491, 492, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_23 :
    b5ar_00abb_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_24 :
    b5ar_00abb_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_25 :
    b5ar_00abb_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_26 :
    b5ar_00abb_odBoxOk 6
      ⟨495, 496, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_27 :
    b5ar_00abb_odBoxOk 6
      ⟨496, 497, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_28 :
    b5ar_00abb_odBoxOk 6
      ⟨497, 498, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_29 :
    b5ar_00abb_odBoxOk 6
      ⟨249, 250, 32, 41, 13, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_30 :
    b5ar_00abb_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_31 :
    b5ar_00abb_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_32 :
    b5ar_00abb_odBoxOk 6
      ⟨252, 253, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_33 :
    b5ar_00abb_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_34 :
    b5ar_00abb_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_35 :
    b5ar_00abb_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_36 :
    b5ar_00abb_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_37 :
    b5ar_00abb_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_38 :
    b5ar_00abb_odBoxOk 6
      ⟨258, 259, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_39 :
    b5ar_00abb_odBoxOk 6
      ⟨259, 260, 32, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_40 :
    b5ar_00abb_odBoxOk 6
      ⟨130, 131, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_41 :
    b5ar_00abb_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_42 :
    b5ar_00abb_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_43 :
    b5ar_00abb_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_44 :
    b5ar_00abb_odBoxOk 6
      ⟨134, 135, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_45 :
    b5ar_00abb_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_46 :
    b5ar_00abb_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_47 :
    b5ar_00abb_odBoxOk 6
      ⟨137, 138, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_48 :
    b5ar_00abb_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_49 :
    b5ar_00abb_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_50 :
    b5ar_00abb_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_51 :
    b5ar_00abb_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_52 :
    b5ar_00abb_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_53 :
    b5ar_00abb_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_54 :
    b5ar_00abb_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_55 :
    b5ar_00abb_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_56 :
    b5ar_00abb_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_57 :
    b5ar_00abb_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_58 :
    b5ar_00abb_odBoxOk 6
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_59 :
    b5ar_00abb_odBoxOk 6
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_60 :
    b5ar_00abb_odBoxOk 6
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_61 :
    b5ar_00abb_odBoxOk 6
      ⟨151, 152, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_62 :
    b5ar_00abb_odBoxOk 6
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_63 :
    b5ar_00abb_odBoxOk 6
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_64 :
    b5ar_00abb_odBoxOk 6
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_65 :
    b5ar_00abb_odBoxOk 6
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_66 :
    b5ar_00abb_odBoxOk 6
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_67 :
    b5ar_00abb_odBoxOk 6
      ⟨157, 158, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_68 :
    b5ar_00abb_odBoxOk 6
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_69 :
    b5ar_00abb_odBoxOk 6
      ⟨159, 160, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_70 :
    b5ar_00abb_odBoxOk 6
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_71 :
    b5ar_00abb_odBoxOk 6
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_72 :
    b5ar_00abb_odBoxOk 6
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_73 :
    b5ar_00abb_odBoxOk 6
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_74 :
    b5ar_00abb_odBoxOk 6
      ⟨164, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_75 :
    b5ar_00abb_odBoxOk 6
      ⟨165, 166, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_76 :
    b5ar_00abb_odBoxOk 6
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_77 :
    b5ar_00abb_odBoxOk 6
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_78 :
    b5ar_00abb_odBoxOk 6
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_79 :
    b5ar_00abb_odBoxOk 6
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_80 :
    b5ar_00abb_odBoxOk 6
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_81 :
    b5ar_00abb_odBoxOk 6
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_82 :
    b5ar_00abb_odBoxOk 6
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_83 :
    b5ar_00abb_odBoxOk 6
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_84 :
    b5ar_00abb_odBoxOk 6
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_85 :
    b5ar_00abb_odBoxOk 6
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_86 :
    b5ar_00abb_odBoxOk 6
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_87 :
    b5ar_00abb_odBoxOk 6
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_88 :
    b5ar_00abb_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_89 :
    b5ar_00abb_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_90 :
    b5ar_00abb_odBoxOk 6
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_91 :
    b5ar_00abb_odBoxOk 6
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_92 :
    b5ar_00abb_odBoxOk 6
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_93 :
    b5ar_00abb_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_94 :
    b5ar_00abb_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_95 :
    b5ar_00abb_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_96 :
    b5ar_00abb_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_97 :
    b5ar_00abb_odBoxOk 6
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_98 :
    b5ar_00abb_odBoxOk 6
      ⟨188, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_99 :
    b5ar_00abb_odBoxOk 6
      ⟨189, 190, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_100 :
    b5ar_00abb_odBoxOk 6
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_101 :
    b5ar_00abb_odBoxOk 6
      ⟨191, 192, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_102 :
    b5ar_00abb_odBoxOk 6
      ⟨192, 193, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_103 :
    b5ar_00abb_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_104 :
    b5ar_00abb_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_105 :
    b5ar_00abb_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_106 :
    b5ar_00abb_odBoxOk 6
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_107 :
    b5ar_00abb_odBoxOk 6
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_108 :
    b5ar_00abb_odBoxOk 6
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_109 :
    b5ar_00abb_odBoxOk 6
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_110 :
    b5ar_00abb_odBoxOk 6
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_111 :
    b5ar_00abb_odBoxOk 6
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_112 :
    b5ar_00abb_odBoxOk 6
      ⟨202, 203, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_113 :
    b5ar_00abb_odBoxOk 6
      ⟨203, 205, 16, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_114 :
    b5ar_00abb_odBoxOk 6
      ⟨205, 207, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_115 :
    b5ar_00abb_odBoxOk 6
      ⟨207, 209, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_116 :
    b5ar_00abb_odBoxOk 6
      ⟨209, 211, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_117 :
    b5ar_00abb_odBoxOk 6
      ⟨211, 213, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_118 :
    b5ar_00abb_odBoxOk 6
      ⟨213, 215, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_119 :
    b5ar_00abb_odBoxOk 6
      ⟨215, 217, 16, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_120 :
    b5ar_00abb_odBoxOk 6
      ⟨217, 219, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_121 :
    b5ar_00abb_odBoxOk 6
      ⟨219, 221, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_122 :
    b5ar_00abb_odBoxOk 6
      ⟨221, 223, 16, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_123 :
    b5ar_00abb_odBoxOk 6
      ⟨223, 225, 16, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_124 :
    b5ar_00abb_odBoxOk 6
      ⟨225, 227, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_125 :
    b5ar_00abb_odBoxOk 6
      ⟨227, 229, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_126 :
    b5ar_00abb_odBoxOk 6
      ⟨229, 231, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_127 :
    b5ar_00abb_odBoxOk 6
      ⟨231, 233, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_128 :
    b5ar_00abb_odBoxOk 6
      ⟨233, 235, 16, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_129 :
    b5ar_00abb_odBoxOk 6
      ⟨235, 239, 16, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_130 :
    b5ar_00abb_odBoxOk 6
      ⟨239, 243, 16, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_131 :
    b5ar_00abb_odBoxOk 6
      ⟨243, 247, 16, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_132 :
    b5ar_00abb_odBoxOk 6
      ⟨247, 251, 16, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_133 :
    b5ar_00abb_odBoxOk 6
      ⟨251, 255, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_134 :
    b5ar_00abb_odBoxOk 6
      ⟨255, 259, 16, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_135 :
    b5ar_00abb_odBoxOk 6
      ⟨259, 263, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_136 :
    b5ar_00abb_odBoxOk 6
      ⟨263, 267, 16, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_137 :
    b5ar_00abb_odBoxOk 6
      ⟨267, 271, 16, 32, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_138 :
    b5ar_00abb_odBoxOk 6
      ⟨271, 275, 16, 32, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_139 :
    b5ar_00abb_odBoxOk 6
      ⟨275, 279, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_140 :
    b5ar_00abb_odBoxOk 6
      ⟨279, 283, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_141 :
    b5ar_00abb_odBoxOk 6
      ⟨283, 287, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_142 :
    b5ar_00abb_odBoxOk 6
      ⟨287, 291, 16, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_143 :
    b5ar_00abb_odBoxOk 6
      ⟨291, 295, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_144 :
    b5ar_00abb_odBoxOk 6
      ⟨295, 299, 16, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_145 :
    b5ar_00abb_odBoxOk 6
      ⟨299, 307, 16, 30, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_146 :
    b5ar_00abb_odBoxOk 6
      ⟨307, 315, 16, 29, 6, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_147 :
    b5ar_00abb_odBoxOk 6
      ⟨315, 323, 16, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_148 :
    b5ar_00abb_odBoxOk 6
      ⟨323, 331, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_149 :
    b5ar_00abb_odBoxOk 6
      ⟨331, 339, 16, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_150 :
    b5ar_00abb_odBoxOk 6
      ⟨339, 347, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_151 :
    b5ar_00abb_odBoxOk 6
      ⟨347, 355, 16, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_152 :
    b5ar_00abb_odBoxOk 6
      ⟨355, 363, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_153 :
    b5ar_00abb_odBoxOk 6
      ⟨363, 371, 16, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_154 :
    b5ar_00abb_odBoxOk 6
      ⟨371, 379, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_155 :
    b5ar_00abb_odBoxOk 6
      ⟨379, 387, 16, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_156 :
    b5ar_00abb_odBoxOk 6
      ⟨387, 395, 16, 24, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_157 :
    b5ar_00abb_odBoxOk 6
      ⟨395, 403, 16, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_158 :
    b5ar_00abb_odBoxOk 6
      ⟨403, 411, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_159 :
    b5ar_00abb_odBoxOk 6
      ⟨411, 419, 16, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_160 :
    b5ar_00abb_odBoxOk 6
      ⟨419, 427, 16, 22, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_161 :
    b5ar_00abb_odBoxOk 6
      ⟨427, 443, 16, 22, 7, 1, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_162 :
    b5ar_00abb_odBoxOk 6
      ⟨443, 459, 16, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_163 :
    b5ar_00abb_odBoxOk 6
      ⟨459, 475, 16, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_164 :
    b5ar_00abb_odBoxOk 6
      ⟨475, 491, 16, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_165 :
    b5ar_00abb_odBoxOk 6
      ⟨491, 507, 16, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_166 :
    b5ar_00abb_odBoxOk 6
      ⟨507, 523, 16, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_167 :
    b5ar_00abb_odBoxOk 6
      ⟨523, 539, 16, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_168 :
    b5ar_00abb_odBoxOk 6
      ⟨539, 555, 16, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_169 :
    b5ar_00abb_odBoxOk 6
      ⟨555, 571, 16, 14, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_170 :
    b5ar_00abb_odBoxOk 6
      ⟨571, 587, 16, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_171 :
    b5ar_00abb_odBoxOk 6
      ⟨587, 603, 16, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_172 :
    b5ar_00abb_odBoxOk 6
      ⟨603, 619, 16, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_173 :
    b5ar_00abb_odBoxOk 6
      ⟨619, 635, 16, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_174 :
    b5ar_00abb_odBoxOk 6
      ⟨635, 651, 16, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_175 :
    b5ar_00abb_odBoxOk 6
      ⟨651, 667, 16, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_176 :
    b5ar_00abb_odBoxOk 6
      ⟨667, 683, 16, 7, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_177 :
    b5ar_00abb_odBoxOk 6
      ⟨683, 699, 16, 6, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_178 :
    b5ar_00abb_odBoxOk 6
      ⟨699, 731, 16, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_179 :
    b5ar_00abb_odBoxOk 6
      ⟨1462, 1499, 32, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_180 :
    b5ar_00abb_odBoxOk 6
      ⟨1499, 1536, 32, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem b5ar_00abb_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      150 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      7 1 (b5ar_00abb_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_59 <|
  hr
private theorem b5ar_00abb_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      217 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      150 16 (b5ar_00abb_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_119 <|
  hr
private theorem b5ar_00abb_od6_ok_s2 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      1499 32 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      217 16 (b5ar_00abb_od6_boxes_c2 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_174 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_175 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_176 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_177 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_178 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_179 <|
  hr
private theorem b5ar_00abb_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      1499 32 b5ar_00abb_od6_boxes_c3 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) b5ar_00abb_od6_180 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem b5ar_00abb_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      b5ar_00abb_pPos b5ar_00abb_pNeg b5ar_00abb_pPosCol b5ar_00abb_pNegCol
      124332 124416 330085 330170 240000 6
      48 1
      7 1 b5ar_00abb_od6_boxes = true :=
  b5ar_00abb_od6_ok_s0 <|
  b5ar_00abb_od6_ok_s1 <|
  b5ar_00abb_od6_ok_s2 <|
  b5ar_00abb_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
