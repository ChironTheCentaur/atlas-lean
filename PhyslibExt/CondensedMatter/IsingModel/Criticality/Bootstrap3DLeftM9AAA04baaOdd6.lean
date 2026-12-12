/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
public import PhyslibExt.CondensedMatter.IsingModel.Criticality.Bootstrap3DLeftM9AAA04baaCore

/-!
# Mixed Odd Chunk 6 for `[0.5165,0.51675]x[1.36,1.360781]` (`P46-C2b-7`)

Odd spins `ℓ ∈ [6..6]` for `m9aaa_04baa` (`Λ = 11`).
-/

@[expose] public section

namespace StatMech
namespace Ising
namespace Criticality
namespace Bootstrap3D

open Bootstrap

private theorem m9aaa_04baa_od6_0 :
    m9aaa_04baa_odBoxOk 6
      ⟨112, 113, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_1 :
    m9aaa_04baa_odBoxOk 6
      ⟨113, 114, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_2 :
    m9aaa_04baa_odBoxOk 6
      ⟨114, 115, 16, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_3 :
    m9aaa_04baa_odBoxOk 6
      ⟨115, 116, 16, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_4 :
    m9aaa_04baa_odBoxOk 6
      ⟨116, 117, 16, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_5 :
    m9aaa_04baa_odBoxOk 6
      ⟨234, 235, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_6 :
    m9aaa_04baa_odBoxOk 6
      ⟨235, 236, 32, 41, 9, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_7 :
    m9aaa_04baa_odBoxOk 6
      ⟨236, 237, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_8 :
    m9aaa_04baa_odBoxOk 6
      ⟨237, 238, 32, 41, 10, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_9 :
    m9aaa_04baa_odBoxOk 6
      ⟨238, 239, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_10 :
    m9aaa_04baa_odBoxOk 6
      ⟨239, 240, 32, 41, 11, 1, true⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_11 :
    m9aaa_04baa_odBoxOk 6
      ⟨480, 481, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_12 :
    m9aaa_04baa_odBoxOk 6
      ⟨481, 482, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_13 :
    m9aaa_04baa_odBoxOk 6
      ⟨482, 483, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_14 :
    m9aaa_04baa_odBoxOk 6
      ⟨483, 484, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_15 :
    m9aaa_04baa_odBoxOk 6
      ⟨484, 485, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_16 :
    m9aaa_04baa_odBoxOk 6
      ⟨485, 486, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_17 :
    m9aaa_04baa_odBoxOk 6
      ⟨486, 487, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_18 :
    m9aaa_04baa_odBoxOk 6
      ⟨487, 488, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_19 :
    m9aaa_04baa_odBoxOk 6
      ⟨488, 489, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_20 :
    m9aaa_04baa_odBoxOk 6
      ⟨489, 490, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_21 :
    m9aaa_04baa_odBoxOk 6
      ⟨490, 491, 64, 41, 12, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_22 :
    m9aaa_04baa_odBoxOk 6
      ⟨491, 492, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_23 :
    m9aaa_04baa_odBoxOk 6
      ⟨492, 493, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_24 :
    m9aaa_04baa_odBoxOk 6
      ⟨493, 494, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_25 :
    m9aaa_04baa_odBoxOk 6
      ⟨494, 495, 64, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_26 :
    m9aaa_04baa_odBoxOk 6
      ⟨495, 496, 64, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_27 :
    m9aaa_04baa_odBoxOk 6
      ⟨248, 249, 32, 41, 14, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_28 :
    m9aaa_04baa_odBoxOk 6
      ⟨249, 250, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_29 :
    m9aaa_04baa_odBoxOk 6
      ⟨250, 251, 32, 41, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_30 :
    m9aaa_04baa_odBoxOk 6
      ⟨251, 252, 32, 41, 10, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_31 :
    m9aaa_04baa_odBoxOk 6
      ⟨252, 253, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_32 :
    m9aaa_04baa_odBoxOk 6
      ⟨253, 254, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_33 :
    m9aaa_04baa_odBoxOk 6
      ⟨254, 255, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_34 :
    m9aaa_04baa_odBoxOk 6
      ⟨255, 256, 32, 41, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_35 :
    m9aaa_04baa_odBoxOk 6
      ⟨256, 257, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_36 :
    m9aaa_04baa_odBoxOk 6
      ⟨257, 258, 32, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_37 :
    m9aaa_04baa_odBoxOk 6
      ⟨129, 130, 16, 40, 11, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_38 :
    m9aaa_04baa_odBoxOk 6
      ⟨130, 131, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_39 :
    m9aaa_04baa_odBoxOk 6
      ⟨131, 132, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_40 :
    m9aaa_04baa_odBoxOk 6
      ⟨132, 133, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_41 :
    m9aaa_04baa_odBoxOk 6
      ⟨133, 134, 16, 40, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_42 :
    m9aaa_04baa_odBoxOk 6
      ⟨134, 135, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_43 :
    m9aaa_04baa_odBoxOk 6
      ⟨135, 136, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_44 :
    m9aaa_04baa_odBoxOk 6
      ⟨136, 137, 16, 40, 8, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_45 :
    m9aaa_04baa_odBoxOk 6
      ⟨137, 138, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_46 :
    m9aaa_04baa_odBoxOk 6
      ⟨138, 139, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_47 :
    m9aaa_04baa_odBoxOk 6
      ⟨139, 140, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_48 :
    m9aaa_04baa_odBoxOk 6
      ⟨140, 141, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_49 :
    m9aaa_04baa_odBoxOk 6
      ⟨141, 142, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_50 :
    m9aaa_04baa_odBoxOk 6
      ⟨142, 143, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_51 :
    m9aaa_04baa_odBoxOk 6
      ⟨143, 144, 16, 40, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_52 :
    m9aaa_04baa_odBoxOk 6
      ⟨144, 145, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_53 :
    m9aaa_04baa_odBoxOk 6
      ⟨145, 146, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_54 :
    m9aaa_04baa_odBoxOk 6
      ⟨146, 147, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_55 :
    m9aaa_04baa_odBoxOk 6
      ⟨147, 148, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_56 :
    m9aaa_04baa_odBoxOk 6
      ⟨148, 149, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_57 :
    m9aaa_04baa_odBoxOk 6
      ⟨149, 150, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_58 :
    m9aaa_04baa_odBoxOk 6
      ⟨150, 151, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_59 :
    m9aaa_04baa_odBoxOk 6
      ⟨151, 152, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_60 :
    m9aaa_04baa_odBoxOk 6
      ⟨152, 153, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_61 :
    m9aaa_04baa_odBoxOk 6
      ⟨153, 154, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_62 :
    m9aaa_04baa_odBoxOk 6
      ⟨154, 155, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_63 :
    m9aaa_04baa_odBoxOk 6
      ⟨155, 156, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_64 :
    m9aaa_04baa_odBoxOk 6
      ⟨156, 157, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_65 :
    m9aaa_04baa_odBoxOk 6
      ⟨157, 158, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_66 :
    m9aaa_04baa_odBoxOk 6
      ⟨158, 159, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_67 :
    m9aaa_04baa_odBoxOk 6
      ⟨159, 160, 16, 39, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_68 :
    m9aaa_04baa_odBoxOk 6
      ⟨160, 161, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_69 :
    m9aaa_04baa_odBoxOk 6
      ⟨161, 162, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_70 :
    m9aaa_04baa_odBoxOk 6
      ⟨162, 163, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_71 :
    m9aaa_04baa_odBoxOk 6
      ⟨163, 164, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_72 :
    m9aaa_04baa_odBoxOk 6
      ⟨164, 165, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_73 :
    m9aaa_04baa_odBoxOk 6
      ⟨165, 166, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_74 :
    m9aaa_04baa_odBoxOk 6
      ⟨166, 167, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_75 :
    m9aaa_04baa_odBoxOk 6
      ⟨167, 168, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_76 :
    m9aaa_04baa_odBoxOk 6
      ⟨168, 169, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_77 :
    m9aaa_04baa_odBoxOk 6
      ⟨169, 170, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_78 :
    m9aaa_04baa_odBoxOk 6
      ⟨170, 171, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_79 :
    m9aaa_04baa_odBoxOk 6
      ⟨171, 172, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_80 :
    m9aaa_04baa_odBoxOk 6
      ⟨172, 173, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_81 :
    m9aaa_04baa_odBoxOk 6
      ⟨173, 174, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_82 :
    m9aaa_04baa_odBoxOk 6
      ⟨174, 175, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_83 :
    m9aaa_04baa_odBoxOk 6
      ⟨175, 176, 16, 38, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_84 :
    m9aaa_04baa_odBoxOk 6
      ⟨176, 177, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_85 :
    m9aaa_04baa_odBoxOk 6
      ⟨177, 178, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_86 :
    m9aaa_04baa_odBoxOk 6
      ⟨178, 179, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_87 :
    m9aaa_04baa_odBoxOk 6
      ⟨179, 180, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_88 :
    m9aaa_04baa_odBoxOk 6
      ⟨180, 181, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_89 :
    m9aaa_04baa_odBoxOk 6
      ⟨181, 182, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_90 :
    m9aaa_04baa_odBoxOk 6
      ⟨182, 183, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_91 :
    m9aaa_04baa_odBoxOk 6
      ⟨183, 184, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_92 :
    m9aaa_04baa_odBoxOk 6
      ⟨184, 185, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_93 :
    m9aaa_04baa_odBoxOk 6
      ⟨185, 186, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_94 :
    m9aaa_04baa_odBoxOk 6
      ⟨186, 187, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_95 :
    m9aaa_04baa_odBoxOk 6
      ⟨187, 188, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_96 :
    m9aaa_04baa_odBoxOk 6
      ⟨188, 189, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_97 :
    m9aaa_04baa_odBoxOk 6
      ⟨189, 190, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_98 :
    m9aaa_04baa_odBoxOk 6
      ⟨190, 191, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_99 :
    m9aaa_04baa_odBoxOk 6
      ⟨191, 192, 16, 37, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_100 :
    m9aaa_04baa_odBoxOk 6
      ⟨192, 193, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_101 :
    m9aaa_04baa_odBoxOk 6
      ⟨193, 194, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_102 :
    m9aaa_04baa_odBoxOk 6
      ⟨194, 195, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_103 :
    m9aaa_04baa_odBoxOk 6
      ⟨195, 196, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_104 :
    m9aaa_04baa_odBoxOk 6
      ⟨196, 197, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_105 :
    m9aaa_04baa_odBoxOk 6
      ⟨197, 198, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_106 :
    m9aaa_04baa_odBoxOk 6
      ⟨198, 199, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_107 :
    m9aaa_04baa_odBoxOk 6
      ⟨199, 200, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_108 :
    m9aaa_04baa_odBoxOk 6
      ⟨200, 201, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_109 :
    m9aaa_04baa_odBoxOk 6
      ⟨201, 202, 16, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_110 :
    m9aaa_04baa_odBoxOk 6
      ⟨101, 102, 8, 36, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_111 :
    m9aaa_04baa_odBoxOk 6
      ⟨102, 103, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_112 :
    m9aaa_04baa_odBoxOk 6
      ⟨103, 104, 8, 36, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_113 :
    m9aaa_04baa_odBoxOk 6
      ⟨104, 105, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_114 :
    m9aaa_04baa_odBoxOk 6
      ⟨105, 106, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_115 :
    m9aaa_04baa_odBoxOk 6
      ⟨106, 107, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_116 :
    m9aaa_04baa_odBoxOk 6
      ⟨107, 108, 8, 35, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_117 :
    m9aaa_04baa_odBoxOk 6
      ⟨108, 109, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_118 :
    m9aaa_04baa_odBoxOk 6
      ⟨109, 110, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_119 :
    m9aaa_04baa_odBoxOk 6
      ⟨110, 111, 8, 35, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_120 :
    m9aaa_04baa_odBoxOk 6
      ⟨111, 112, 8, 35, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_121 :
    m9aaa_04baa_odBoxOk 6
      ⟨112, 113, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_122 :
    m9aaa_04baa_odBoxOk 6
      ⟨113, 114, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_123 :
    m9aaa_04baa_odBoxOk 6
      ⟨114, 115, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_124 :
    m9aaa_04baa_odBoxOk 6
      ⟨115, 116, 8, 34, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_125 :
    m9aaa_04baa_odBoxOk 6
      ⟨58, 59, 4, 34, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_126 :
    m9aaa_04baa_odBoxOk 6
      ⟨59, 60, 4, 34, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_127 :
    m9aaa_04baa_odBoxOk 6
      ⟨60, 61, 4, 33, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_128 :
    m9aaa_04baa_odBoxOk 6
      ⟨61, 62, 4, 33, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_129 :
    m9aaa_04baa_odBoxOk 6
      ⟨62, 63, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_130 :
    m9aaa_04baa_odBoxOk 6
      ⟨63, 64, 4, 33, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_131 :
    m9aaa_04baa_odBoxOk 6
      ⟨64, 65, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_132 :
    m9aaa_04baa_odBoxOk 6
      ⟨65, 66, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_133 :
    m9aaa_04baa_odBoxOk 6
      ⟨66, 67, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_134 :
    m9aaa_04baa_odBoxOk 6
      ⟨67, 68, 4, 32, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_135 :
    m9aaa_04baa_odBoxOk 6
      ⟨68, 69, 4, 31, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_136 :
    m9aaa_04baa_odBoxOk 6
      ⟨69, 70, 4, 31, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_137 :
    m9aaa_04baa_odBoxOk 6
      ⟨70, 71, 4, 31, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_138 :
    m9aaa_04baa_odBoxOk 6
      ⟨71, 72, 4, 31, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_139 :
    m9aaa_04baa_odBoxOk 6
      ⟨72, 73, 4, 30, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_140 :
    m9aaa_04baa_odBoxOk 6
      ⟨73, 75, 4, 30, 9, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_141 :
    m9aaa_04baa_odBoxOk 6
      ⟨75, 77, 4, 30, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_142 :
    m9aaa_04baa_odBoxOk 6
      ⟨77, 79, 4, 29, 5, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_143 :
    m9aaa_04baa_odBoxOk 6
      ⟨79, 81, 4, 29, 7, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_144 :
    m9aaa_04baa_odBoxOk 6
      ⟨81, 83, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_145 :
    m9aaa_04baa_odBoxOk 6
      ⟨83, 85, 4, 28, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_146 :
    m9aaa_04baa_odBoxOk 6
      ⟨85, 87, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_147 :
    m9aaa_04baa_odBoxOk 6
      ⟨87, 89, 4, 27, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_148 :
    m9aaa_04baa_odBoxOk 6
      ⟨89, 91, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_149 :
    m9aaa_04baa_odBoxOk 6
      ⟨91, 93, 4, 26, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_150 :
    m9aaa_04baa_odBoxOk 6
      ⟨93, 95, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_151 :
    m9aaa_04baa_odBoxOk 6
      ⟨95, 97, 4, 25, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_152 :
    m9aaa_04baa_odBoxOk 6
      ⟨97, 99, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_153 :
    m9aaa_04baa_odBoxOk 6
      ⟨99, 101, 4, 24, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_154 :
    m9aaa_04baa_odBoxOk 6
      ⟨101, 103, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_155 :
    m9aaa_04baa_odBoxOk 6
      ⟨103, 105, 4, 23, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_156 :
    m9aaa_04baa_odBoxOk 6
      ⟨105, 109, 4, 22, 6, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_157 :
    m9aaa_04baa_odBoxOk 6
      ⟨109, 113, 4, 21, 6, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_158 :
    m9aaa_04baa_odBoxOk 6
      ⟨113, 117, 4, 20, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_159 :
    m9aaa_04baa_odBoxOk 6
      ⟨117, 121, 4, 19, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_160 :
    m9aaa_04baa_odBoxOk 6
      ⟨121, 125, 4, 18, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_161 :
    m9aaa_04baa_odBoxOk 6
      ⟨125, 129, 4, 17, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_162 :
    m9aaa_04baa_odBoxOk 6
      ⟨129, 133, 4, 16, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_163 :
    m9aaa_04baa_odBoxOk 6
      ⟨133, 137, 4, 15, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_164 :
    m9aaa_04baa_odBoxOk 6
      ⟨137, 141, 4, 14, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_165 :
    m9aaa_04baa_odBoxOk 6
      ⟨141, 145, 4, 13, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_166 :
    m9aaa_04baa_odBoxOk 6
      ⟨145, 149, 4, 12, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_167 :
    m9aaa_04baa_odBoxOk 6
      ⟨149, 153, 4, 11, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_168 :
    m9aaa_04baa_odBoxOk 6
      ⟨153, 157, 4, 10, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_169 :
    m9aaa_04baa_odBoxOk 6
      ⟨157, 161, 4, 9, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_170 :
    m9aaa_04baa_odBoxOk 6
      ⟨161, 165, 4, 8, 4, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_171 :
    m9aaa_04baa_odBoxOk 6
      ⟨165, 173, 4, 7, 7, 1, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_172 :
    m9aaa_04baa_odBoxOk 6
      ⟨173, 181, 4, 5, 5, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_173 :
    m9aaa_04baa_odBoxOk 6
      ⟨362, 373, 8, 3, 3, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_174 :
    m9aaa_04baa_odBoxOk 6
      ⟨373, 384, 8, 2, 2, 0, false⟩ = true := by
  decide +kernel
private theorem m9aaa_04baa_od6_ok_s0 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      152 16 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      7 1 (m9aaa_04baa_od6_boxes_c0 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_0 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_1 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_2 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_3 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_4 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_5 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_6 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_7 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_8 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_9 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_10 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_11 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_12 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_13 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_14 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_15 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_16 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_17 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_18 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_19 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_20 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_21 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_22 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_23 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_24 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_25 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_26 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_27 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_28 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_29 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_30 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_31 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_32 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_33 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_34 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_35 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_36 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_37 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_38 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_39 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_40 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_41 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_42 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_43 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_44 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_45 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_46 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_47 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_48 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_49 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_50 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_51 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_52 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_53 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_54 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_55 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_56 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_57 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_58 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_59 <|
  hr
private theorem m9aaa_04baa_od6_ok_s1 {rest : List OddFastBox}
    (hr : checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      111 8 rest = true) :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      152 16 (m9aaa_04baa_od6_boxes_c1 ++ rest) = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_60 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_61 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_62 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_63 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_64 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_65 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_66 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_67 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_68 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_69 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_70 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_71 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_72 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_73 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_74 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_75 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_76 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_77 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_78 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_79 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_80 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_81 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_82 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_83 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_84 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_85 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_86 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_87 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_88 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_89 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_90 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_91 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_92 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_93 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_94 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_95 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_96 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_97 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_98 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_99 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_100 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_101 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_102 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_103 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_104 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_105 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_106 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_107 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_108 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_109 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_110 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_111 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_112 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_113 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_114 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_115 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_116 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_117 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_118 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_119 <|
  hr
private theorem m9aaa_04baa_od6_ok_last :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      111 8 m9aaa_04baa_od6_boxes_c2 = true :=
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_120 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_121 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_122 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_123 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_124 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_125 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_126 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_127 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_128 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_129 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_130 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_131 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_132 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_133 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_134 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_135 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_136 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_137 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_138 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_139 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_140 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_141 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_142 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_143 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_144 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_145 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_146 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_147 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_148 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_149 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_150 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_151 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_152 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_153 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_154 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_155 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_156 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_157 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_158 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_159 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_160 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_161 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_162 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_163 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_164 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_165 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_166 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_167 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_168 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_169 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_170 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_171 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_172 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_173 <|
  checkOddSpinBoxesFast_cons (by decide) (by decide) m9aaa_04baa_od6_174 <|
  checkOddSpinBoxesFast_nil (by decide)
theorem m9aaa_04baa_od6_ok :
    checkOddSpinBoxesFast s35_scale 11 s35_sqrt2I
      m9aaa_04baa_pPos m9aaa_04baa_pNeg m9aaa_04baa_pPosCol m9aaa_04baa_pNegCol
      16528 16536 43520 43545 32000 6
      48 1
      7 1 m9aaa_04baa_od6_boxes = true :=
  m9aaa_04baa_od6_ok_s0 <|
  m9aaa_04baa_od6_ok_s1 <|
  m9aaa_04baa_od6_ok_last


end Bootstrap3D
end Criticality
end Ising
end StatMech
